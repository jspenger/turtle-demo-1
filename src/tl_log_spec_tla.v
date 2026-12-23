Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.Strings.String.
Require Import Stdlib.Lists.List.

Require Import turtle.tla.TLA.

#[local] Open Scope bool_scope.
#[local] Open Scope Z_scope.
#[local] Open Scope string_scope.
#[local] Open Scope tla_scope.

Definition TL_LOG_CAPACITY : Z := 524288. (* 2 ^ 19 *)

Inductive arg : Type :=
        | arg_setup
        | arg_append          (bytes : list Z)
        | arg_read            (count : Z) (offset : Z)
        | arg_truncate_prefix (offset : Z)
        | arg_flush
        | arg_stat
        .

Inductive res : Type :=
        | res_setup           (r : Z)
        | res_append          (r : Z)
        | res_read            (r : Z) (bytes : list Z)
        | res_truncate_prefix (r : Z)
        | res_flush           (r : Z)
        | res_stat            (r : Z) (capacity : Z) (dur_lo : Z) (dur_hi : Z) (nxt : Z)
        .

Record state := Build_state {
        _st_reset : bool ;
        _st_op : option string ;
        _st_internal : option string ;
        st_setup : option bool ; (* None: initial state; Some true: setup OK; Some false: setup ERR *)
        st_log : list Z ;        (* bytes in log in offset order (head has largest offset) *)
        st_truncate_offset : Z ; (* offset to truncate to at next flush *)
        st_dur_lo : Z ;          (* lowest  offset that is durable to disk and readable *)
        st_dur_hi : Z ;          (* highest offset... *)
        st_arg : arg ;
        st_res : res ;
        }.

Definition log_nxt (s : state) : Z :=
        Z.of_nat (length (st_log s)).

Definition log_op_setup (s : state) (r : Z) (s' : state) : Prop :=
        let setup  := st_setup s  in
        let setup' := st_setup s' in
        (setup = None
                /\ r = 0
                /\ setup' = Some true)
        \/
        (setup = None
                /\ r = -1
                /\ setup' = Some false)
        \/
        (setup = Some false
                /\ r = -1
                /\ setup' = Some false)
        \/
        (setup = Some true
                /\ r = 0
                /\ setup' = Some true).

Definition log_op_append (s : state) (bytes : list Z) (r : Z) (s' : state) : Prop :=
        let count := Z.of_nat (length bytes) in
        let log   := st_log s  in
        let log'  := st_log s' in
        (st_setup s = Some true
                /\ log_nxt s + count - st_dur_lo s <= TL_LOG_CAPACITY
                /\ log' = (rev bytes ++ log)%list
                /\ r = log_nxt s')
        \/ (r = -1
                /\ log' = log).

Definition log_op_read (s : state) (count : Z) (offset : Z) (r : Z) (bytes : list Z) : Prop :=
        let dur_hi := st_dur_hi s in
        (st_setup s = Some true
                /\ st_dur_lo s <= offset < dur_hi
                /\ 0 < r <= count
                /\ offset + r <= dur_hi
                /\ bytes = rev (firstn (Z.to_nat r) (skipn (Z.to_nat (log_nxt s - offset - r)) (st_log s))))
        \/ r = -1.

Definition log_op_truncate_prefix (s : state) (offset : Z) (r : Z) (s' : state) : Prop :=
        let trunc_lo  := st_truncate_offset s  in
        let trunc_lo' := st_truncate_offset s' in
        (st_setup s = Some true
                /\ trunc_lo <= offset <= st_dur_hi s
                /\ r = 0
                /\ trunc_lo' = offset)
        \/ (r = -1
                /\ trunc_lo' = trunc_lo).

Definition log_op_flush (s : state) (r : Z) (s' : state) : Prop :=
        let setup   := st_setup s   in
        let setup'  := st_setup s'  in
        let dur_lo  := st_dur_lo s  in
        let dur_lo' := st_dur_lo s' in
        let dur_hi  := st_dur_hi s  in
        let dur_hi' := st_dur_hi s' in
        (setup = Some true
                /\ r = 0
                /\ setup'  = Some true
                /\ dur_lo' = st_truncate_offset s
                /\ dur_hi' = log_nxt s)
        \/
        (setup = Some true
                /\ r = -1
                /\ setup'  = Some false (* ERR state in case of failure *)
                /\ dur_lo' = dur_lo
                /\ dur_hi' = dur_hi)
        \/
        (setup <> Some true
                /\ r = -1
                /\ setup'  = setup
                /\ dur_lo' = dur_lo
                /\ dur_hi' = dur_hi).

Definition log_op_stat (s : state) (r : Z) (capacity : Z) (dur_lo : Z) (dur_hi : Z) (nxt : Z) : Prop :=
        (st_setup s = Some true
                /\ r = 0
                /\ capacity = TL_LOG_CAPACITY
                /\ dur_lo = st_dur_lo s
                /\ dur_hi = st_dur_hi s
                /\ nxt = log_nxt s)
        \/ r = -1.

Definition log_op_reset (s s' : state) : Prop :=
        let log       := st_log s       in
        let log'      := st_log s'      in
        let trunc_lo  := st_truncate_offset s  in
        let trunc_lo' := st_truncate_offset s' in
        let dur_lo    := st_dur_lo s    in
        let dur_lo'   := st_dur_lo s'   in
        let dur_hi    := st_dur_hi s    in
        let dur_hi'   := st_dur_hi s'   in
        (* trim all non-durable log entries *)
        (log' = skipn (Z.to_nat (log_nxt s - dur_hi)) log
                /\ trunc_lo' = dur_lo
                /\ dur_lo'   = dur_lo
                /\ dur_hi'   = dur_hi)
        \/
        (* or, the flush operation failed in a previous call, or the reset
                occured during the internal steps of the flush operation *)
        ((st_setup s = Some false
                        \/ _st_internal s = Some "tl_log_flush")
                /\ log'      = log
                /\ trunc_lo' = trunc_lo
                /\ dur_lo'   = trunc_lo
                /\ dur_hi'   = log_nxt s).

Definition init : property state := \lift1 (fun s =>
        st_setup s = None
                /\ _st_internal s = None
                /\ st_log s      = nil
                /\ st_truncate_offset s = 0
                /\ st_dur_lo s   = 0
                /\ st_dur_hi s   = 0).

Definition next_extrn : property state := \lift2 (fun s s' =>
        ~ (_st_op s = Some "tl_log_setup"
                        \/ _st_op s = Some "tl_log_append"
                        \/ _st_op s = Some "tl_log_read"
                        \/ _st_op s = Some "tl_log_truncate_prefix"
                        \/ _st_op s = Some "tl_log_flush"
                        \/ _st_op s = Some "tl_log_stat"
                        \/ _st_internal s <> None)
        /\ _st_reset s' = false
                /\ _st_internal s' = None
                /\ st_setup s'    = st_setup s
                /\ st_log s'      = st_log s
                /\ st_truncate_offset s' = st_truncate_offset s
                /\ st_dur_lo s'   = st_dur_lo s
                /\ st_dur_hi s'   = st_dur_hi s).

Definition next_reset : property state := \lift2 (fun s s' =>
        _st_reset s' = true
                /\ _st_internal s' = None
                /\ st_setup s' = None
                /\ log_op_reset s s').

Definition next_internal : property state := \lift2 (fun s s' =>
        (_st_op s = Some "tl_log_setup"
                        \/ _st_op s = Some "tl_log_append"
                        \/ _st_op s = Some "tl_log_read"
                        \/ _st_op s = Some "tl_log_truncate_prefix"
                        \/ _st_op s = Some "tl_log_flush"
                        \/ _st_op s = Some "tl_log_stat"
                        \/ _st_internal s <> None)
        /\ _st_reset s'   = false
                /\ _st_internal s' =
                        match _st_internal s with
                                | None => _st_op s (* from op/label to internal *)
                                | _    => _st_internal s
                                end
                /\ st_setup s'    = st_setup s
                /\ st_log s'      = st_log s
                /\ st_truncate_offset s' = st_truncate_offset s
                /\ st_dur_lo s'   = st_dur_lo s
                /\ st_dur_hi s'   = st_dur_hi s
                /\ st_arg s'      = st_arg s).

Definition next_op_setup : property state := \lift2 (fun s s' =>
        (_st_op s = Some "tl_log_setup"
                        \/ _st_internal s = Some "tl_log_setup")
                /\ _st_reset s'   = false
                /\ _st_internal s' = None
                /\ st_log s'      = st_log s
                /\ st_truncate_offset s' = st_truncate_offset s
                /\ st_dur_lo s'   = st_dur_lo s
                /\ st_dur_hi s'   = st_dur_hi s
                /\ match st_arg s, st_res s' with
                        | arg_setup, res_setup r =>
                                        log_op_setup s r s'
                        | _, _                   => False
                        end).

Definition next_op_append : property state := \lift2 (fun s s' =>
        (_st_op s = Some "tl_log_append"
                        \/ _st_internal s = Some "tl_log_append")
                /\ _st_reset s'   = false
                /\ _st_internal s' = None
                /\ st_setup s'    = st_setup s
                /\ st_truncate_offset s' = st_truncate_offset s
                /\ st_dur_lo s'   = st_dur_lo s
                /\ st_dur_hi s'   = st_dur_hi s
                /\ match st_arg s, st_res s' with
                        | arg_append bytes, res_append r =>
                                        log_op_append s bytes r s'
                        | _, _                           => False
                        end).

Definition next_op_read : property state := \lift2 (fun s s' =>
        (_st_op s = Some "tl_log_read"
                        \/ _st_internal s = Some "tl_log_read")
                /\ _st_reset s'   = false
                /\ _st_internal s' = None
                /\ st_setup s'    = st_setup s
                /\ st_log s'      = st_log s
                /\ st_truncate_offset s' = st_truncate_offset s
                /\ st_dur_lo s'   = st_dur_lo s
                /\ st_dur_hi s'   = st_dur_hi s
                /\ match st_arg s, st_res s' with
                        | arg_read count offset, res_read r bytes =>
                                        log_op_read s count offset r bytes
                        | _, _                                    => False
                        end).

Definition next_op_truncate_prefix : property state := \lift2 (fun s s' =>
        (_st_op s = Some "tl_log_truncate_prefix"
                        \/ _st_internal s = Some "tl_log_truncate_prefix")
                /\ _st_reset s'   = false
                /\ _st_internal s' = None
                /\ st_setup s'    = st_setup s
                /\ st_log s'      = st_log s
                /\ st_dur_lo s'   = st_dur_lo s
                /\ st_dur_hi s'   = st_dur_hi s
                /\ match st_arg s, st_res s' with
                        | arg_truncate_prefix offset, res_truncate_prefix r =>
                                        log_op_truncate_prefix s offset r s'
                        | _, _                                              => False
                        end).

Definition next_op_flush : property state := \lift2 (fun s s' =>
        (_st_op s = Some "tl_log_flush"
                        \/ _st_internal s = Some "tl_log_flush")
                /\ _st_reset s'   = false
                /\ _st_internal s' = None
                /\ st_log s'      = st_log s
                /\ st_truncate_offset s' = st_truncate_offset s
                /\ match st_arg s, st_res s' with
                        | arg_flush, res_flush r =>
                                        log_op_flush s r s'
                        | _, _                   => False
                        end).

Definition next_op_stat : property state := \lift2 (fun s s' =>
        (_st_op s = Some "tl_log_stat"
                        \/ _st_internal s = Some "tl_log_stat")
                /\ _st_reset s'   = false
                /\ _st_internal s' = None
                /\ st_setup s'    = st_setup s
                /\ st_log s'      = st_log s
                /\ st_truncate_offset s' = st_truncate_offset s
                /\ st_dur_lo s'   = st_dur_lo s
                /\ st_dur_hi s'   = st_dur_hi s
                /\ match st_arg s, st_res s' with
                        | arg_stat, res_stat r capacity dur_lo dur_hi nxt =>
                                        log_op_stat s r capacity dur_lo dur_hi nxt
                        | _, _                                            => False
                        end).

Definition next_op : property state :=
        next_op_setup
                \lor next_op_append
                \lor next_op_read
                \lor next_op_truncate_prefix
                \lor next_op_flush
                \lor next_op_stat.

Definition next : property state :=
        next_extrn
                \lor next_reset
                \lor next_internal
                \lor next_op.

Definition F : property state :=
        \wf next_op \sub id.

Definition spec : property state :=
        init
             \land [][next]_id
             \land F.
