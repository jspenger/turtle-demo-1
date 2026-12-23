Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.Strings.String.
Require Import Stdlib.Lists.List.

Require Import turtle.tla.TLA.

#[local] Open Scope bool_scope.
#[local] Open Scope Z_scope.
#[local] Open Scope string_scope.
#[local] Open Scope tla_scope.

Definition TL_FILE_SIZE : Z := 1048576. (* 2^20 *)

Inductive log_entry_status : Type :=
        | les_clean
        | les_dirty
        | les_undef
        .

Record log_entry : Type := Build_log_entry {
        le_offset : Z ;
        le_status : log_entry_status ;
        le_byte   : Z ;
        }.

Definition log : Type := list log_entry.

Inductive arg : Type :=
        | arg_setup
        | arg_pread     (count : Z)      (offset : Z)
        | arg_pwrite    (bytes : list Z) (offset : Z)
        | arg_fdatasync
        .

Inductive res : Type :=
        | res_setup     (r : Z)
        | res_pread     (r : Z) (bytes : list Z)
        | res_pwrite    (r : Z)
        | res_fdatasync (r : Z)
        .

Record state := Build_state {
        _st_reset : bool ;
        _st_op : option string ;
        st_setup : option bool ;
        st_log : log ;
        st_arg : arg ;
        st_res : res ;
        }.

Definition log_entry_update_status (le : log_entry) (les : log_entry_status) : log_entry :=
        Build_log_entry (le_offset le)
                        (les)
                        (le_byte le).

Definition log_entry_default (offset : Z) : log_entry :=
        Build_log_entry offset
                        les_clean
                        0.

Definition log_find (l : log) (offset : Z) : log_entry :=
        match find (fun le => Z.eqb offset (le_offset le)) l with
                | Some le => le
                | None => log_entry_default offset
                end.

Definition fs_op_setup (r' : Z) (setup setup' : option bool) : Prop :=
        (setup = None
                /\ r' = 0
                /\ setup' = Some true)
        \/
        (setup = None
                /\ r' = -1      
                /\ setup' = Some false)
        \/
        (setup = Some false
                /\ r' = -1
                /\ setup' = Some false)
        \/
        (setup = Some true
                /\ r' = 0
                /\ setup' = Some true).

Definition log_update (l : log) (f : log_entry -> log_entry) : log :=
        map f l.

Definition log_replace_dirty_with_new_status (l : log) (les : log_entry_status) : log :=
        log_update l (fun le => match le_status le with
                | les_dirty => log_entry_update_status le les
                | _ => le
                end).

Definition log_find_count (l : log) (offset : Z) (count : Z) : list Z :=
        let byte_ith (i : nat) := le_byte (log_find l (offset + Z.of_nat i)) in
        map byte_ith (seq 0 (Z.to_nat count)).

Definition _fs_in_range (offset : Z) (count : Z) : Prop :=
        0 <= offset
                /\ offset + count <= TL_FILE_SIZE.

Definition fs_op_pread (l : log) (count : Z) (offset : Z) (r : Z) (bytes : list Z) : Prop :=
        (0 < r <= count
                /\ _fs_in_range offset count
                /\
                (
                (forall offset',
                        offset <= offset' < offset + r ->
                                le_status (log_find l offset') = les_clean)
                -> (bytes = log_find_count l offset r)
                )
        )
        \/ r = -1.

Fixpoint _fs_op_pwrite_le_list (bytes : list Z) (offset : Z) (status : log_entry_status) : list log_entry :=
        match bytes with
                | h :: t =>
                        Build_log_entry offset status h ::
                                _fs_op_pwrite_le_list t (offset + 1) status
                | nil => nil
                end.

Definition fs_op_pwrite (l : log) (bytes : list Z) (offset : Z) (r : Z) (l' : log) : Prop :=
        let count := Z.of_nat (length bytes) in
        (0 < r <= count
                /\ _fs_in_range offset count
                /\
                let dirty := _fs_op_pwrite_le_list (firstn (Z.to_nat r) bytes) offset       les_dirty in
                let undef := _fs_op_pwrite_le_list (skipn  (Z.to_nat r) bytes) (offset + r) les_undef in
                l' = (undef ++ dirty ++ l)%list)
        \/ (r = -1
                /\
                let undef := _fs_op_pwrite_le_list bytes offset les_undef in
                l' = (undef ++ l)%list).

Definition fs_op_fdatasync (l : log) (r : Z) (l' : log) : Prop :=
        (r = 0
                /\ l' = log_replace_dirty_with_new_status l les_clean)
        \/ (r = -1
                /\ l' = log_replace_dirty_with_new_status l les_undef).

Fixpoint fs_op_reset (l l' : log) : Prop :=
        match l with
                | le :: t => match le_status le with
                        | les_clean => (exists t', l' = le  :: t' /\ fs_op_reset t t')
                        | les_dirty 
                        | les_undef => (fs_op_reset t l')
                                       \/
                                       let le' := log_entry_update_status le les_clean in
                                       (exists t', l' = le' :: t' /\ fs_op_reset t t')
                        end
                | nil => l' = nil
                end.

Definition init : property state := \lift1 (fun s =>
        st_setup s = None
                /\ st_log s = nil).

Definition next_extrn : property state := \lift2 (fun s s' =>
        ~ (_st_op s = Some "tl_file_setup"
                        \/ _st_op s = Some "tl_file_pread"
                        \/ _st_op s = Some "tl_file_pwrite"
                        \/ _st_op s = Some "tl_file_fdatasync")
        /\ _st_reset s' = false
                /\ st_setup s' = st_setup s
                /\ st_log s' = st_log s).

Definition next_reset : property state := \lift2 (fun s s' =>
        _st_reset s' = true
                /\ st_setup s' = None
                /\ fs_op_reset (st_log s) (st_log s')).

Definition next_op_setup : property state := \lift2 (fun s s' =>
        _st_op s = Some "tl_file_setup"
                /\ _st_reset s' = false
                /\ st_log s'    = st_log s
                /\ match st_arg s, st_res s' with
                        | arg_setup, res_setup r =>
                                        fs_op_setup r (st_setup s) (st_setup s')
                        | _, _                   => False
                        end).

Definition next_op_pread : property state := \lift2 (fun s s' =>
        _st_op s = Some "tl_file_pread"
                /\ _st_reset s' = false
                /\ st_setup s'  = st_setup s
                /\ st_log s'    = st_log s
                /\ match st_arg s, st_res s' with
                        | arg_pread count offset, res_pread r bytes =>
                                        fs_op_pread (st_log s) count offset r bytes
                        | _, _                                      => False
                end).

Definition next_op_pwrite : property state := \lift2 (fun s s' =>
        _st_op s = Some "tl_file_pwrite"
                /\ _st_reset s' = false
                /\ st_setup s'  = st_setup s
                /\ match st_arg s, st_res s' with
                        | arg_pwrite bytes offset, res_pwrite r =>
                                        fs_op_pwrite (st_log s) bytes offset r (st_log s')
                        | _, _                                  => False
                end).

Definition next_op_fdatasync : property state := \lift2 (fun s s' =>
        _st_op s = Some "tl_file_fdatasync"
                /\ _st_reset s' = false
                /\ st_setup s'  = st_setup s
                /\ match st_arg s, st_res s' with
                        | arg_fdatasync, res_fdatasync r =>
                                        fs_op_fdatasync (st_log s) r (st_log s')
                        | _, _                           => False
                end).

Definition next_op : property state :=
        next_op_setup
                \lor next_op_pread
                \lor next_op_pwrite
                \lor next_op_fdatasync.

Definition next : property state :=
        next_extrn
                \lor next_reset
                \lor next_op.

Definition F : property state :=
        \wf next_op \sub id.

Definition spec : property state :=
        init
             \land [][next]_id
             \land F.
