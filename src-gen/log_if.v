(* SPDX-License-Identifier: NoAssertionLicense *)
(* GENERATED_BY_AI: CLAUDE_FABLE_5_2 OR OPUS_5_5 *)

(* The interface between the run of tl_log (TLA) and its procedures: the
        facts outside a call, the reset, the steps, the return. *)

Require Import Stdlib.Bool.Bool.
Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Strings.String.

Require Import turtle.tla.TLA.
Require Import turtle.compat.sail.riscv.prelude_all.
Require Import turtle.compat.sail.riscv.lib.unsafe.extern.prelude_all.
Require Import turtle.demo.log.exec_reset.
Require Import turtle.demo.log.conf_default.
Require turtle.demo.log.tl_file_spec_tla.
Require turtle.demo.log.tl_file_spec.
Require turtle.demo.log.tl_log_spec_tla.
Require Import turtle.demo.log.tl_log_impl.
Require Import turtle.demo.log.tl_log_spec.
Require Import turtle.demo.log.thm_def.
Require Import turtle.demo.log.gen.log_mem.

Module T := rv64d_types.
Module L := turtle.demo.log.tl_log_spec_tla.
Module FT := turtle.demo.log.tl_file_spec_tla.
Module FG := turtle.demo.log.tl_file_spec.

#[local] Open Scope Z_scope.
#[local] Open Scope string_scope.

(* ========================================================================== *)
(* The procedures                                                             *)
(* ========================================================================== *)

Inductive op : Type :=
        | Osetup
        | Oappend
        | Oread
        | Otrunc
        | Oflush
        | Ostat.

Definition op_name (x : op) : string :=
        match x with
                | Osetup  => "tl_log_setup"
                | Oappend => "tl_log_append"
                | Oread   => "tl_log_read"
                | Otrunc  => "tl_log_truncate_prefix"
                | Oflush  => "tl_log_flush"
                | Ostat   => "tl_log_stat"
                end.

Definition op_addr (x : op) : Z :=
        match x with
                | Osetup  => 0x11000
                | Oappend => 0x11400
                | Oread   => 0x11800
                | Otrunc  => 0x11c00
                | Oflush  => 0x12000
                | Ostat   => 0x12400
                end.

(* The procedure at whose label the PC is. *)
Definition op_at (s : state) : option op :=
        let p := _pc_addr s in
        if Z.eqb p 0x11000 then Some Osetup
        else if Z.eqb p 0x11400 then Some Oappend
        else if Z.eqb p 0x11800 then Some Oread
        else if Z.eqb p 0x11c00 then Some Otrunc
        else if Z.eqb p 0x12000 then Some Oflush
        else if Z.eqb p 0x12400 then Some Ostat
        else None.

(* ========================================================================== *)
(* The states of the spec side                                                *)
(* ========================================================================== *)

Definition TL : Z := 0x100000.

Definition in_tl (a : Z) : bool :=
        (Z.leb TL a && Z.ltb a (TL + 48))%bool.

(* The data section of tl_log, undefined: 0. *)
Definition zt (s : state) : state :=
        Build_state (st_regs s)
                (fun a => if in_tl (definitions.bv_unsigned a)
                        then definitions.Z_to_bv 8 0
                        else st_mem s a).

(* A copy of a state at a label, one instruction in. *)
Definition cp (s : state) : state :=
        st_regs_write s (T.R_bitvector_64 T.PC) (definitions.Z_to_bv 64 (_pc_addr s + 4)).

(* The spec state of the return: for read and stat the memory after the call
        (the result is in it), for the others the memory of the label (the
        same function: `preserve_mem` is an equality of functions). *)
Definition zr (x : op) (l s' : state) : state :=
        match x with
                | Oread | Ostat => zt s'
                | _ => Build_state (st_regs s') (st_mem (zt l))
                end.

(* The spec state of a call in progress. *)
Definition hid (x : op) (sg : L.state) : L.state :=
        L.Build_state false None (Some (op_name x))
                (L.st_setup sg) (L.st_log sg) (L.st_truncate_offset sg)
                (L.st_dur_lo sg) (L.st_dur_hi sg) (L.st_arg sg) (L.st_res sg).

(* The argument of a call at its label `l`. *)
Definition arg_of (x : op) (l : state) : L.arg :=
        match x with
                | Osetup  => L.arg_setup
                | Oappend => L.arg_append (_mem_bytes l (abi_arg0 l) (abi_arg1 l))
                | Oread   => L.arg_read (abi_arg1 l) (abi_signed_arg2 l)
                | Otrunc  => L.arg_truncate_prefix (abi_signed_arg0 l)
                | Oflush  => L.arg_flush
                | Ostat   => L.arg_stat
                end.

(* The result of a call from the label `l` that returns in `s`. *)
Definition res_of (x : op) (l s : state) : L.res :=
        let r := abi_signed_res0 s in
        match x with
                | Osetup  => L.res_setup r
                | Oappend => L.res_append r
                | Oread   => L.res_read r (_mem_bytes s (abi_arg0 l) r)
                | Otrunc  => L.res_truncate_prefix r
                | Oflush  => L.res_flush r
                | Ostat   => L.res_stat r
                                (_mem_64 s (abi_arg0 l))
                                (_mem_64 s (abi_arg0 l + 8))
                                (_mem_64 s (abi_arg0 l + 16))
                                (_mem_64 s (abi_arg0 l + 24))
                end.

(* The log after a call with the result `r`. *)
Definition ret_abs (x : op) (sg : L.state) (r : Z) : L.state :=
        let keep := L.Build_state false None None
                (L.st_setup sg) (L.st_log sg) (L.st_truncate_offset sg)
                (L.st_dur_lo sg) (L.st_dur_hi sg) (L.st_arg sg) (L.st_res sg) in
        match x with
                | Osetup =>
                        L.Build_state false None None
                                (if Z.eqb r 0 then Some true else Some false)
                                (L.st_log sg) (L.st_truncate_offset sg)
                                (L.st_dur_lo sg) (L.st_dur_hi sg) (L.st_arg sg) (L.st_res sg)
                | Oappend =>
                        match L.st_arg sg with
                                | L.arg_append bytes =>
                                        L.Build_state false None None
                                                (L.st_setup sg)
                                                (if Z.eqb r (-1) then L.st_log sg else (rev bytes ++ L.st_log sg)%list)
                                                (L.st_truncate_offset sg)
                                                (L.st_dur_lo sg) (L.st_dur_hi sg) (L.st_arg sg) (L.st_res sg)
                                | _ => keep
                                end
                | Oread => keep
                | Otrunc =>
                        match L.st_arg sg with
                                | L.arg_truncate_prefix offset =>
                                        L.Build_state false None None
                                                (L.st_setup sg) (L.st_log sg)
                                                (if Z.eqb r 0 then offset else L.st_truncate_offset sg)
                                                (L.st_dur_lo sg) (L.st_dur_hi sg) (L.st_arg sg) (L.st_res sg)
                                | _ => keep
                                end
                | Oflush =>
                        if Z.eqb r 0 then
                                L.Build_state false None None
                                        (Some true) (L.st_log sg) (L.st_truncate_offset sg)
                                        (L.st_truncate_offset sg) (L.log_nxt sg) (L.st_arg sg) (L.st_res sg)
                        else
                                L.Build_state false None None
                                        (match L.st_setup sg with Some true => Some false | o => o end)
                                        (L.st_log sg) (L.st_truncate_offset sg)
                                        (L.st_dur_lo sg) (L.st_dur_hi sg) (L.st_arg sg) (L.st_res sg)
                | Ostat => keep
                end.

(* The spec state after the return of `x` from the label `l` in `s`. *)
Definition ret_state (x : op) (sg : L.state) (l s : state) : L.state :=
        let a := ret_abs x sg (abi_signed_res0 s) in
        L.Build_state false (option_map op_name (op_at s)) None
                (L.st_setup a) (L.st_log a) (L.st_truncate_offset a)
                (L.st_dur_lo a) (L.st_dur_hi a) (L.st_arg sg) (res_of x (zt l) (zr x l s)).

(* ========================================================================== *)
(* The file                                                                   *)
(* ========================================================================== *)

Definition RING : Z := 524288.

Definition ring (o : Z) : Z := RING + o mod RING.

Definition fbyte (l : FT.log) (o : Z) : Z :=
        FT.le_byte (FT.log_find l o).

Definition fclean (l : FT.log) (o : Z) : Prop :=
        FT.le_status (FT.log_find l o) = FT.les_clean.

Definition fword (l : FT.log) (o : Z) : Z :=
        fbyte l o + 256 * (fbyte l (o + 1) + 256 * (fbyte l (o + 2) + 256 * fbyte l (o + 3))).

Definition all_clean (l : FT.log) : Prop :=
        forall le, In le l -> FT.le_status le = FT.les_clean.

(* The selector at 0 and its slot, clean, with the marks `lo` and `hi`. *)
Definition fmarks (l : FT.log) (lo hi : Z) : Prop :=
        let sel := fbyte l 0 in
        (sel = 0 \/ sel = 1)
        /\ fclean l 0
        /\ (forall i, 0 <= i < 8 -> fclean l (8 + 8 * sel + i)
                /\ 0 <= fbyte l (8 + 8 * sel + i) < 256)
        /\ fword l (8 + 8 * sel) = lo
        /\ fword l (12 + 8 * sel) = hi.

(* The byte at the offset `o` of the log of the spec. *)
Definition lbyte (sg : L.state) (o : Z) : Z :=
        nth (Z.to_nat (L.log_nxt sg - 1 - o)) (L.st_log sg) 0.

(* The bytes `[lo, hi)` of the log in the ring, clean. *)
Definition fring (l : FT.log) (sg : L.state) (lo hi : Z) : Prop :=
        forall o, lo <= o < hi ->
                fclean l (ring o)
                /\ fbyte l (ring o) = lbyte sg o.

(* The marks of the spec. *)
Definition sbnd (sg : L.state) : Prop :=
        0 <= L.st_dur_lo sg
        /\ L.st_dur_lo sg <= L.st_truncate_offset sg
        /\ L.st_truncate_offset sg <= L.st_dur_hi sg
        /\ L.st_dur_hi sg <= L.log_nxt sg
        /\ L.log_nxt sg - L.st_dur_lo sg <= RING
        /\ L.log_nxt sg < 2 ^ 30.

(* What a reset recovers: the marks of the spec, or after a flush that has
        not returned or failed, the new marks. *)
Definition rec_ok (l : FT.log) (sg : L.state) : Prop :=
        forall l', FT.fs_op_reset l l' ->
                exists lo hi,
                fmarks l' lo hi
                /\ fring l' sg lo hi
                /\ ((lo = L.st_dur_lo sg /\ hi = L.st_dur_hi sg)
                    \/ ((L.st_setup sg = Some false \/ L._st_internal sg = Some "tl_log_flush")
                        /\ lo = L.st_truncate_offset sg
                        /\ hi = L.log_nxt sg)).

(* The marks of a recovered file (the reset of the spec reads them). *)
Definition rec_lo (l : FT.log) : Z := fword l (8 + 8 * fbyte l 0).
Definition rec_hi (l : FT.log) : Z := fword l (12 + 8 * fbyte l 0).

(* ========================================================================== *)
(* Outside a call                                                             *)
(* ========================================================================== *)

Definition w (s : state) (off : Z) : Z :=
        mw (st_mem s) (TL + off).

(* The data section of tl_log, the file (setup flag, log), the spec: outside
        a call. *)
Definition G (s : state) (fs : option bool) (fl : FT.log) (sg : L.state) : Prop :=
        sbnd sg
        /\ (match L.st_setup sg with
                | None =>
                        w s 0 = 0
                        /\ mb (st_mem s) (TL + 5) = 0
                        /\ mb (st_mem s) (TL + 6) = 0
                        /\ mb (st_mem s) (TL + 7) = 0
                        /\ fs = None
                        /\ all_clean fl
                        /\ fmarks fl (L.st_dur_lo sg) (L.st_dur_hi sg)
                        /\ fring fl sg (L.st_dur_lo sg) (L.st_dur_hi sg)
                        /\ L.log_nxt sg = L.st_dur_hi sg
                        /\ L.st_truncate_offset sg = L.st_dur_lo sg
                | Some true =>
                        w s 0 = 1
                        /\ w s 4 = fbyte fl 0
                        /\ w s 8 = L.st_truncate_offset sg
                        /\ w s 12 = L.log_nxt sg
                        /\ w s 16 = L.st_dur_lo sg
                        /\ w s 20 = L.st_dur_hi sg
                        /\ fs = Some true
                        /\ fmarks fl (L.st_dur_lo sg) (L.st_dur_hi sg)
                        /\ fring fl sg (L.st_dur_lo sg) (L.st_dur_hi sg)
                        /\ (forall o, L.st_dur_hi sg <= o < L.log_nxt sg ->
                                fbyte fl (ring o) = lbyte sg o
                                /\ FT.le_status (FT.log_find fl (ring o)) <> FT.les_undef)
                | Some false =>
                        w s 0 = 2
                        /\ rec_ok fl sg
                end).

(* ========================================================================== *)
(* A step in a call                                                           *)
(* ========================================================================== *)

Definition sec_of (x : op) : source_section :=
        match x with
                | Osetup  => tl_log_setup_sec e_static
                | Oappend => tl_log_append_sec e_static
                | Oread   => tl_log_read_sec e_static
                | Otrunc  => tl_log_truncate_prefix_sec e_static
                | Oflush  => tl_log_flush_sec e_static
                | Ostat   => tl_log_stat_sec e_static
                end.

(* The PC is in the code of `x`. *)
Definition in_sec (x : op) (s : state) : Prop :=
        op_addr x <= _pc_addr s < op_addr x + _section_size (sec_of x).

(* The PC is in the code of tl_log. *)
Definition in_code (s : state) : Prop :=
        exists x, in_sec x s.

(* The code of tl_log in memory. *)
Definition code_ok (s : state) : Prop :=
        exec_init_src_1 (tl_log_setup_sec e_static)           0x11000 s
        /\ exec_init_src_1 (tl_log_append_sec e_static)          0x11400 s
        /\ exec_init_src_1 (tl_log_read_sec e_static)            0x11800 s
        /\ exec_init_src_1 (tl_log_truncate_prefix_sec e_static) 0x11c00 s
        /\ exec_init_src_1 (tl_log_flush_sec e_static)           0x12000 s
        /\ exec_init_src_1 (tl_log_stat_sec e_static)            0x12400 s.

Inductive fop : Type :=
        | Fsetup
        | Fpread
        | Fpwrite
        | Fsync.

Definition fop_at (s : state) : option fop :=
        let p := _pc_addr s in
        if Z.eqb p 0x14000 then Some Fsetup
        else if Z.eqb p 0x14100 then Some Fpread
        else if Z.eqb p 0x14200 then Some Fpwrite
        else if Z.eqb p 0x14300 then Some Fsync
        else None.

(* The precondition of a call of the file. *)
Definition fpre (x : fop) (s : state) (fs : option bool) : Prop :=
        match x with
                | Fsetup  => abi_precond s
                | Fpread  => abi_precond s /\ fs = Some true /\ abi_arg0 s + abi_arg1 s <= 2 ^ 64
                | Fpwrite => abi_precond s /\ fs = Some true /\ abi_arg0 s + abi_arg1 s <= 2 ^ 64
                | Fsync   => abi_precond s /\ fs = Some true
                end.

(* The return of a call of the file, from its label `s`. *)
Definition fret (x : fop) (s : state) (fs : option bool) (fl : FT.log)
                (s' : state) (fs' : option bool) (fl' : FT.log) : Prop :=
        let r := abi_signed_res0 s' in
        match x with
                | Fsetup  => FG.stepcond s s'
                                /\ FT.fs_op_setup r fs fs'
                                /\ fl' = fl
                | Fpread  => abi_stepcond s s'
                                /\ (forall a,
                                        (definitions.bv_unsigned a < abi_arg0 s
                                         \/ abi_arg0 s + abi_arg1 s <= definitions.bv_unsigned a) ->
                                        st_mem s' a = st_mem s a)
                                /\ abi_opt_stepcond_return s s'
                                /\ FT.fs_op_pread fl (abi_arg1 s) (abi_signed_arg2 s) r
                                        (FG._mem_bytes s' (abi_arg0 s) r)
                                /\ fs' = fs
                                /\ fl' = fl
                | Fpwrite => FG.stepcond s s'
                                /\ FT.fs_op_pwrite fl (FG._mem_bytes s (abi_arg0 s) (abi_arg1 s))
                                        (abi_signed_arg2 s) r fl'
                                /\ fs' = fs
                | Fsync   => FG.stepcond s s'
                                /\ FT.fs_op_fdatasync fl r fl'
                                /\ fs' = fs
                end.

(* What a step that is not a reset gives. *)
Definition STEP (s : state) (fs : option bool) (fl : FT.log)
                (s' : state) (fs' : option bool) (fl' : FT.log) : Prop :=
        (in_code s ->
                (exec_eval_step_1 s s' \/ exec_eval_step_2 s s')
                /\ fs' = fs
                /\ fl' = fl)
        /\ (forall x, fop_at s = Some x ->
                fpre x s fs ->
                fret x s fs fl s' fs' fl').

(* A state at the label, as the state `l` where the call began. *)
Definition lab_eq (l s : state) : Prop :=
        abi_stepcond l s
        /\ abi_stepcond s l
        /\ st_mem s = st_mem l
        /\ abi_ra s = abi_ra l
        /\ abi_arg0 s = abi_arg0 l
        /\ abi_arg1 s = abi_arg1 l
        /\ abi_signed_arg2 s = abi_signed_arg2 l.

(* The return of a call of `x` from the label `l` with the spec state `sg`
        at the label, in the step from `s` to `s'`. *)
Definition ret_op (x : op) (sg : L.state) (l s' : state) (sg' : L.state) : Prop :=
        let r := abi_signed_res0 s' in
        match x with
                | Osetup  => L.log_op_setup (hid x sg) r sg'
                | Oappend => L.log_op_append (hid x sg) (_mem_bytes l (abi_arg0 l) (abi_arg1 l)) r sg'
                | Oread   => L.log_op_read (hid x sg) (abi_arg1 l) (abi_signed_arg2 l) r
                                (_mem_bytes s' (abi_arg0 l) r)
                | Otrunc  => L.log_op_truncate_prefix (hid x sg) (abi_signed_arg0 l) r sg'
                | Oflush  => L.log_op_flush (hid x sg) r sg'
                | Ostat   => L.log_op_stat (hid x sg) r
                                (_mem_64 s' (abi_arg0 l))
                                (_mem_64 s' (abi_arg0 l + 8))
                                (_mem_64 s' (abi_arg0 l + 16))
                                (_mem_64 s' (abi_arg0 l + 24))
                end.

(* The memory outside the data of tl_log after a call of `x` from `l`. *)
Definition frame (x : op) (l s' : state) : Prop :=
        match x with
                | Oread | Ostat => True
                | _ => forall a, in_tl (definitions.bv_unsigned a) = false -> st_mem s' a = st_mem l a
                end.

Definition RET (x : op) (l : state) (sg : L.state) (s s' : state) (fs' : option bool) (fl' : FT.log) : Prop :=
        let sg' := ret_state x sg l s' in
        addr_in_log_sec e_static (_pc_addr s') = false
        /\ frame x l s'
        /\ tl_log_stepcond e_static (zt (cp l)) (hid x sg) (zr x l s') sg'
        /\ ret_op x sg (zt l) (zr x l s') sg'
        /\ G s' fs' fl' sg'.

(* ========================================================================== *)
(* The contract of a procedure                                                *)
(* ========================================================================== *)

Record contract (x : op) : Type := {
        C : state -> L.state -> state -> option bool -> FT.log -> Prop ;
        M : state -> L.state -> state -> option bool -> FT.log -> nat ;
        c_entry : forall l sg fs fl,
                _pc_addr l = op_addr x ->
                E_precond e_static l ->
                G l fs fl sg ->
                L.st_arg sg = arg_of x (zt l) ->
                        C l sg l fs fl ;
        c_in : forall l sg s fs fl,
                C l sg s fs fl ->
                        (in_sec x s \/ fop_at s <> None)
                        /\ conf_default s
                        /\ code_ok s
                        /\ (pc_internal e_static s = true \/ _pc_addr s = op_addr x) ;
        c_lab : forall l sg s fs fl,
                C l sg s fs fl ->
                _pc_addr s = op_addr x ->
                        lab_eq l s ;
        c_file : forall l sg s fs fl y,
                C l sg s fs fl ->
                fop_at s = Some y ->
                        fpre y s fs
                        /\ abi_ra s <> _pc_addr s ;
        c_enabled : forall l sg s fs fl,
                C l sg s fs fl ->
                in_code s ->
                        exists s', exec_eval_step_1 s s' /\ s' <> s ;
        c_reset : forall l sg s fs fl,
                C l sg s fs fl ->
                        rec_ok fl (if Z.eqb (_pc_addr s) (op_addr x) then sg else hid x sg) ;
        c_step : forall l sg s fs fl s' fs' fl',
                C l sg s fs fl ->
                STEP s fs fl s' fs' fl' ->
                s' <> s ->
                        RET x l sg s s' fs' fl'
                        \/ (C l sg s' fs' fl'
                             /\ ((M l sg s' fs' fl' < M l sg s fs fl)%nat
                                 \/ (exec_eval_step_2 s s' /\ M l sg s' fs' fl' = M l sg s fs fl))) ;
        c_move : forall l sg s fs fl s',
                C l sg s fs fl ->
                in_code s ->
                exec_eval_step_1 s s' ->
                        _pc_addr s' <> _pc_addr s ;
        c_abi : forall l sg s fs fl,
                C l sg s fs fl ->
                        abi_stepcond l s ;
}.

(* ========================================================================== *)
(* A run: the implementation, the file, the environment                       *)
(* ========================================================================== *)

Definition rs (mu : behavior ((state * bool) * FT.state)) (k : nat) : state := fst (fst (mu k)).
Definition rb (mu : behavior ((state * bool) * FT.state)) (k : nat) : bool := snd (fst (mu k)).
Definition rfs (mu : behavior ((state * bool) * FT.state)) (k : nat) : option bool := FT.st_setup (snd (mu k)).
Definition rfl (mu : behavior ((state * bool) * FT.state)) (k : nat) : FT.log := FT.st_log (snd (mu k)).

(* A state where the program starts: at main, the data of tl_log zero. *)
Definition start (s : state) : Prop :=
        _pc_addr s = 0x10000
        /\ forall a, in_tl a = true -> mb (st_mem s) a = 0.

(* The data of tl_log is the same. *)
Definition tl_same (s s' : state) : Prop :=
        forall a, in_tl a = true -> mb (st_mem s') a = mb (st_mem s) a.

Record run (mu : behavior ((state * bool) * FT.state)) : Prop := {
        r_init :
                rb mu 0 = false
                /\ start (rs mu 0)
                /\ rfs mu 0 = None
                /\ rfl mu 0 = nil ;
        r_reset : forall k,
                rb mu (S k) = true ->
                        start (rs mu (S k))
                        /\ ((rb mu k = true /\ rfs mu (S k) = rfs mu k /\ rfl mu (S k) = rfl mu k)
                            \/ (rfs mu (S k) = None /\ FT.fs_op_reset (rfl mu k) (rfl mu (S k)))) ;
        r_step : forall k,
                rb mu (S k) = false ->
                rs mu (S k) <> rs mu k ->
                (forall y, fop_at (rs mu k) = Some y -> abi_ra (rs mu k) <> _pc_addr (rs mu k)) ->
                        STEP (rs mu k) (rfs mu k) (rfl mu k) (rs mu (S k)) (rfs mu (S k)) (rfl mu (S k)) ;
        r_off : forall k,
                rb mu (S k) = false ->
                fop_at (rs mu k) = None ->
                        rfs mu (S k) = rfs mu k /\ rfl mu (S k) = rfl mu k ;
        r_stay : forall k y,
                rb mu (S k) = false ->
                rs mu (S k) = rs mu k ->
                fop_at (rs mu k) = Some y ->
                fpre y (rs mu k) (rfs mu k) ->
                abi_ra (rs mu k) <> _pc_addr (rs mu k) ->
                        rfs mu (S k) = rfs mu k /\ rfl mu (S k) = rfl mu k ;
        (* E *)
        r_enter : forall k,
                pc_internal e_static (rs mu k) = false ->
                pc_internal e_static (rs mu (S k)) = true ->
                        at_label e_static (rs mu k) = true ;
        r_pre : forall k,
                addr_in_log_sec e_static (_pc_addr (rs mu k)) = false ->
                at_label e_static (rs mu (S k)) = true ->
                        E_precond e_static (rs mu (S k)) ;
        r_data : forall k,
                addr_in_log_sec e_static (_pc_addr (rs mu k)) = false ->
                rb mu (S k) = false ->
                        tl_same (rs mu k) (rs mu (S k)) ;
        (* Fairness of the code of tl_log, up to a reset. *)
        r_fair_exec : forall x (P : state -> Prop),
                (forall s, P s -> in_sec x s) ->
                (forall s, P s -> exists s', exec_eval_step_1 s s' /\ s' <> s) ->
                (forall s s', P s -> exec_eval_step_2 s s' -> P s') ->
                forall i,
                P (rs mu i) ->
                        exists j,
                        (i <= j)%nat
                        /\ P (rs mu j)
                        /\ (exec_eval_step_1 (rs mu j) (rs mu (S j)) \/ rb mu (S j) = true) ;
        (* Fairness of the file: a call of the file returns, up to a reset. *)
        r_fair_file : forall i y,
                fop_at (rs mu i) = Some y ->
                fpre y (rs mu i) (rfs mu i) ->
                abi_ra (rs mu i) <> _pc_addr (rs mu i) ->
                        exists j,
                        (i <= j)%nat
                        /\ rs mu j = rs mu i
                        /\ rfs mu j = rfs mu i
                        /\ rfl mu j = rfl mu i
                        /\ (rs mu (S j) <> rs mu j \/ rb mu (S j) = true) ;
}.
