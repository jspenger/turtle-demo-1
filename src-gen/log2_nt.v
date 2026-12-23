(* SPDX-License-Identifier: NoAssertionLicense *)
(* GENERATED_BY_AI: CLAUDE_FABLE_5_2 OR OPUS_5_5 *)

(* thm_2 non trivial: a behaviour of `impl_linked` (main calls
        tl_log_setup, the file fails its setup, main exits with 1), and
        behaviours of neither side. *)

Require Import Stdlib.Bool.Bool.
Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Strings.String.

Require Import turtle.tla.TLA.
Require Import turtle.compat.sail.riscv.prelude_all.
Require Import turtle.compat.sail.riscv.lib.unsafe.extern.prelude_all.
Require Import turtle.compat.sail.riscv.lib.unsafe.libc.prelude_all.
Require Import turtle.compat.sail.riscv.lib.conf.preserve_conf.
Require Import turtle.gen.e_proof.
Require Import turtle.gen.f_proof.
Require Import turtle.gen.h_proof.
Require Import turtle.gen.i_proof.
Require Import turtle.gen.j_proof.
Require Import turtle.gen.k_proof.
Require Import turtle.gen.l_proof.
Require Import turtle.demo.log.exec_reset.
Require Import turtle.demo.log.conf_default.
Require turtle.demo.log.tl_file_spec_tla.
Require turtle.demo.log.tl_file_spec.
Require Import turtle.demo.log.tl_log_impl.
Require Import turtle.demo.log.thm_def.
Require Import turtle.demo.log.thm_2_def.
Require Import turtle.demo.log.gen.log_mem.
Require Import turtle.demo.log.gen.log_base.
Require Import turtle.demo.log.gen.ins_setup_0.
Require Import turtle.demo.log.gen.ins_setup_1.
Require Import turtle.demo.log.gen.ins_setup_5.
Require Import turtle.demo.log.gen.ins_setup_6.
Require Import turtle.demo.log.gen.log2_nt_m0.
Require Import turtle.demo.log.gen.log2_nt_m1.

Module T := rv64d_types.
Module FT := turtle.demo.log.tl_file_spec_tla.
Module FG := turtle.demo.log.tl_file_spec.

#[local] Open Scope Z_scope.

(* ========================================================================== *)
(* The first state                                                            *)
(* ========================================================================== *)

Definition main_bytes   : list Z := Eval vm_compute in sec_bytes (main_sec e_linked).
Definition setup_bytes  : list Z := Eval vm_compute in sec_bytes (tl_log_setup_sec e_static).
Definition append_bytes : list Z := Eval vm_compute in sec_bytes (tl_log_append_sec e_static).
Definition read_bytes   : list Z := Eval vm_compute in sec_bytes (tl_log_read_sec e_static).
Definition trunc_bytes  : list Z := Eval vm_compute in sec_bytes (tl_log_truncate_prefix_sec e_static).
Definition flush_bytes  : list Z := Eval vm_compute in sec_bytes (tl_log_flush_sec e_static).
Definition stat_bytes   : list Z := Eval vm_compute in sec_bytes (tl_log_stat_sec e_static).

(* main and tl_log; zero elsewhere, the data of tl_log and the stack too. *)
Definition s0_mem : memory :=
        put_bytes 0x10000 main_bytes (
        put_bytes 0x11000 setup_bytes (
        put_bytes 0x11400 append_bytes (
        put_bytes 0x11800 read_bytes (
        put_bytes 0x11c00 trunc_bytes (
        put_bytes 0x12000 flush_bytes (
        put_bytes 0x12400 stat_bytes
                zero_mem)))))).

(* The regs of `conf_default`, the PC at main, the stack pointer at the
        end of the stack. *)
Definition s0_regs : T.regstate :=
        T.register_set (T.R_bitvector_64 T.PC) (definitions.Z_to_bv 64 0x10000) (
        T.register_set (T.R_bitvector_64 T.x2) (definitions.Z_to_bv 64 0x4000000000) (
        T.register_set (T.R_Privilege T.cur_privilege) conf_cur_privilege (
        T.register_set (T.R_bitvector_64 T.misa) conf_misa (
        T.register_set (T.R_bitvector_64 T.mstatus) (Values.mword_of_int 0xa00000000) (
        T.register_set (T.R_bitvector_64 T.mie) conf_mie (
        T.register_set (T.R_bitvector_64 T.satp) (Values.mword_of_int 0x0) (
        T.register_set (T.R_bitvector_64 T.senvcfg) (Values.mword_of_int 0x0) (
        T.register_set (T.R_vector_64_bitvector_8 T.pmpcfg_n)
                (Values.vec_update_dec (Values.vector_init 64 (Values.mword_of_int 0x0)) 0
                        conf_pmpcfg0) (
        T.register_set (T.R_vector_64_bitvector_64 T.pmpaddr_n)
                (Values.vec_update_dec (Values.vector_init 64 (Values.mword_of_int 0x0)) 0
                        conf_pmpaddr0) (
        T.register_set (T.R_bitvector_1 T.elp) conf_elp (
        T.register_set (T.R_HartState T.hart_state) conf_hart_state (
        T.register_set (T.R_list_PMA_Region T.pma_regions) conf_pma_regions (
        T.register_set (T.R_option_bitvector_64 T.htif_tohost_base) conf_htif_tohost_base
                T.init_regstate))))))))))))).

Definition s0 : state :=
        Build_state s0_regs s0_mem.

Lemma s0_init :
        conf_default s0.
Proof.
        unfold conf_default.
        repeat match goal with |- _ /\ _ => split end.
        all: closed_eq.
Qed.

(* A section in the memory of `s0`. *)
Ltac src_tac sec a v :=
        let l := eval vm_compute in sec in
        change sec with l;
        change a with v;
        cbn [exec_init_src_1 _init_s_text _init_s_data];
        repeat match goal with |- _ /\ _ => split end;
        first [ exact I | instr_intro | closed_eq ].

Lemma s0_main :
        exec_init_src_1 (main_sec e_linked) (e_linked "main"%string) s0.
Proof.
        src_tac (main_sec e_linked) (e_linked "main"%string) 0x10000.
Qed.

Lemma s0_data :
        exec_init_src_1 _tl_log_sec (e_static ".tl_log"%string) s0.
Proof.
        src_tac _tl_log_sec (e_static ".tl_log"%string) 0x100000.
Qed.

Lemma s0_setup :
        exec_init_src_1 (tl_log_setup_sec e_static) (e_static "tl_log_setup"%string) s0.
Proof.
        src_tac (tl_log_setup_sec e_static) (e_static "tl_log_setup"%string) 0x11000.
Qed.

Lemma s0_append :
        exec_init_src_1 (tl_log_append_sec e_static) (e_static "tl_log_append"%string) s0.
Proof.
        src_tac (tl_log_append_sec e_static) (e_static "tl_log_append"%string) 0x11400.
Qed.

Lemma s0_read :
        exec_init_src_1 (tl_log_read_sec e_static) (e_static "tl_log_read"%string) s0.
Proof.
        src_tac (tl_log_read_sec e_static) (e_static "tl_log_read"%string) 0x11800.
Qed.

Lemma s0_trunc :
        exec_init_src_1 (tl_log_truncate_prefix_sec e_static) (e_static "tl_log_truncate_prefix"%string) s0.
Proof.
        src_tac (tl_log_truncate_prefix_sec e_static) (e_static "tl_log_truncate_prefix"%string) 0x11c00.
Qed.

Lemma s0_flush :
        exec_init_src_1 (tl_log_flush_sec e_static) (e_static "tl_log_flush"%string) s0.
Proof.
        src_tac (tl_log_flush_sec e_static) (e_static "tl_log_flush"%string) 0x12000.
Qed.

Lemma s0_stat :
        exec_init_src_1 (tl_log_stat_sec e_static) (e_static "tl_log_stat"%string) s0.
Proof.
        src_tac (tl_log_stat_sec e_static) (e_static "tl_log_stat"%string) 0x12400.
Qed.

(* ========================================================================== *)
(* The states of a run                                                        *)
(* ========================================================================== *)

(* The memory outside the data of tl_log is that of `s0`. *)
Definition kept (s : state) : Prop :=
        mem_kept 0x100000 0x100030 s0 s.

Definition base (s : state) : Prop :=
        conf_default s /\ kept s.

(* A word of the data of tl_log. *)
Definition dw (a v : Z) (s : state) : Prop :=
        mw (st_mem s) a = v.

Lemma base_only l s s' :
        only l s s' ->
        base s ->
        forallb (fun r => negb (reg_in l r)) preserve_conf_regs = true ->
                base s'.
Proof.
        intros Ho (Hc & Hk) Hf. split; [exact (conf_default_only l s s' Hf Ho Hc) |].
        intros a Ha. rewrite (proj1 Ho). exact (Hk a Ha).
Qed.

Lemma base_elp l s s' :
        only l s s' ->
        T.register_lookup (T.R_bitvector_1 T.elp) (st_regs s') = Values.mword_of_int 0 ->
        base s ->
        forallb (fun r => negb (reg_in l r)) preserve_conf_regs_elp = true ->
                base s'.
Proof.
        intros Ho He (Hc & Hk) Hf. split.
        - apply (conf_keep s s'); [| exact Hc].
          apply (preserve_conf_only_elp l s s' Hf Ho). rewrite He. symmetry.
          destruct Hc as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E & _). exact E.
        - intros a Ha. rewrite (proj1 Ho). exact (Hk a Ha).
Qed.

Lemma mem_eq_of_mb (m m' : memory) a :
        mb m' (definitions.bv_unsigned a) = mb m (definitions.bv_unsigned a) ->
                m' a = m a.
Proof.
        unfold mb. rewrite !definitions.Z_to_bv_bv_unsigned. intros H.
        apply definitions.bv_eq. exact H.
Qed.

Lemma base_store l A V s s' :
        only l (Build_state (st_regs s) (_mem_write (st_mem s) (definitions.Z_to_bv 64 A) 4 V)) s' ->
        base s ->
        0x100000 <= A ->
        A + 4 <= 0x100030 ->
        forallb (fun r => negb (reg_in l r)) preserve_conf_regs = true ->
                base s'.
Proof.
        intros Ho (Hc & Hk) HA HA' Hf. split; [exact (conf_default_only l _ s' Hf Ho Hc) |].
        intros a Ha. rewrite (proj1 Ho). cbn [st_mem]. rewrite <- (Hk a Ha).
        apply (mem_eq_of_mb (st_mem s) (_mem_write (st_mem s) (definitions.Z_to_bv 64 A) 4 V) a).
        pose proof (definitions.bv_unsigned_in_range _ a) as Hr.
        unfold definitions.bv_modulus in Hr.
        apply mem_write_out; [lia | lia | exact Hr | lia].
Qed.

Lemma dw_only l s s' a v :
        only l s s' ->
        dw a v s ->
                dw a v s'.
Proof.
        intros (Hm & _) H. unfold dw in *. rewrite Hm. exact H.
Qed.

Lemma dw_store l A V s s' b w :
        only l (Build_state (st_regs s) (_mem_write (st_mem s) (definitions.Z_to_bv 64 A) 4 V)) s' ->
        dw b w s ->
        0 <= A ->
        A + 4 <= 2 ^ 64 ->
        0 <= b ->
        b + 4 <= 2 ^ 64 ->
        (b + 4 <= A \/ A + 4 <= b) ->
                dw b w s'.
Proof.
        intros (Hm & _) H HA HA' Hb Hb' Hd. unfold dw in *. rewrite Hm. cbn [st_mem].
        rewrite mw_write_other by assumption. exact H.
Qed.

Lemma dw_store_same l A v s s' v' :
        only l (Build_state (st_regs s)
                (_mem_write (st_mem s) (definitions.Z_to_bv 64 A) 4 (definitions.Z_to_bv 32 v))) s' ->
        0 <= A ->
        A + 4 <= 2 ^ 64 ->
        v mod 2 ^ 32 = v' ->
                dw A v' s'.
Proof.
        intros (Hm & _) HA HA' Hv. unfold dw. rewrite Hm. cbn [st_mem].
        rewrite mw_write_same by assumption. exact Hv.
Qed.

Lemma reg_eqv r v v' s :
        reg r v s ->
        v = v' ->
                reg r v' s.
Proof.
        intros H <-. exact H.
Qed.

Lemma reg_store l m r v s s' :
        only l (Build_state (st_regs s) m) s' ->
        reg r v s ->
        reg_in l (T.R_bitvector_64 r) = false ->
                reg r v s'.
Proof.
        intros Ho Hv Hr. exact (reg_only l r v _ s' Ho Hv Hr).
Qed.

(* The code is where it is in `s0`. *)
Lemma code_w a w s :
        base s ->
        0 <= a ->
        a + 4 <= 0x100000 ->
        mem_word a w s0 ->
                mem_word a w s.
Proof.
        intros (_ & Hk) H0 H1 Hw.
        exact (mem_word_kept 0x100000 0x100030 a w s0 s Hk H0 ltac:(lia) ltac:(lia) Hw).
Qed.

(* The states of the file. *)
Definition fidle : FT.state :=
        FT.Build_state false None None nil FT.arg_setup (FT.res_setup 0).

Definition f_call : FT.state :=
        FT.Build_state false (Some "tl_file_setup"%string) None nil FT.arg_setup (FT.res_setup 0).

Definition f_done : FT.state :=
        FT.Build_state false None (Some false) nil FT.arg_setup (FT.res_setup (-1)).

(* ========================================================================== *)
(* A step of a run                                                            *)
(* ========================================================================== *)

(* A step: none, an instruction below the libc and the file, or the return
        of tl_file_setup. *)
Definition nt_step (x x' : state * FT.state) : Prop :=
        x' = x
        \/ (exec_eval_step_1 (fst x) (fst x')
                /\ 0x10000 <= _pc_addr (fst x) < 0x14000
                /\ FT._st_op (snd x) = None
                /\ FT._st_reset (snd x') = false
                /\ FT.st_setup (snd x') = FT.st_setup (snd x)
                /\ FT.st_log (snd x') = FT.st_log (snd x))
        \/ (_pc_addr (fst x) = 0x14000
                /\ FG.setup_stepcond (fst x) (fst x') (snd x')
                /\ FT._st_op (snd x) = Some "tl_file_setup"%string
                /\ FT._st_reset (snd x') = false
                /\ FT.st_log (snd x') = FT.st_log (snd x)
                /\ FT.st_arg (snd x) = FT.arg_setup
                /\ exists r,
                        FT.st_res (snd x') = FT.res_setup r
                        /\ FT.fs_op_setup r (FT.st_setup (snd x)) (FT.st_setup (snd x'))).

(* The labels and the arguments of the file. *)
Definition inv (x : state * FT.state) : Prop :=
        FG.tl_file_labels_eq e_static (fst x) (snd x)
        /\ FG.tl_file_args_eq e_static (fst x) (snd x).

Ltac fadr :=
        try change (e_static "tl_file_setup"%string) with 0x14000 in *;
        try change (e_static "tl_file_pread"%string) with 0x14100 in *;
        try change (e_static "tl_file_pwrite"%string) with 0x14200 in *;
        try change (e_static "tl_file_fdatasync"%string) with 0x14300 in *.

Ltac ladr :=
        try change (e_linked "printf"%string) with 0x15000 in *;
        try change (e_linked "exit"%string) with 0x15100 in *;
        try change (e_linked "getrandom"%string) with 0x15200 in *.

Lemma inv_off s f :
        FT._st_op f = None ->
        (_pc_addr s < 0x14000 \/ 0x14300 < _pc_addr s) ->
                inv (s, f).
Proof.
        intros Hop Hpc.
        unfold inv, FG.tl_file_labels_eq, FG.tl_file_args_eq,
                FG.setup_labels_eq, FG.pread_labels_eq, FG.pwrite_labels_eq, FG.fdatasync_labels_eq,
                FG.setup_at_label, FG.pread_at_label, FG.pwrite_at_label, FG.fdatasync_at_label.
        cbn [fst snd]. rewrite Hop. fadr.
        repeat split; intros H; exfalso; first [ lia | discriminate H ].
Qed.

Lemma inv_call s :
        _pc_addr s = 0x14000 ->
                inv (s, f_call).
Proof.
        intros Hpc.
        unfold inv, FG.tl_file_labels_eq, FG.tl_file_args_eq,
                FG.setup_labels_eq, FG.pread_labels_eq, FG.pwrite_labels_eq, FG.fdatasync_labels_eq,
                FG.setup_at_label, FG.pread_at_label, FG.pwrite_at_label, FG.fdatasync_at_label,
                FG.setup_arg_eq, f_call.
        cbn [fst snd FT._st_op FT.st_arg]. fadr.
        repeat split; intros;
                first [ reflexivity | assumption | (exfalso; lia) | (exfalso; discriminate) ].
Qed.

Lemma nt_instr s s' f f' :
        exec_eval_step_1 s s' ->
        0x10000 <= _pc_addr s < 0x14000 ->
        FT._st_op f = None ->
        FT._st_reset f' = false ->
        FT.st_setup f' = FT.st_setup f ->
        FT.st_log f' = FT.st_log f ->
                nt_step (s, f) (s', f').
Proof.
        intros H1 Hpc Hop Hr Hs Hl. right. left. cbn [fst snd].
        exact (conj H1 (conj Hpc (conj Hop (conj Hr (conj Hs Hl))))).
Qed.

(* The premises of an instruction lemma. *)
Ltac pre Hb :=
        first
                [ assumption
                | (apply mem_read_of_mw; assumption)
                | (apply code_w; [ exact Hb | lia | lia | closed_eq ])
                | exact (proj1 Hb)
                | reflexivity
                | lia
                | (vm_compute; congruence) ].

Ltac fill Hb H :=
        lazymatch type of H with
                | ?A -> _ =>
                        let P := fresh "P" in
                        assert (P : A) by pre Hb;
                        specialize (H P); clear P; fill Hb H
                | _ => idtac
                end.

Ltac fill_all H :=
        match goal with Hb : base _ |- _ => fill Hb H end.

(* A stage: its facts, and the labels of the file before the step. *)
Ltac st_open :=
        let H := fresh "H" in
        intros s H; hnf in H;
        repeat match goal with
                | H' : _ /\ _ |- _ => destruct H' as (? & ?)
                end.

Ltac pc_of s :=
        match goal with Hp : reg T.PC ?v s |- _ => rewrite (reg_pc v s Hp ltac:(lia)) end.

Ltac st_inv :=
        split; [
        match goal with |- inv (?s, _) =>
                apply inv_off; [ reflexivity | pc_of s; lia ]
        end | ].

(* The step of an instruction from `s` to `s'`, by `Ho`. *)
Ltac st_step s s' Ho :=
        exists s'; split;
        [ apply nt_instr; [ exact (step_1_of s s' Ho) | pc_of s; lia | reflexivity .. ] | ].

(* The facts of the next stage. *)
Ltac carry :=
        match goal with Hb : base ?s, Hl : only _ _ ?s' |- _ =>
        hnf;
        repeat match goal with |- _ /\ _ => split end;
        first
                [ assumption
                | (eapply base_store; [ exact Hl | exact Hb | lia | lia | reflexivity ])
                | (eapply base_elp; [ exact Hl | assumption | exact Hb | reflexivity ])
                | (eapply base_only; [ exact Hl | exact Hb | reflexivity ])
                | (eapply reg_only; [ exact Hl | eassumption | reflexivity ])
                | (eapply reg_store; [ exact Hl | eassumption | reflexivity ])
                | (eapply reg_eqv; [ eassumption | reflexivity ])
                | (eapply dw_store_same; [ exact Hl | lia | lia | reflexivity ])
                | (eapply dw_store; [ exact Hl | eassumption | lia | lia | lia | lia | lia ])
                | (eapply dw_only; [ exact Hl | eassumption ]) ]
        end.

(* From `p` with the file `f`, a step to `q` with the file `f'`. *)
Definition next_st (p : state -> Prop) (f : FT.state) (q : state -> Prop) (f' : FT.state) : Prop :=
        forall s,
        p s ->
                inv (s, f)
                /\ exists s', nt_step (s, f) (s', f') /\ q s'.

(* ========================================================================== *)
(* The stages: main calls tl_log_setup, tl_file_setup fails, exit(1)          *)
(* ========================================================================== *)

Definition p0 (s : state) : Prop :=
        base s /\ reg T.PC 0x10000 s /\ reg T.x2 0x4000000000 s /\ dw 0x100000 0 s.

Definition p1 (s : state) : Prop :=
        base s /\ reg T.PC 0x10004 s /\ dw 0x100000 0 s.

Definition p2 (s : state) : Prop :=
        base s /\ reg T.PC 0x10008 s /\ reg T.x1 0x11000 s /\ dw 0x100000 0 s.

Definition p3 (s : state) : Prop :=
        base s /\ reg T.PC 0x11000 s /\ reg T.x1 0x1000c s /\ dw 0x100000 0 s.

Definition p4 (s : state) : Prop :=
        base s /\ reg T.PC 0x11004 s /\ reg T.x1 0x1000c s /\ reg T.x5 0x100000 s
        /\ dw 0x100000 0 s.

Definition p5 (s : state) : Prop :=
        base s /\ reg T.PC 0x11008 s /\ reg T.x1 0x1000c s /\ reg T.x5 0x100000 s
        /\ dw 0x100000 0 s.

Definition p6 (s : state) : Prop :=
        base s /\ reg T.PC 0x1100c s /\ reg T.x1 0x1000c s /\ reg T.x5 0x100000 s
        /\ dw 0x100000 0 s /\ dw 0x100018 0x1000c s.

Definition p7 (s : state) : Prop :=
        base s /\ reg T.PC 0x11010 s /\ reg T.x5 0x100000 s /\ reg T.x6 0 s
        /\ dw 0x100000 0 s /\ dw 0x100018 0x1000c s.

Definition p8 (s : state) : Prop :=
        base s /\ reg T.PC 0x11014 s /\ reg T.x5 0x100000 s
        /\ dw 0x100000 0 s /\ dw 0x100018 0x1000c s /\ dw 0x10001c 0 s.

Definition p9 (s : state) : Prop :=
        base s /\ reg T.PC 0x11018 s /\ reg T.x5 0x100000 s /\ reg T.x6 0 s
        /\ dw 0x100018 0x1000c s /\ dw 0x10001c 0 s.

Definition p10 (s : state) : Prop :=
        base s /\ reg T.PC 0x1101c s /\ reg T.x5 0x100000 s /\ reg T.x6 0 s
        /\ dw 0x100018 0x1000c s /\ dw 0x10001c 0 s.

Definition p11 (s : state) : Prop :=
        base s /\ reg T.PC 0x11020 s /\ reg T.x5 0x100000 s /\ reg T.x6 0 s /\ reg T.x7 1 s
        /\ dw 0x100018 0x1000c s /\ dw 0x10001c 0 s.

Definition p12 (s : state) : Prop :=
        base s /\ reg T.PC 0x11024 s /\ reg T.x5 0x100000 s /\ reg T.x6 0 s
        /\ dw 0x100018 0x1000c s /\ dw 0x10001c 0 s.

Definition p13 (s : state) : Prop :=
        base s /\ reg T.PC 0x11028 s /\ reg T.x5 0x100000 s
        /\ dw 0x100018 0x1000c s /\ dw 0x10001c 0 s.

Definition p14 (s : state) : Prop :=
        base s /\ reg T.PC 0x1102c s /\ reg T.x5 0x100000 s /\ reg T.x6 2 s
        /\ dw 0x100018 0x1000c s /\ dw 0x10001c 0 s.

Definition p15 (s : state) : Prop :=
        base s /\ reg T.PC 0x11030 s
        /\ dw 0x100018 0x1000c s /\ dw 0x10001c 0 s.

Definition p16 (s : state) : Prop :=
        base s /\ reg T.PC 0x11034 s /\ reg T.x1 0x14000 s
        /\ dw 0x100018 0x1000c s /\ dw 0x10001c 0 s.

Definition p17 (s : state) : Prop :=
        base s /\ reg T.PC 0x14000 s /\ reg T.x1 0x11038 s
        /\ dw 0x100018 0x1000c s /\ dw 0x10001c 0 s.

Definition p18 (s : state) : Prop :=
        base s /\ reg T.PC 0x11038 s /\ reg T.x10 (-1) s
        /\ dw 0x100018 0x1000c s /\ dw 0x10001c 0 s.

Definition p19 (s : state) : Prop :=
        base s /\ reg T.PC 0x110b4 s
        /\ dw 0x100018 0x1000c s /\ dw 0x10001c 0 s.

Definition p20 (s : state) : Prop :=
        base s /\ reg T.PC 0x110b8 s /\ reg T.x10 (-1) s
        /\ dw 0x100018 0x1000c s /\ dw 0x10001c 0 s.

Definition p21 (s : state) : Prop :=
        base s /\ reg T.PC 0x110bc s /\ reg T.x10 (-1) s /\ reg T.x5 0x100000 s
        /\ dw 0x100018 0x1000c s /\ dw 0x10001c 0 s.

Definition p22 (s : state) : Prop :=
        base s /\ reg T.PC 0x110c0 s /\ reg T.x10 (-1) s /\ reg T.x5 0x100000 s
        /\ dw 0x100018 0x1000c s /\ dw 0x10001c 0 s.

Definition p23 (s : state) : Prop :=
        base s /\ reg T.PC 0x110c4 s /\ reg T.x10 (-1) s /\ reg T.x5 0x100000 s /\ reg T.x6 0 s
        /\ dw 0x100018 0x1000c s.

Definition p24 (s : state) : Prop :=
        base s /\ reg T.PC 0x110c8 s /\ reg T.x10 (-1) s /\ reg T.x5 0x100000 s /\ reg T.x6 0 s
        /\ dw 0x100018 0x1000c s.

Definition p25 (s : state) : Prop :=
        base s /\ reg T.PC 0x110cc s /\ reg T.x10 (-1) s /\ reg T.x6 0 s /\ reg T.x1 0x1000c s.

Definition p26 (s : state) : Prop :=
        base s /\ reg T.PC 0x110d0 s /\ reg T.x10 (-1) s /\ reg T.x6 0 s
        /\ reg T.x1 0x1000c00000000 s.

Definition p27 (s : state) : Prop :=
        base s /\ reg T.PC 0x110d4 s /\ reg T.x10 (-1) s /\ reg T.x6 0 s /\ reg T.x1 0x1000c s.

Definition p28 (s : state) : Prop :=
        base s /\ reg T.PC 0x110d8 s /\ reg T.x10 (-1) s /\ reg T.x1 0x1000c s.

Definition p29 (s : state) : Prop :=
        base s /\ reg T.PC 0x1000c s /\ reg T.x10 (-1) s.

Definition p30 (s : state) : Prop :=
        base s /\ reg T.PC 0x100f0 s.

Definition p31 (s : state) : Prop :=
        base s /\ reg T.PC 0x100f4 s.

Definition p32 (s : state) : Prop :=
        base s /\ reg T.PC 0x100f8 s /\ reg T.x1 0x15000 s.

Definition p33 (s : state) : Prop :=
        base s /\ reg T.PC 0x15100 s.

Lemma p0_s0 :
        p0 s0.
Proof.
        split; [split; [exact s0_init | intros a _; reflexivity] |].
        split; [unfold reg; closed_eq |].
        split; [unfold reg; closed_eq |].
        unfold dw. vm_compute. reflexivity.
Qed.

(* main *)

Lemma t0 : next_st p0 fidle p1 fidle.
Proof.
        st_open. st_inv.
        pose proof (ntm_0 0 true s) as J. fill_all J.
        destruct J as (s' & Ho & Hl & Hpc' & Hv).
        st_step s s' Ho. carry.
Qed.

Lemma t1 : next_st p1 fidle p2 fidle.
Proof.
        st_open. st_inv.
        pose proof (ntm_1 0 true s) as J. fill_all J.
        destruct J as (s' & Ho & Hl & Hpc' & Hv).
        st_step s s' Ho. carry.
Qed.

Lemma t2 : next_st p2 fidle p3 fidle.
Proof.
        st_open. st_inv.
        pose proof (ntm_2 0 true s) as J. fill_all J.
        destruct J as (s' & Ho & Hl & He & Hpc' & Hv).
        st_step s s' Ho. carry.
Qed.

(* tl_log_setup, to the call of tl_file_setup *)

Lemma t3 : next_st p3 fidle p4 fidle.
Proof.
        st_open. st_inv.
        pose proof (setup_0 0 true s) as J. fill_all J.
        destruct J as (s' & Ho & Hl & Hpc' & Hv).
        st_step s s' Ho. carry.
Qed.

Lemma t4 : next_st p4 fidle p5 fidle.
Proof.
        st_open. st_inv.
        pose proof (setup_1 0 true s 0x100000) as J. fill_all J.
        destruct J as (s' & Ho & Hl & Hpc' & Hv).
        st_step s s' Ho. carry.
Qed.

Lemma t5 : next_st p5 fidle p6 fidle.
Proof.
        st_open. st_inv.
        pose proof (setup_2 0 true s 0x1000c) as J. fill_all J.
        destruct J as (s' & Ho & Hl & Hpc').
        st_step s s' Ho. carry.
Qed.

Lemma t6 : next_st p6 fidle p7 fidle.
Proof.
        st_open. st_inv.
        pose proof (setup_3 0 true s 0x1000c) as J. fill_all J.
        destruct J as (s' & Ho & Hl & Hpc' & Hv).
        st_step s s' Ho. carry.
Qed.

Lemma t7 : next_st p7 fidle p8 fidle.
Proof.
        st_open. st_inv.
        pose proof (setup_4 0 true s 0) as J. fill_all J.
        destruct J as (s' & Ho & Hl & Hpc').
        st_step s s' Ho. carry.
Qed.

Lemma t8 : next_st p8 fidle p9 fidle.
Proof.
        st_open. st_inv.
        pose proof (setup_5 0 true s 0) as J. fill_all J.
        destruct J as (s' & Ho & Hl & Hpc' & Hv).
        st_step s s' Ho. carry.
Qed.

Lemma t9 : next_st p9 fidle p10 fidle.
Proof.
        st_open. st_inv.
        pose proof (setup_6 0 true s) as J. fill_all J.
        destruct J as (s' & Ho & Hl & Hpc' & Hv).
        st_step s s' Ho. carry.
Qed.

Lemma t10 : next_st p10 fidle p11 fidle.
Proof.
        st_open. st_inv.
        pose proof (setup_7 0 true s) as J. fill_all J.
        destruct J as (s' & Ho & Hl & Hpc' & Hv).
        st_step s s' Ho. carry.
Qed.

Lemma t11 : next_st p11 fidle p12 fidle.
Proof.
        st_open. st_inv.
        pose proof (setup_8_n 0 true s 0 1) as J. fill_all J.
        destruct J as (s' & Ho & Hl & Hpc').
        st_step s s' Ho. carry.
Qed.

Lemma t12 : next_st p12 fidle p13 fidle.
Proof.
        st_open. st_inv.
        pose proof (setup_9_n 0 true s 0) as J. fill_all J.
        destruct J as (s' & Ho & Hl & Hpc').
        st_step s s' Ho. carry.
Qed.

Lemma t13 : next_st p13 fidle p14 fidle.
Proof.
        st_open. st_inv.
        pose proof (setup_10 0 true s) as J. fill_all J.
        destruct J as (s' & Ho & Hl & Hpc' & Hv).
        st_step s s' Ho. carry.
Qed.

Lemma t14 : next_st p14 fidle p15 fidle.
Proof.
        st_open. st_inv.
        pose proof (setup_11 0 true s 2) as J. fill_all J.
        destruct J as (s' & Ho & Hl & Hpc').
        st_step s s' Ho. carry.
Qed.

Lemma t15 : next_st p15 fidle p16 fidle.
Proof.
        st_open. st_inv.
        pose proof (setup_12 0 true s) as J. fill_all J.
        destruct J as (s' & Ho & Hl & Hpc' & Hv).
        st_step s s' Ho. carry.
Qed.

Lemma t16 : next_st p16 fidle p17 f_call.
Proof.
        st_open. st_inv.
        pose proof (setup_13 0 true s) as J. fill_all J.
        destruct J as (s' & Ho & Hl & He & Hpc' & Hv).
        st_step s s' Ho. carry.
Qed.

(* tl_file_setup returns -1 *)

Definition sret (s : state) : state :=
        set_reg (T.R_bitvector_64 T.x10) (definitions.Z_to_bv 64 (-1)) (ret_to 0x11038 s).

Lemma sret_only s :
        only (T.R_bitvector_64 T.PC :: T.R_bitvector_64 T.x10 :: nil) s (sret s).
Proof.
        unfold sret, ret_to. only_tac.
Qed.

Lemma sret_pc s :
        reg T.PC 0x11038 (sret s).
Proof.
        unfold reg, sret. rewrite lookup_set_other by reflexivity. apply ret_to_pc.
Qed.

Lemma sret_a0 s :
        reg T.x10 (-1) (sret s).
Proof.
        unfold reg, sret. apply lookup_set_same.
Qed.

Lemma sret_res s :
        abi_signed_res0 (sret s) = -1.
Proof.
        unfold abi_signed_res0, abi_signed_a0, _state_regs_to_signed_z, st_regs_read, _regs_read, sret.
        rewrite lookup_set_same. reflexivity.
Qed.

Lemma t17 : next_st p17 f_call p18 f_done.
Proof.
        intros s (Hb & Hpc & X1 & D18 & D1c).
        pose proof (reg_pc _ _ Hpc ltac:(lia)) as Ep.
        split; [exact (inv_call s Ep) |].
        exists (sret s). split.
        - right. right. cbn [fst snd].
          split; [exact Ep |].
          split; [split; [split; [| split] |] |].
          + exact (abi_stepcond_only (T.R_bitvector_64 T.PC :: T.R_bitvector_64 T.x10 :: nil)
                    s (sret s) eq_refl (sret_only s)).
          + unfold abi_opt_stepcond_preserve_mem. reflexivity.
          + unfold abi_opt_stepcond_return, abi_ra. rewrite (reg_pc _ _ (sret_pc s) ltac:(lia)).
            rewrite (reg_abi _ _ _ X1 ltac:(lia)). reflexivity.
          + unfold FG.setup_ret_eq. rewrite sret_res. reflexivity.
          + split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
            split; [reflexivity |]. exists (-1). split; [reflexivity |].
            right. left. split; [reflexivity | split; reflexivity].
        - pose proof (sret_only s) as Hl. pose proof (sret_pc s). pose proof (sret_a0 s). carry.
Qed.

(* tl_log_setup returns -1 *)

Lemma t18 : next_st p18 f_done p19 f_done.
Proof.
        st_open. st_inv.
        pose proof (setup_14_t 0 true s (-1)) as J. fill_all J.
        destruct J as (s' & Ho & Hl & Hpc').
        st_step s s' Ho. carry.
Qed.

Lemma t19 : next_st p19 f_done p20 f_done.
Proof.
        st_open. st_inv.
        pose proof (setup_45 0 true s) as J. fill_all J.
        destruct J as (s' & Ho & Hl & Hpc' & Hv).
        st_step s s' Ho. carry.
Qed.

Lemma t20 : next_st p20 f_done p21 f_done.
Proof.
        st_open. st_inv.
        pose proof (setup_46 0 true s) as J. fill_all J.
        destruct J as (s' & Ho & Hl & Hpc' & Hv).
        st_step s s' Ho. carry.
Qed.

Lemma t21 : next_st p21 f_done p22 f_done.
Proof.
        st_open. st_inv.
        pose proof (setup_47 0 true s 0x100000) as J. fill_all J.
        destruct J as (s' & Ho & Hl & Hpc' & Hv).
        st_step s s' Ho. carry.
Qed.

Lemma t22 : next_st p22 f_done p23 f_done.
Proof.
        st_open. st_inv.
        pose proof (setup_48 0 true s 0) as J. fill_all J.
        destruct J as (s' & Ho & Hl & Hpc' & Hv).
        st_step s s' Ho. carry.
Qed.

Lemma t23 : next_st p23 f_done p24 f_done.
Proof.
        st_open. st_inv.
        pose proof (setup_49 0 true s 0) as J. fill_all J.
        destruct J as (s' & Ho & Hl & Hpc' & Hv).
        st_step s s' Ho. carry.
Qed.

Lemma t24 : next_st p24 f_done p25 f_done.
Proof.
        st_open. st_inv.
        pose proof (setup_50 0 true s 0x1000c) as J. fill_all J.
        destruct J as (s' & Ho & Hl & Hpc' & Hv).
        st_step s s' Ho. carry.
Qed.

Lemma t25 : next_st p25 f_done p26 f_done.
Proof.
        st_open. st_inv.
        pose proof (setup_51 0 true s 0x1000c) as J. fill_all J.
        destruct J as (s' & Ho & Hl & Hpc' & Hv).
        st_step s s' Ho. carry.
Qed.

Lemma t26 : next_st p26 f_done p27 f_done.
Proof.
        st_open. st_inv.
        pose proof (setup_52 0 true s 0x1000c00000000) as J. fill_all J.
        destruct J as (s' & Ho & Hl & Hpc' & Hv).
        st_step s s' Ho. carry.
Qed.

Lemma t27 : next_st p27 f_done p28 f_done.
Proof.
        st_open. st_inv.
        pose proof (setup_53 0 true s 0x1000c 0) as J. fill_all J.
        destruct J as (s' & Ho & Hl & Hpc' & Hv).
        st_step s s' Ho. carry.
Qed.

Lemma t28 : next_st p28 f_done p29 f_done.
Proof.
        st_open. st_inv.
        pose proof (setup_54 0 true s 0x1000c) as J. fill_all J.
        destruct J as (s' & Ho & Hl & He & Hpc').
        st_step s s' Ho. carry.
Qed.

(* main: exit(1) *)

Lemma t29 : next_st p29 f_done p30 f_done.
Proof.
        st_open. st_inv.
        pose proof (ntm_3_t 0 true s (-1)) as J. fill_all J.
        destruct J as (s' & Ho & Hl & Hpc').
        st_step s s' Ho. carry.
Qed.

Lemma t30 : next_st p30 f_done p31 f_done.
Proof.
        st_open. st_inv.
        pose proof (ntm_60 0 true s) as J. fill_all J.
        destruct J as (s' & Ho & Hl & Hpc' & Hv).
        st_step s s' Ho. carry.
Qed.

Lemma t31 : next_st p31 f_done p32 f_done.
Proof.
        st_open. st_inv.
        pose proof (ntm_61 0 true s) as J. fill_all J.
        destruct J as (s' & Ho & Hl & Hpc' & Hv).
        st_step s s' Ho. carry.
Qed.

Lemma t32 : next_st p32 f_done p33 f_done.
Proof.
        st_open. st_inv.
        pose proof (ntm_62 0 true s) as J. fill_all J.
        destruct J as (s' & Ho & Hl & He & Hpc' & Hv).
        st_step s s' Ho. carry.
Qed.

(* ========================================================================== *)
(* A run to the exit                                                          *)
(* ========================================================================== *)

Definition final (x : state * FT.state) : Prop :=
        _pc_addr (fst x) = 0x15100 /\ FT._st_op (snd x) = None.

(* A run from `x`: it reaches the exit, and stays there. *)
Definition runs (x : state * FT.state) : Prop :=
        exists g : nat -> state * FT.state,
        g 0%nat = x
        /\ (forall n, inv (g n) /\ nt_step (g n) (g (S n)))
        /\ exists N,
                final (g N)
                /\ forall n, (N <= n)%nat -> g n = g N.

Lemma runs_step x x' :
        inv x ->
        nt_step x x' ->
        runs x' ->
                runs x.
Proof.
        intros Hi Hn (g & H0 & Hs & N & HN & Hend).
        exists (fun n => match n with O => x | S n' => g n' end).
        split; [reflexivity |]. split.
        - intros [| n]; cbv beta iota; [rewrite H0; exact (conj Hi Hn) | exact (Hs n)].
        - exists (S N). split; [exact HN |].
          intros [| n] Hn'; [lia | exact (Hend n ltac:(lia))].
Qed.

Lemma runs_next p f q f' :
        next_st p f q f' ->
        (forall s, q s -> runs (s, f')) ->
                forall s, p s -> runs (s, f).
Proof.
        intros Ht Hq s Hp. destruct (Ht s Hp) as (Hi & s' & Hn & Hq').
        exact (runs_step _ _ Hi Hn (Hq s' Hq')).
Qed.

Lemma r33 s :
        p33 s ->
                runs (s, f_done).
Proof.
        intros (_ & Hpc). pose proof (reg_pc _ _ Hpc ltac:(lia)) as Ep.
        assert (Hi : inv (s, f_done)) by (apply inv_off; [reflexivity | lia]).
        exists (fun _ => (s, f_done)). split; [reflexivity |].
        split; [intros _; split; [exact Hi | left; reflexivity] |].
        exists 0%nat. split; [split; [exact Ep | reflexivity] | intros; reflexivity].
Qed.

Lemma nt_run :
        runs (s0, fidle).
Proof.
        refine (runs_next _ _ _ _ t0 _ s0 p0_s0).
        refine (runs_next _ _ _ _ t1 _).
        refine (runs_next _ _ _ _ t2 _).
        refine (runs_next _ _ _ _ t3 _).
        refine (runs_next _ _ _ _ t4 _).
        refine (runs_next _ _ _ _ t5 _).
        refine (runs_next _ _ _ _ t6 _).
        refine (runs_next _ _ _ _ t7 _).
        refine (runs_next _ _ _ _ t8 _).
        refine (runs_next _ _ _ _ t9 _).
        refine (runs_next _ _ _ _ t10 _).
        refine (runs_next _ _ _ _ t11 _).
        refine (runs_next _ _ _ _ t12 _).
        refine (runs_next _ _ _ _ t13 _).
        refine (runs_next _ _ _ _ t14 _).
        refine (runs_next _ _ _ _ t15 _).
        refine (runs_next _ _ _ _ t16 _).
        refine (runs_next _ _ _ _ t17 _).
        refine (runs_next _ _ _ _ t18 _).
        refine (runs_next _ _ _ _ t19 _).
        refine (runs_next _ _ _ _ t20 _).
        refine (runs_next _ _ _ _ t21 _).
        refine (runs_next _ _ _ _ t22 _).
        refine (runs_next _ _ _ _ t23 _).
        refine (runs_next _ _ _ _ t24 _).
        refine (runs_next _ _ _ _ t25 _).
        refine (runs_next _ _ _ _ t26 _).
        refine (runs_next _ _ _ _ t27 _).
        refine (runs_next _ _ _ _ t28 _).
        refine (runs_next _ _ _ _ t29 _).
        refine (runs_next _ _ _ _ t30 _).
        refine (runs_next _ _ _ _ t31 _).
        refine (runs_next _ _ _ _ t32 _).
        exact r33.
Qed.

(* ========================================================================== *)
(* TLA                                                                        *)
(* ========================================================================== *)

Lemma se_id {St : Type} (b : behavior St) :
        util_stuttering_equivalent b b.
Proof.
        exists (fun n => n), (fun n => n).
        split; [intros n; cbv beta; lia |]. split; [intros n; cbv beta; lia |].
        split; [intros y; exists y; reflexivity |]. split; [intros y; exists y; reflexivity |].
        intros n. reflexivity.
Qed.

Lemma se_rel_id {St1 St2 : Type} (r : St1 -> St2 -> Prop) (b : behavior St1) (c : behavior St2) :
        (forall n, r (b n) (c n)) ->
                util_stuttering_equivalent_rel r b c.
Proof.
        intros H. exists (fun n => n), (fun n => n).
        split; [intros n; cbv beta; lia |]. split; [intros n; cbv beta; lia |].
        split; [intros y; exists y; reflexivity |]. split; [intros y; exists y; reflexivity |].
        exact H.
Qed.

(* A behaviour that stays where `A` does not hold. *)
Lemma wf_end_p {St V : Type} (sigma : behavior St) (e : St -> V) (A : property St) N :
        (forall n, (N <= n)%nat -> sigma n = sigma N) ->
        (forall beh, beh 0%nat = sigma N -> ~ A beh) ->
                (\wf A \sub e)%tla sigma.
Proof.
        intros Hend Hno k Hen. exfalso.
        destruct (Hen N) as (beh & H0 & HA & _).
        unfold util_suffix in H0. rewrite Hend in H0 by lia.
        exact (Hno beh H0 HA).
Qed.

Lemma box_intro {St V : Type} (sigma : behavior St) (A : property St) (e : St -> V) :
        (forall k, A (util_suffix sigma k) \/ e (sigma k) = e (sigma (S k))) ->
                ([][A]_ e)%tla sigma.
Proof.
        intros H k. destruct (H k) as [Ha | He].
        - left. exact Ha.
        - right. unfold Unchanged, Lift2, util_suffix. cbv beta.
          rewrite Nat.add_0_r, Nat.add_1_r. exact He.
Qed.

Lemma lift2_at {St : Type} (A : St -> St -> Prop) (sigma : behavior St) k :
        A (sigma k) (sigma (S k)) ->
                (\lift2 A)%tla (util_suffix sigma k).
Proof.
        intros H. unfold Lift2, util_suffix. rewrite Nat.add_0_r, Nat.add_1_r. exact H.
Qed.

Lemma exec_reset_nores (F : property state) (h : behavior state) :
        F h ->
                exec_reset F (fun n => (h n, false)).
Proof.
        intros H. split; [exact eq_refl |]. split.
        - exists h. split; [exact H | intros i _; exact eq_refl].
        - intros k Hk. unfold Lift1, util_suffix in Hk. cbn in Hk. discriminate Hk.
Qed.

(* The steps of the machine in a run. *)
Definition steps (h : behavior state) : Prop :=
        forall i,
        h (S i) = h i
        \/ (exec_eval_step_1 (h i) (h (S i)) /\ 0x10000 <= _pc_addr (h i) < 0x14000)
        \/ _pc_addr (h i) = 0x14000.

(* A section that the PC is never in at a step of the file or at the exit. *)
Definition clear_sec (sec : source_section) (addr : Z) : bool :=
        (addr + _section_size sec <=? 0x14000) || (0x15100 <? addr).

Fixpoint all_clear (e : env) secs : bool :=
        match secs with
                | (sym, sec) :: t => clear_sec sec (e sym) && all_clear e t
                | nil => true
                end.

Lemma clear_ok sec addr p :
        clear_sec sec addr = true ->
        (p = 0x14000 \/ p = 0x15100) ->
                ~ (addr - 1 < p < addr + _section_size sec).
Proof.
        unfold clear_sec. intros H Hp. apply orb_prop in H.
        destruct H as [H | H]; [apply Z.leb_le in H | apply Z.ltb_lt in H]; lia.
Qed.

Lemma next_all e secs h :
        all_clear e secs = true ->
        steps h ->
                exec_next_src e secs h.
Proof.
        induction secs as [| [sym sec] t IH]; intros Hc Hs.
        - exact I.
        - cbn [all_clear] in Hc. apply andb_prop in Hc. destruct Hc as (Hc1 & Hc2).
          split; [exact (IH Hc2 Hs) |].
          apply next_intro. intros i. destruct (Hs i) as [E | [(H1 & _) | Hp]].
          + right. symmetry. exact E.
          + left. intros _. left. exact H1.
          + left. intros Hin. exfalso. apply (clear_ok sec (e sym) _ Hc1 (or_introl Hp)). exact Hin.
Qed.

Lemma fair_all e secs h N :
        all_clear e secs = true ->
        (forall n, (N <= n)%nat -> h n = h N) ->
        _pc_addr (h N) = 0x15100 ->
                exec_fair_src e secs h.
Proof.
        induction secs as [| [sym sec] t IH]; intros Hc Hend HN.
        - exact I.
        - cbn [all_clear] in Hc. apply andb_prop in Hc. destruct Hc as (Hc1 & Hc2).
          split; [exact (IH Hc2 Hend HN) |].
          apply (wf_end_p h exec_vars _ N Hend). intros beh Hb Ha.
          unfold Lift2, exec_fair_src_1 in Ha. rewrite Hb in Ha. destruct Ha as (Hin & _).
          apply (clear_ok sec (e sym) _ Hc1 (or_intror HN)). exact Hin.
Qed.

Lemma exec_ok e src h N :
        conf_default (h 0%nat) ->
        exec_init_pc_1 (e "main"%string) (h 0%nat) ->
        exec_init_sp_1 (conf_stack_addr + conf_stack_size) (h 0%nat) ->
        exec_init_src e (src e) h ->
        all_clear e (src e) = true ->
        steps h ->
        (forall n, (N <= n)%nat -> h n = h N) ->
        _pc_addr (h N) = 0x15100 ->
                exec conf_default e (Some "main"%string) (Some (conf_stack_addr + conf_stack_size)) src h.
Proof.
        intros Hc Hpc Hsp Hi Hcl Hs Hend HN.
        split; [exact Hc |]. split; [exact Hpc |]. split; [exact Hsp |]. split; [exact Hi |].
        split; [exact (next_all e (src e) h Hcl Hs) | exact (fair_all e (src e) h N Hcl Hend HN)].
Qed.

Lemma libc_ok h N :
        steps h ->
        (forall n, (N <= n)%nat -> h n = h N) ->
        _pc_addr (h N) = 0x15100 ->
                unsafe_libc e_linked h.
Proof.
        intros Hs Hend HN.
        assert (Hn : forall a, a <> 0x14000 -> (a < 0x10000 \/ 0x14000 <= a) -> forall i,
                _pc_addr (h i) <> a \/ h i = h (S i)).
        { intros a Ha Ha' i. destruct (Hs i) as [E | [(_ & Hr) | Hp]].
          - right. symmetry. exact E.
          - left. lia.
          - left. lia. }
        split; [| split].
        - split.
          + apply next_intro. intros i. ladr.
            destruct (Hn 0x15000 ltac:(lia) ltac:(lia) i) as [Hne | E]; [left; intros Hp; exfalso; exact (Hne Hp) | right; exact E].
          + apply (wf_end_p h exec_vars _ N Hend). intros beh Hb Ha.
            unfold Lift2 in Ha. rewrite Hb in Ha. destruct Ha as (Hp & _).
            rewrite HN in Hp. vm_compute in Hp. discriminate Hp.
        - apply next_intro. intros i. ladr.
          destruct (Hn 0x15100 ltac:(lia) ltac:(lia) i) as [Hne | E]; [left; intros Hp; exfalso; exact (Hne Hp) | right; exact E].
        - split.
          + apply next_intro. intros i. ladr.
            destruct (Hn 0x15200 ltac:(lia) ltac:(lia) i) as [Hne | E]; [left; intros Hp; exfalso; exact (Hne Hp) | right; exact E].
          + apply (wf_end_p h exec_vars _ N Hend). intros beh Hb Ha.
            unfold Lift2 in Ha. rewrite Hb in Ha. destruct Ha as (Hp & _).
            rewrite HN in Hp. vm_compute in Hp. discriminate Hp.
Qed.

Lemma file_ok g N :
        g 0%nat = (s0, fidle) ->
        (forall n, inv (g n) /\ nt_step (g n) (g (S n))) ->
        final (g N) ->
        (forall n, (N <= n)%nat -> g n = g N) ->
                FG.unsafe_tl_file e_static (fun n => (fst (g n), false)).
Proof.
        intros H0 Hs (HN & HoN) Hend.
        exists (fun n => ((fst (g n), false), snd (g n))).
        split; [exact (se_id (fun n => (fst (g n), false))) |].
        split; [| split; [| split]].
        - (* the file *)
          exists (fun n => snd (g n)). split; [apply se_rel_id; intros n; exact eq_refl |].
          split; [| split].
          + change (FT.st_setup (snd (g 0%nat)) = None /\ FT.st_log (snd (g 0%nat)) = nil).
            rewrite H0. split; reflexivity.
          + apply box_intro. intros k.
            destruct (proj2 (Hs k)) as [E | [(_ & _ & Hop & Hr & Hsu & Hlo) | (_ & _ & Hop & Hr & Hlo & Ha & r & Hre & Hop')]].
            * right. cbv beta. rewrite E. reflexivity.
            * left. left. unfold FT.next_extrn. apply lift2_at. cbv beta.
              split; [rewrite Hop; intros [H | [H | [H | H]]]; discriminate H |].
              exact (conj Hr (conj Hsu Hlo)).
            * left. right. right. left. unfold FT.next_op_setup. apply lift2_at. cbv beta.
              split; [exact Hop |]. split; [exact Hr |]. split; [exact Hlo |].
              rewrite Ha, Hre. exact Hop'.
          + apply (wf_end_p _ _ _ N); [intros n Hn; cbv beta; rewrite (Hend n Hn); reflexivity |].
            intros beh Hb Ha.
            unfold FT.next_op, FT.next_op_setup, FT.next_op_pread, FT.next_op_pwrite,
                    FT.next_op_fdatasync, Or, Lift2 in Ha.
            cbv beta in Ha. rewrite Hb in Ha. cbv beta in Ha.
            destruct Ha as [(H & _) | [(H & _) | [(H & _) | (H & _)]]];
                    rewrite HoN in H; discriminate H.
        - (* the labels *)
          intros k. exact (proj1 (Hs (k + 0)%nat)).
        - (* the steps *)
          apply box_intro. intros k.
          destruct (proj2 (Hs k)) as [E | [(_ & Hpc & _ & Hr & _) | (Hpc & Hsc & _ & Hr & _)]].
          + right. unfold id. cbv beta. rewrite E. reflexivity.
          + left. apply lift2_at. cbv beta zeta. cbn [fst snd].
            split; [rewrite Hr; split; intros H; exact H |].
            intros _. unfold FG.tl_file_stepcond, FG.setup_at_label, FG.pread_at_label,
                    FG.pwrite_at_label, FG.fdatasync_at_label.
            fadr. split; [| split; [| split]]; intros Hp; exfalso; lia.
          + left. apply lift2_at. cbv beta zeta. cbn [fst snd].
            split; [rewrite Hr; split; intros H; exact H |].
            intros _. unfold FG.tl_file_stepcond, FG.setup_at_label, FG.pread_at_label,
                    FG.pwrite_at_label, FG.fdatasync_at_label.
            fadr. split; [intros _ _; exact Hsc |].
            split; [| split]; intros Hp; exfalso; lia.
        - (* fairness *)
          apply (wf_end_p _ _ _ N); [intros n Hn; cbv beta; rewrite (Hend n Hn); reflexivity |].
          intros beh Hb Ha. unfold Lift2 in Ha. rewrite Hb in Ha. cbv beta zeta in Ha.
          cbn [fst snd] in Ha. destruct Ha as (_ & Hf).
          unfold FG.tl_file_fair, FG.setup_at_label, FG.pread_at_label,
                  FG.pwrite_at_label, FG.fdatasync_at_label in Hf.
          fadr.
          destruct Hf as [(Hp & _) | [(Hp & _) | [(Hp & _) | (Hp & _)]]]; lia.
Qed.

Lemma linked_of g N :
        g 0%nat = (s0, fidle) ->
        (forall n, inv (g n) /\ nt_step (g n) (g (S n))) ->
        final (g N) ->
        (forall n, (N <= n)%nat -> g n = g N) ->
                impl_linked (fun n => (fst (g n), false)).
Proof.
        intros H0 Hs HN Hend.
        assert (Hh0 : fst (g 0%nat) = s0) by (rewrite H0; reflexivity).
        assert (Hst : steps (fun n => fst (g n))).
        { intros i. cbv beta. destruct (proj2 (Hs i)) as [E | [(H1 & Hr & _) | (Hp & _)]].
          - left. rewrite E. reflexivity.
          - right. left. split; assumption.
          - right. right. exact Hp. }
        assert (Hhe : forall n, (N <= n)%nat -> fst (g n) = fst (g N))
                by (intros n Hn; rewrite (Hend n Hn); reflexivity).
        split; [| split; [| split]].
        - (* tl_log *)
          apply exec_reset_nores. apply (exec_ok _ _ _ N); cbv beta.
          + rewrite Hh0. exact s0_init.
          + rewrite Hh0. closed_eq.
          + rewrite Hh0. closed_eq.
          + split; [| unfold Lift1; cbv beta; rewrite Hh0; exact s0_data].
            split; [| unfold Lift1; cbv beta; rewrite Hh0; exact s0_setup].
            split; [| unfold Lift1; cbv beta; rewrite Hh0; exact s0_append].
            split; [| unfold Lift1; cbv beta; rewrite Hh0; exact s0_read].
            split; [| unfold Lift1; cbv beta; rewrite Hh0; exact s0_trunc].
            split; [| unfold Lift1; cbv beta; rewrite Hh0; exact s0_flush].
            split; [| unfold Lift1; cbv beta; rewrite Hh0; exact s0_stat].
            exact I.
          + vm_compute. reflexivity.
          + exact Hst.
          + exact Hhe.
          + exact (proj1 HN).
        - (* the file *)
          exact (file_ok g N H0 Hs HN Hend).
        - (* the libc *)
          apply exec_reset_nores. exact (libc_ok _ N Hst Hhe (proj1 HN)).
        - (* main *)
          apply exec_reset_nores. apply (exec_ok _ _ _ N); cbv beta.
          + rewrite Hh0. exact s0_init.
          + rewrite Hh0. closed_eq.
          + rewrite Hh0. closed_eq.
          + split; [exact I | unfold Lift1; cbv beta; rewrite Hh0; exact s0_main].
          + vm_compute. reflexivity.
          + exact Hst.
          + exact Hhe.
          + exact (proj1 HN).
Qed.

(* ========================================================================== *)
(* thm_2_def non trivial                                                      *)
(* ========================================================================== *)

Lemma nt_impl :
        exists beh, impl_linked beh.
Proof.
        destruct nt_run as (g & H0 & Hs & N & HN & Hend).
        exists (fun n => (fst (g n), false)). exact (linked_of g N H0 Hs HN Hend).
Qed.

(* A behaviour with the PC at 0: `exec` at main does not hold. *)
Lemma reset_pc0 (e : env) src :
        e "main"%string = 0x10000 ->
        ~ exec_reset (exec conf_default e (Some "main"%string) (Some (conf_stack_addr + conf_stack_size)) src)
                (fun _ => (ret_to 0 s0, false)).
Proof.
        intros He (_ & (beh & Hf & Hi) & _).
        destruct Hf as (_ & Hpc & _).
        change (_pc_addr (beh 0%nat) = e "main"%string) in Hpc.
        rewrite (Hi 0%nat ltac:(intros j Hj; reflexivity)), He in Hpc. cbn [fst] in Hpc.
        rewrite (reg_pc 0 _ (ret_to_pc 0 s0) ltac:(lia)) in Hpc. discriminate Hpc.
Qed.

Lemma nt_impl_not :
        exists beh, ~ impl_linked beh.
Proof.
        exists (fun _ => (ret_to 0 s0, false)). intros (Hx & _).
        exact (reset_pc0 e_static tl_log_impl_s eq_refl Hx).
Qed.

Lemma nt_spec_not :
        exists beh, ~ spec_linked beh.
Proof.
        exists (fun _ => (ret_to 0 s0, false)). intros (_ & _ & Hx).
        exact (reset_pc0 e_linked main_s eq_refl Hx).
Qed.
