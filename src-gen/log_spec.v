(* SPDX-License-Identifier: NoAssertionLicense *)
(* GENERATED_BY_AI: CLAUDE_FABLE_5_2 OR OPUS_5_5 *)

(* The spec along a run, given the contracts of the six procedures. *)

Require Import Stdlib.Bool.Bool.
Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Strings.String.
Require Import Stdlib.Arith.Wf_nat.

Require Import turtle.tla.TLA.
Require Import turtle.gen.a_proof.
Require Import turtle.gen.b_proof.
Require Import turtle.gen.c_proof.
Require Import turtle.compat.sail.riscv.prelude_all.
Require Import turtle.compat.sail.riscv.lib.unsafe.extern.prelude_all.
Require Import turtle.compat.sail.riscv.lib.conf.preserve_conf.
Require Import turtle.gen.f_proof.
Require Import turtle.gen.j_proof.
Require Import turtle.gen.k_proof.
Require Import turtle.demo.log.exec_reset.
Require Import turtle.demo.log.conf_default.
Require Import turtle.demo.log.tl_log_impl.
Require Import turtle.demo.log.tl_log_spec.
Require Import turtle.demo.log.thm_def.
Require Import turtle.demo.log.gen.log_mem.
Require Import turtle.demo.log.gen.log_if.
Require Import turtle.demo.log.gen.log_base.
Require Import turtle.demo.log.gen.log_file.
Require turtle.demo.log.tl_file_spec.

Module T := rv64d_types.
Module L := turtle.demo.log.tl_log_spec_tla.
Module FT := turtle.demo.log.tl_file_spec_tla.
Module FG := turtle.demo.log.tl_file_spec.

#[local] Open Scope Z_scope.

(* ========================================================================== *)
(* Addresses                                                                  *)
(* ========================================================================== *)

Definition sz (x : op) : Z :=
        match x with
                | Osetup  => 220
                | Oappend => 260
                | Oread   => 96
                | Otrunc  => 56
                | Oflush  => 232
                | Ostat   => 84
                end.

Lemma sizes :
        _section_size (tl_log_setup_sec e_static) = 220
        /\ _section_size (tl_log_append_sec e_static) = 260
        /\ _section_size (tl_log_read_sec e_static) = 96
        /\ _section_size (tl_log_truncate_prefix_sec e_static) = 56
        /\ _section_size (tl_log_flush_sec e_static) = 232
        /\ _section_size (tl_log_stat_sec e_static) = 84.
Proof.
        vm_compute. repeat split.
Qed.

Lemma sec_size x :
        _section_size (sec_of x) = sz x.
Proof.
        destruct sizes as (S1 & S2 & S3 & S4 & S5 & S6).
        destruct x; assumption.
Qed.

Definition in_log (a : Z) : Prop :=
        (0x11000 <= a < 0x110dc) \/ (0x11400 <= a < 0x11504) \/ (0x11800 <= a < 0x11860)
        \/ (0x11c00 <= a < 0x11c38) \/ (0x12000 <= a < 0x120e8) \/ (0x12400 <= a < 0x12454)
        \/ a = 0x14000 \/ a = 0x14100 \/ a = 0x14200 \/ a = 0x14300.

Definition is_lab (a : Z) : Prop :=
        a = 0x11000 \/ a = 0x11400 \/ a = 0x11800 \/ a = 0x11c00 \/ a = 0x12000 \/ a = 0x12400.

Lemma log_sec_iff a :
        addr_in_log_sec e_static a = true <-> in_log a.
Proof.
        destruct sizes as (S1 & S2 & S3 & S4 & S5 & S6).
        unfold addr_in_log_sec, addr_in_sec.
        rewrite S1, S2, S3, S4, S5, S6.
        change (e_static "tl_log_setup"%string) with 0x11000.
        change (e_static "tl_log_append"%string) with 0x11400.
        change (e_static "tl_log_read"%string) with 0x11800.
        change (e_static "tl_log_truncate_prefix"%string) with 0x11c00.
        change (e_static "tl_log_flush"%string) with 0x12000.
        change (e_static "tl_log_stat"%string) with 0x12400.
        change (e_static "tl_file_setup"%string) with 0x14000.
        change (e_static "tl_file_pread"%string) with 0x14100.
        change (e_static "tl_file_pwrite"%string) with 0x14200.
        change (e_static "tl_file_fdatasync"%string) with 0x14300.
        rewrite !orb_true_iff, !andb_true_iff, !Z.leb_le, !Z.ltb_lt, !Z.eqb_eq.
        unfold in_log. split; intros H; lia.
Qed.

Lemma log_sec_false a :
        addr_in_log_sec e_static a = false <-> ~ in_log a.
Proof.
        rewrite <- log_sec_iff. rewrite <- not_true_iff_false. tauto.
Qed.

Lemma at_label_iff s :
        at_label e_static s = true <-> is_lab (_pc_addr s).
Proof.
        unfold at_label.
        change (e_static "tl_log_setup"%string) with 0x11000.
        change (e_static "tl_log_append"%string) with 0x11400.
        change (e_static "tl_log_read"%string) with 0x11800.
        change (e_static "tl_log_truncate_prefix"%string) with 0x11c00.
        change (e_static "tl_log_flush"%string) with 0x12000.
        change (e_static "tl_log_stat"%string) with 0x12400.
        rewrite !orb_true_iff, !Z.eqb_eq. unfold is_lab. tauto.
Qed.

Lemma pc_internal_iff s :
        pc_internal e_static s = true <-> in_log (_pc_addr s) /\ ~ is_lab (_pc_addr s).
Proof.
        unfold pc_internal. rewrite andb_true_iff, negb_true_iff, log_sec_iff.
        rewrite <- not_true_iff_false, at_label_iff. tauto.
Qed.

Lemma pc_internal_false s :
        pc_internal e_static s = false <-> ~ (in_log (_pc_addr s) /\ ~ is_lab (_pc_addr s)).
Proof.
        rewrite <- pc_internal_iff. rewrite <- not_true_iff_false. tauto.
Qed.

Lemma lab_log y :
        in_log (op_addr y).
Proof.
        unfold in_log. destruct y; cbn; lia.
Qed.

Lemma lab_is y :
        is_lab (op_addr y).
Proof.
        unfold is_lab. destruct y; cbn; lia.
Qed.

Lemma is_lab_op a :
        is_lab a -> exists y, a = op_addr y.
Proof.
        intros [E | [E | [E | [E | [E | E]]]]];
                [exists Osetup | exists Oappend | exists Oread | exists Otrunc | exists Oflush | exists Ostat];
                exact E.
Qed.

Lemma sec_log x a :
        op_addr x <= a < op_addr x + sz x -> in_log a.
Proof.
        unfold in_log. destruct x; cbn; lia.
Qed.

Lemma sec_nolab x a :
        op_addr x < a < op_addr x + sz x -> ~ is_lab a.
Proof.
        unfold is_lab. destruct x; cbn; lia.
Qed.

Lemma sec_lab x y :
        op_addr x <= op_addr y < op_addr x + sz x -> y = x.
Proof.
        destruct x, y; cbn; intros H; first [reflexivity | lia].
Qed.

Lemma addr_inj x y :
        op_addr x = op_addr y -> x = y.
Proof.
        destruct x, y; cbn; intros H; first [reflexivity | lia].
Qed.

Lemma name_inj x y :
        op_name x = op_name y -> x = y.
Proof.
        destruct x, y; cbn; intros H; first [reflexivity | discriminate H].
Qed.

Lemma sz_ge x :
        4 < sz x.
Proof.
        destruct x; cbn; lia.
Qed.

Lemma addr_range x :
        0 <= op_addr x /\ op_addr x + sz x < 2 ^ 64.
Proof.
        destruct x; cbn; lia.
Qed.

Lemma in_sec_iff x s :
        in_sec x s <-> op_addr x <= _pc_addr s < op_addr x + sz x.
Proof.
        unfold in_sec. rewrite sec_size. tauto.
Qed.

Lemma op_at_addr s x :
        _pc_addr s = op_addr x -> op_at s = Some x.
Proof.
        intros H. unfold op_at. cbv zeta. rewrite H. destruct x; reflexivity.
Qed.

Lemma op_at_some s x :
        op_at s = Some x -> _pc_addr s = op_addr x.
Proof.
        unfold op_at. cbv zeta.
        destruct (Z.eqb_spec (_pc_addr s) 0x11000) as [E | _];
                [intros H; injection H as <-; exact E |].
        destruct (Z.eqb_spec (_pc_addr s) 0x11400) as [E | _];
                [intros H; injection H as <-; exact E |].
        destruct (Z.eqb_spec (_pc_addr s) 0x11800) as [E | _];
                [intros H; injection H as <-; exact E |].
        destruct (Z.eqb_spec (_pc_addr s) 0x11c00) as [E | _];
                [intros H; injection H as <-; exact E |].
        destruct (Z.eqb_spec (_pc_addr s) 0x12000) as [E | _];
                [intros H; injection H as <-; exact E |].
        destruct (Z.eqb_spec (_pc_addr s) 0x12400) as [E | _];
                [intros H; injection H as <-; exact E |].
        intros H. discriminate H.
Qed.

Lemma op_at_none s :
        ~ is_lab (_pc_addr s) -> op_at s = None.
Proof.
        intros Hn. destruct (op_at s) as [y |] eqn:E; [| reflexivity].
        exfalso. apply Hn. rewrite (op_at_some s y E). exact (lab_is y).
Qed.

Lemma op_at_none_lab s :
        op_at s = None -> ~ is_lab (_pc_addr s).
Proof.
        intros H Hl. destruct (is_lab_op _ Hl) as (y & E).
        rewrite (op_at_addr s y E) in H. discriminate H.
Qed.

Definition is_flab (a : Z) : Prop :=
        a = 0x14000 \/ a = 0x14100 \/ a = 0x14200 \/ a = 0x14300.

Lemma fop_at_some s y :
        fop_at s = Some y -> is_flab (_pc_addr s).
Proof.
        unfold fop_at, is_flab. cbv zeta.
        destruct (Z.eqb_spec (_pc_addr s) 0x14000) as [E | _]; [intros _; lia |].
        destruct (Z.eqb_spec (_pc_addr s) 0x14100) as [E | _]; [intros _; lia |].
        destruct (Z.eqb_spec (_pc_addr s) 0x14200) as [E | _]; [intros _; lia |].
        destruct (Z.eqb_spec (_pc_addr s) 0x14300) as [E | _]; [intros _; lia |].
        intros H. discriminate H.
Qed.

Lemma fop_at_none s :
        ~ is_flab (_pc_addr s) -> fop_at s = None.
Proof.
        intros Hn. destruct (fop_at s) as [y |] eqn:E; [| reflexivity].
        exfalso. exact (Hn (fop_at_some s y E)).
Qed.

Lemma flab_log a :
        is_flab a -> in_log a /\ ~ is_lab a.
Proof.
        unfold is_flab, in_log, is_lab. lia.
Qed.

Lemma sec_fop x s :
        in_sec x s -> fop_at s = None.
Proof.
        rewrite in_sec_iff. intros H. apply fop_at_none. unfold is_flab. destruct x; cbn in H; lia.
Qed.

Lemma out_fop s :
        addr_in_log_sec e_static (_pc_addr s) = false -> fop_at s = None.
Proof.
        rewrite log_sec_false. intros H. apply fop_at_none. intros Hf. exact (H (proj1 (flab_log _ Hf))).
Qed.

Lemma out_lab s :
        addr_in_log_sec e_static (_pc_addr s) = false -> ~ is_lab (_pc_addr s).
Proof.
        rewrite log_sec_false. intros H Hl. destruct (is_lab_op _ Hl) as (y & E).
        apply H. rewrite E. exact (lab_log y).
Qed.

Lemma start_out s :
        start s -> addr_in_log_sec e_static (_pc_addr s) = false.
Proof.
        intros (Hpc & _). rewrite log_sec_false, Hpc. unfold in_log. lia.
Qed.

(* ========================================================================== *)
(* States                                                                     *)
(* ========================================================================== *)

Lemma pc_regs a b :
        st_regs a = st_regs b -> _pc_addr a = _pc_addr b.
Proof.
        intros H. unfold _pc_addr, st_regs_read, _regs_read. rewrite H. reflexivity.
Qed.

Lemma pc_tick s s' :
        exec_eval_step_2 s s' -> _pc_addr s' = _pc_addr s.
Proof.
        intros H. destruct (tick_tla s s' H) as (_ & Hr).
        unfold _pc_addr, st_regs_read, _regs_read.
        rewrite (Hr (T.R_bitvector_64 T.PC)); [reflexivity | vm_compute; reflexivity].
Qed.

Lemma zt_mem_eq a b :
        st_mem a = st_mem b -> st_mem (zt a) = st_mem (zt b).
Proof.
        intros H. unfold zt. cbn [st_mem]. rewrite H. reflexivity.
Qed.

Lemma zt_out s a :
        in_tl (definitions.bv_unsigned a) = false -> st_mem (zt s) a = st_mem s a.
Proof.
        intros H. unfold zt. cbn [st_mem]. rewrite H. reflexivity.
Qed.

Lemma cp_z l r :
        r <> T.PC -> _state_regs_to_z (cp l) r = _state_regs_to_z l r.
Proof.
        intros H. unfold _state_regs_to_z, st_regs_read, _regs_read.
        rewrite cp_reg; [reflexivity |]. intros E. injection E as E. exact (H E).
Qed.

Lemma cp_sz l r :
        r <> T.PC -> _state_regs_to_signed_z (cp l) r = _state_regs_to_signed_z l r.
Proof.
        intros H. unfold _state_regs_to_signed_z, st_regs_read, _regs_read.
        rewrite cp_reg; [reflexivity |]. intros E. injection E as E. exact (H E).
Qed.

Lemma cp_lab x l :
        _pc_addr l = op_addr x -> _pc_addr (cp l) = op_addr x + 4.
Proof.
        intros H. rewrite cp_pc; [lia |]. rewrite H. pose proof (addr_range x). pose proof (sz_ge x). lia.
Qed.

Lemma cp_internal x l :
        _pc_addr l = op_addr x -> pc_internal e_static (cp l) = true.
Proof.
        intros H. apply pc_internal_iff. rewrite (cp_lab x l H). pose proof (sz_ge x). split.
        - apply (sec_log x). lia.
        - apply (sec_nolab x). lia.
Qed.

Lemma lab_cp l :
        lab_eq l (cp l).
Proof.
        unfold lab_eq. split; [exact (abi_stepcond_cp l) |].
        split; [exact (abi_stepcond_sym _ _ (abi_stepcond_cp l)) |].
        split; [reflexivity |].
        unfold abi_ra, abi_arg0, abi_arg1, abi_a0, abi_a1, abi_signed_arg2, abi_signed_a2.
        rewrite !cp_z, cp_sz by discriminate. repeat split.
Qed.

Lemma leq_zt l s :
        lab_eq l s -> lab_eq (zt l) (zt s).
Proof.
        intros (H1 & H2 & H3 & H4 & H5 & H6 & H7).
        split; [exact (abi_stepcond_zt _ _ H1) |].
        split; [exact (abi_stepcond_zt _ _ H2) |].
        split; [exact (zt_mem_eq _ _ H3) |].
        split; [exact H4 |]. split; [exact H5 |]. split; [exact H6 | exact H7].
Qed.

Lemma sp_eq a b :
        abi_stepcond a b -> abi_sp a = abi_sp b.
Proof.
        intros ((E & _) & _). unfold abi_sp, _state_regs_to_z. unfold _state_regs_to_bv in E.
        rewrite E. reflexivity.
Qed.

Lemma signed_of_unsigned a b r :
        _state_regs_to_z a r = _state_regs_to_z b r ->
                _state_regs_to_signed_z a r = _state_regs_to_signed_z b r.
Proof.
        unfold _state_regs_to_z, _state_regs_to_signed_z. intros E.
        apply definitions.bv_eq in E. rewrite E. reflexivity.
Qed.

Lemma mem_bytes_eq a b p n :
        st_mem a = st_mem b -> _mem_bytes a p n = _mem_bytes b p n.
Proof.
        intros H. unfold _mem_bytes. rewrite H. reflexivity.
Qed.

Lemma arg_of_lab x l s :
        lab_eq l s -> arg_of x (zt s) = arg_of x (zt l).
Proof.
        intros (_ & _ & Hm & _ & H0 & H1 & H2).
        destruct x; cbn [arg_of]; try reflexivity.
        - rewrite (mem_bytes_eq (zt s) (zt l) _ _ (zt_mem_eq _ _ Hm)).
          change (abi_arg0 (zt s)) with (abi_arg0 s). change (abi_arg1 (zt s)) with (abi_arg1 s).
          change (abi_arg0 (zt l)) with (abi_arg0 l). change (abi_arg1 (zt l)) with (abi_arg1 l).
          rewrite H0, H1. reflexivity.
        - change (abi_arg1 (zt s)) with (abi_arg1 s). change (abi_arg1 (zt l)) with (abi_arg1 l).
          change (abi_signed_arg2 (zt s)) with (abi_signed_arg2 s).
          change (abi_signed_arg2 (zt l)) with (abi_signed_arg2 l).
          rewrite H1, H2. reflexivity.
        - change (abi_signed_arg0 (zt s)) with (abi_signed_arg0 s).
          change (abi_signed_arg0 (zt l)) with (abi_signed_arg0 l).
          unfold abi_signed_arg0, abi_signed_a0.
          rewrite (signed_of_unsigned s l T.x10 H0). reflexivity.
Qed.

Lemma zr_regs x l s :
        st_regs (zr x l s) = st_regs s.
Proof.
        destruct x; reflexivity.
Qed.

Lemma zr_mem x l s a :
        frame x l s ->
        in_tl (definitions.bv_unsigned a) = false ->
                st_mem (zr x l s) a = st_mem s a.
Proof.
        intros Hf Ha. destruct x; cbn [zr frame] in *;
                first [exact (zt_out s a Ha) | cbn [st_mem]; rewrite (zt_out l a Ha); symmetry; exact (Hf a Ha)].
Qed.

Lemma zr_res x l s :
        abi_signed_res0 (zr x l s) = abi_signed_res0 s.
Proof.
        destruct x; reflexivity.
Qed.

(* ========================================================================== *)
(* The glue, per procedure                                                    *)
(* ========================================================================== *)

Definition lab_at (y : op) (sl : state) : Prop :=
        _pc_addr sl = op_addr y.

Definition int_at (y : op) (sr : L.state) : Prop :=
        L._st_internal sr = Some (op_name y).

Definition pre_of (y : op) (sl : state) : Prop :=
        match y with
                | Osetup  => setup_precond sl
                | Oappend => append_precond sl
                | Oread   => read_precond sl
                | Otrunc  => truncate_prefix_precond sl
                | Oflush  => flush_precond sl
                | Ostat   => stat_precond sl
                end.

Definition sc_of (y : op) (sl sl' : state) (sr' : L.state) : Prop :=
        match y with
                | Osetup  => setup_stepcond sl sl' sr'
                | Oappend => append_stepcond sl sl' sr'
                | Oread   => read_stepcond sl sl' sr'
                | Otrunc  => truncate_prefix_stepcond sl sl' sr'
                | Oflush  => flush_stepcond sl sl' sr'
                | Ostat   => stat_stepcond sl sl' sr'
                end.

Lemma tls_get x sl sr sl' sr' :
        tl_log_stepcond e_static sl sr sl' sr' ->
        (lab_at x sl \/ int_at x sr) ->
        pre_of x sl ->
                sc_of x sl sl' sr'.
Proof.
        intros (H1 & H2 & H3 & H4 & H5 & H6).
        destruct x; [exact H1 | exact H2 | exact H3 | exact H4 | exact H5 | exact H6].
Qed.

Lemma tls_only x sl sr sl' sr' :
        (forall y, lab_at y sl \/ int_at y sr -> y = x) ->
        (pre_of x sl -> sc_of x sl sl' sr') ->
                tl_log_stepcond e_static sl sr sl' sr'.
Proof.
        intros Hy Hx.
        split; [intros Hl Hp; pose proof (Hy Osetup Hl) as E; subst x; exact (Hx Hp) |].
        split; [intros Hl Hp; pose proof (Hy Oappend Hl) as E; subst x; exact (Hx Hp) |].
        split; [intros Hl Hp; pose proof (Hy Oread Hl) as E; subst x; exact (Hx Hp) |].
        split; [intros Hl Hp; pose proof (Hy Otrunc Hl) as E; subst x; exact (Hx Hp) |].
        split; [intros Hl Hp; pose proof (Hy Oflush Hl) as E; subst x; exact (Hx Hp) |].
        intros Hl Hp; pose proof (Hy Ostat Hl) as E; subst x; exact (Hx Hp).
Qed.

Lemma tls_none sl sr sl' sr' :
        (forall y, ~ (lab_at y sl \/ int_at y sr)) ->
                tl_log_stepcond e_static sl sr sl' sr'.
Proof.
        intros Hn.
        split; [intros Hl; destruct (Hn Osetup Hl) |].
        split; [intros Hl; destruct (Hn Oappend Hl) |].
        split; [intros Hl; destruct (Hn Oread Hl) |].
        split; [intros Hl; destruct (Hn Otrunc Hl) |].
        split; [intros Hl; destruct (Hn Oflush Hl) |].
        intros Hl; destruct (Hn Ostat Hl).
Qed.

Lemma fair_some sl sr sl' sr' :
        tl_log_fair e_static sl sr sl' sr' ->
                exists y, lab_at y sl \/ int_at y sr.
Proof.
        intros [(Hl & _) | [(Hl & _) | [(Hl & _) | [(Hl & _) | [(Hl & _) | (Hl & _)]]]]];
                [exists Osetup | exists Oappend | exists Oread | exists Otrunc | exists Oflush | exists Ostat];
                exact Hl.
Qed.

Lemma fair_get x sl sr sl' sr' :
        tl_log_fair e_static sl sr sl' sr' ->
        (forall y, lab_at y sl \/ int_at y sr -> y = x) ->
                pre_of x sl.
Proof.
        intros [(Hl & Hp & _) | [(Hl & Hp & _) | [(Hl & Hp & _) | [(Hl & Hp & _) | [(Hl & Hp & _) | (Hl & Hp & _)]]]]] Hy.
        - pose proof (Hy Osetup Hl) as E. subst x. exact Hp.
        - pose proof (Hy Oappend Hl) as E. subst x. exact Hp.
        - pose proof (Hy Oread Hl) as E. subst x. exact Hp.
        - pose proof (Hy Otrunc Hl) as E. subst x. exact Hp.
        - pose proof (Hy Oflush Hl) as E. subst x. exact Hp.
        - pose proof (Hy Ostat Hl) as E. subst x. exact Hp.
Qed.

Lemma fair_intro x sl sr sl' sr' :
        (lab_at x sl \/ int_at x sr) ->
        pre_of x sl ->
        sc_of x sl sl' sr' ->
                tl_log_fair e_static sl sr sl' sr'.
Proof.
        intros Hl Hp Hs. destruct x;
                [left | right; left | right; right; left | right; right; right; left
                | right; right; right; right; left | right; right; right; right; right];
                exact (conj Hl (conj Hp Hs)).
Qed.

Lemma labels_ok sl sr :
        (forall y, lab_at y sl <-> L._st_op sr = Some (op_name y)) ->
                tl_log_labels_eq e_static sl sr.
Proof.
        intros H. split; [exact (H Osetup) |]. split; [exact (H Oappend) |].
        split; [exact (H Oread) |]. split; [exact (H Otrunc) |].
        split; [exact (H Oflush) | exact (H Ostat)].
Qed.

Lemma args_ok sl sr :
        (forall y, lab_at y sl -> L.st_arg sr = arg_of y sl) ->
                tl_log_args_eq e_static sl sr.
Proof.
        intros H.
        split; [intros Hl _; exact (H Osetup Hl) |].
        split; [intros Hl _; exact (H Oappend Hl) |].
        split; [intros Hl _; exact (H Oread Hl) |].
        split; [intros Hl _; exact (H Otrunc Hl) |].
        split; [intros Hl _; exact (H Oflush Hl) |].
        intros Hl _; exact (H Ostat Hl).
Qed.

Lemma pre_tr y l a b :
        lab_eq l a ->
        lab_eq l b ->
        pre_of y a ->
                pre_of y b.
Proof.
        intros (Ha1 & Ha2 & _ & _ & Ha0 & Ha1' & _) (Hb1 & Hb2 & _ & _ & Hb0 & Hb1' & _).
        assert (E1 : abi_sp b = abi_sp a).
        { rewrite <- (sp_eq _ _ Hb1), <- (sp_eq _ _ Ha1). reflexivity. }
        assert (E2 : abi_arg0 b = abi_arg0 a) by congruence.
        assert (E3 : abi_arg1 b = abi_arg1 a) by congruence.
        destruct y; cbn [pre_of];
                unfold setup_precond, append_precond, read_precond, truncate_prefix_precond,
                        flush_precond, stat_precond, abi_precond;
                rewrite E1; try rewrite E2; try rewrite E3; tauto.
Qed.

Lemma stepcond_tr a b s' :
        abi_stepcond b a ->
        st_mem b = st_mem a ->
        abi_ra b = abi_ra a ->
        stepcond a s' ->
                stepcond b s'.
Proof.
        intros Hba Hm Hr (H1 & H2 & H3).
        split; [exact (abi_stepcond_trans _ _ _ Hba H1) |].
        split; [unfold abi_opt_stepcond_preserve_mem in *; rewrite Hm; exact H2 |].
        unfold abi_opt_stepcond_return in *. rewrite Hr. exact H3.
Qed.

Lemma sc_tr y l a b s' r :
        lab_eq l a ->
        lab_eq l b ->
        sc_of y a s' r ->
                sc_of y b s' r.
Proof.
        intros (Ha1 & Ha2 & Ham & Har & Ha0 & Ha1' & _) (Hb1 & Hb2 & Hbm & Hbr & Hb0 & Hb1' & _).
        assert (Hba : abi_stepcond b a) by exact (abi_stepcond_trans _ _ _ Hb2 Ha1).
        assert (Em : st_mem b = st_mem a) by congruence.
        assert (Er : abi_ra b = abi_ra a) by congruence.
        assert (E0 : abi_arg0 b = abi_arg0 a) by congruence.
        assert (E1 : abi_arg1 b = abi_arg1 a) by congruence.
        destruct y; cbn [sc_of].
        - intros (Hs & Hq). exact (conj (stepcond_tr _ _ _ Hba Em Er Hs) Hq).
        - intros (Hs & Hq). exact (conj (stepcond_tr _ _ _ Hba Em Er Hs) Hq).
        - unfold read_stepcond, read_ret_eq. rewrite E0, E1.
          intros (H1 & H2 & H3 & H4).
          split; [exact (abi_stepcond_trans _ _ _ Hba H1) |].
          split; [intros z Hz; rewrite Em; exact (H2 z Hz) |].
          split; [unfold abi_opt_stepcond_return in *; rewrite Er; exact H3 | exact H4].
        - intros (Hs & Hq). exact (conj (stepcond_tr _ _ _ Hba Em Er Hs) Hq).
        - intros (Hs & Hq). exact (conj (stepcond_tr _ _ _ Hba Em Er Hs) Hq).
        - unfold stat_stepcond, stat_ret_eq. rewrite E0.
          intros (H1 & H2 & H3 & H4).
          split; [exact (abi_stepcond_trans _ _ _ Hba H1) |].
          split; [intros z Hz; rewrite Em; exact (H2 z Hz) |].
          split; [unfold abi_opt_stepcond_return in *; rewrite Er; exact H3 | exact H4].
Qed.

(* A step inside a call, between states like the label. *)
Lemma sci l a b :
        lab_eq (zt l) a ->
        lab_eq (zt l) b ->
        _pc_addr b <> abi_ra l ->
                stepcond_internal a b.
Proof.
        intros (Ha1 & Ha2 & Ham & Har & Ha0 & Ha1' & _) (Hb1 & Hb2 & Hbm & Hbr & Hb0 & Hb1' & _) Hne.
        split; [exact (abi_stepcond_trans _ _ _ Ha2 Hb1) |].
        split; [unfold abi_opt_stepcond_preserve_mem; congruence |].
        split; [congruence |]. split; [congruence |]. split; [congruence |].
        unfold abi_opt_stepcond_return. rewrite Har. exact Hne.
Qed.

(* ========================================================================== *)
(* The states of the spec                                                     *)
(* ========================================================================== *)

(* At the label, on entry. *)
Definition ent (x : op) (l : state) (sg : L.state) : L.state :=
        L.Build_state false (Some (op_name x)) None
                (L.st_setup sg) (L.st_log sg) (L.st_truncate_offset sg)
                (L.st_dur_lo sg) (L.st_dur_hi sg) (arg_of x (zt l)) (L.st_res sg).

(* At the label, after a tick. *)
Definition tck (x : op) (sg : L.state) : L.state :=
        L.Build_state false (Some (op_name x)) (Some (op_name x))
                (L.st_setup sg) (L.st_log sg) (L.st_truncate_offset sg)
                (L.st_dur_lo sg) (L.st_dur_hi sg) (L.st_arg sg) (L.st_res sg).

(* Outside a call. *)
Definition out (sg : L.state) : L.state :=
        L.Build_state false None None
                (L.st_setup sg) (L.st_log sg) (L.st_truncate_offset sg)
                (L.st_dur_lo sg) (L.st_dur_hi sg) (L.st_arg sg) (L.st_res sg).

Definition sg_init : L.state :=
        L.Build_state false None None None nil 0 0 0 L.arg_setup (L.res_setup 0).

(* After a reset, with the marks of the recovered file. *)
Definition rst (sg : L.state) (fl : FT.log) : L.state :=
        if (Z.eqb (rec_lo fl) (L.st_dur_lo sg) && Z.eqb (rec_hi fl) (L.st_dur_hi sg))%bool
        then L.Build_state true None None None
                (skipn (Z.to_nat (L.log_nxt sg - L.st_dur_hi sg)) (L.st_log sg))
                (L.st_dur_lo sg) (L.st_dur_lo sg) (L.st_dur_hi sg) (L.st_arg sg) (L.st_res sg)
        else L.Build_state true None None None
                (L.st_log sg) (L.st_truncate_offset sg)
                (L.st_truncate_offset sg) (L.log_nxt sg) (L.st_arg sg) (L.st_res sg).

Lemma rst_fields sg fl :
        L._st_reset (rst sg fl) = true
        /\ L._st_op (rst sg fl) = None
        /\ L._st_internal (rst sg fl) = None
        /\ L.st_setup (rst sg fl) = None.
Proof.
        unfold rst. destruct ((rec_lo fl =? L.st_dur_lo sg) && (rec_hi fl =? L.st_dur_hi sg))%bool;
                repeat split.
Qed.

Lemma G_mono s fs fl sg sg' :
        L.st_setup sg' = L.st_setup sg ->
        L.st_log sg' = L.st_log sg ->
        L.st_truncate_offset sg' = L.st_truncate_offset sg ->
        L.st_dur_lo sg' = L.st_dur_lo sg ->
        L.st_dur_hi sg' = L.st_dur_hi sg ->
        G s fs fl sg ->
                G s fs fl sg'.
Proof.
        intros E1 E2 E3 E4 E5 (Hb & HG). split.
        - unfold sbnd, L.log_nxt in *. rewrite E2, E3, E4, E5. exact Hb.
        - rewrite E1. revert HG. destruct (L.st_setup sg) as [[|] |] eqn:Es; intros HG.
          + unfold fring, lbyte, L.log_nxt in *. rewrite E2, E3, E4, E5. exact HG.
          + destruct HG as (W & Hr). split; [exact W |].
            intros l' Hl'. destruct (Hr l' Hl') as (lo & hi & Hm & Hf & Hx).
            exists lo, hi. split; [exact Hm |].
            split; [unfold fring, lbyte, L.log_nxt in *; rewrite E2; exact Hf |].
            unfold L.log_nxt in *. rewrite E1, E2, E3, E4, E5, ?Es.
            destruct Hx as [Hx | (_ & Hx)]; [left; exact Hx | right; split; [left; reflexivity | exact Hx]].
          + unfold fring, lbyte, L.log_nxt in *. rewrite E2, E3, E4, E5. exact HG.
Qed.

Lemma rec_tck x fl sg :
        L._st_internal sg = None ->
        rec_ok fl sg ->
                rec_ok fl (tck x sg).
Proof.
        intros Hn H.
        assert (Hx : L.st_setup sg = Some false \/ L._st_internal sg <> Some (op_name Oflush) \/ x = Oflush)
                by (right; left; rewrite Hn; discriminate).
        exact (rec_hid_if x fl sg Hx H).
Qed.

Lemma start_G0 s :
        start s ->
                w s 0 = 0
                /\ mb (st_mem s) (TL + 5) = 0
                /\ mb (st_mem s) (TL + 6) = 0
                /\ mb (st_mem s) (TL + 7) = 0.
Proof.
        intros (_ & Hz). unfold w, mw. rewrite !Hz by reflexivity. repeat split.
Qed.

Lemma fbyte_nil o :
        fbyte nil o = 0.
Proof.
        reflexivity.
Qed.

Lemma G_init s :
        start s -> G s None nil sg_init.
Proof.
        intros Hs. destruct (start_G0 s Hs) as (W0 & W5 & W6 & W7).
        unfold G. cbv beta iota. split; [unfold sbnd, L.log_nxt, RING; cbn; lia |].
        split; [exact W0 |]. split; [exact W5 |]. split; [exact W6 |]. split; [exact W7 |].
        split; [reflexivity |].
        split; [intros le Hin; destruct Hin |].
        split.
        - unfold fmarks, fword. cbv zeta. rewrite !fbyte_nil. split; [left; reflexivity |].
          split; [reflexivity |]. split; [intros i _; split; [reflexivity | rewrite fbyte_nil; lia] |].
          split; reflexivity.
        - split; [intros o Ho; cbn in Ho; lia |]. split; reflexivity.
Qed.

Lemma G_reset1 s fl' sg sg' :
        start s ->
        all_clean fl' ->
        fmarks fl' (L.st_dur_lo sg) (L.st_dur_hi sg) ->
        fring fl' sg (L.st_dur_lo sg) (L.st_dur_hi sg) ->
        sbnd sg ->
        L.st_setup sg' = None ->
        L.st_log sg' = skipn (Z.to_nat (L.log_nxt sg - L.st_dur_hi sg)) (L.st_log sg) ->
        L.st_truncate_offset sg' = L.st_dur_lo sg ->
        L.st_dur_lo sg' = L.st_dur_lo sg ->
        L.st_dur_hi sg' = L.st_dur_hi sg ->
                G s None fl' sg'.
Proof.
        intros Hs Hc Hm Hf Hb E1 E2 E3 E4 E5.
        destruct Hb as (B1 & B2 & B3 & B4 & B5 & B6).
        assert (En : L.log_nxt sg' = L.st_dur_hi sg) by (apply (nxt_skip sg sg'); [lia | exact E2]).
        destruct (start_G0 s Hs) as (W0 & W5 & W6 & W7).
        unfold G. rewrite E1. cbv beta iota. split.
        - unfold sbnd. rewrite En, E3, E4, E5. lia.
        - rewrite E3, E4, E5, En.
          split; [exact W0 |]. split; [exact W5 |]. split; [exact W6 |]. split; [exact W7 |].
          split; [reflexivity |]. split; [exact Hc |]. split; [exact Hm |].
          split; [| split; reflexivity].
          intros o Ho. rewrite (lbyte_skip sg sg' (L.st_dur_hi sg) o); [exact (Hf o Ho) | lia | exact E2 | lia].
Qed.

Lemma G_reset2 s fl' sg sg' :
        start s ->
        all_clean fl' ->
        fmarks fl' (L.st_truncate_offset sg) (L.log_nxt sg) ->
        fring fl' sg (L.st_truncate_offset sg) (L.log_nxt sg) ->
        sbnd sg ->
        L.st_setup sg' = None ->
        L.st_log sg' = L.st_log sg ->
        L.st_truncate_offset sg' = L.st_truncate_offset sg ->
        L.st_dur_lo sg' = L.st_truncate_offset sg ->
        L.st_dur_hi sg' = L.log_nxt sg ->
                G s None fl' sg'.
Proof.
        intros Hs Hc Hm Hf Hb E1 E2 E3 E4 E5.
        destruct Hb as (B1 & B2 & B3 & B4 & B5 & B6).
        assert (En : L.log_nxt sg' = L.log_nxt sg) by (unfold L.log_nxt; rewrite E2; reflexivity).
        destruct (start_G0 s Hs) as (W0 & W5 & W6 & W7).
        unfold G. rewrite E1. cbv beta iota. split.
        - unfold sbnd. rewrite En, E3, E4, E5. lia.
        - rewrite E3, E4, E5, En.
          split; [exact W0 |]. split; [exact W5 |]. split; [exact W6 |]. split; [exact W7 |].
          split; [reflexivity |]. split; [exact Hc |]. split; [exact Hm |].
          split; [| split; reflexivity].
          intros o Ho. unfold lbyte. rewrite En, E2. exact (Hf o Ho).
Qed.

Lemma rst_ok s fl fl' sg :
        start s ->
        FT.fs_op_reset fl fl' ->
        rec_ok fl sg ->
        sbnd sg ->
                G s None fl' (rst sg fl')
                /\ L.log_op_reset sg (rst sg fl').
Proof.
        intros Hs Hr Hok Hb.
        pose proof (reset_all_clean _ _ Hr) as Hc.
        destruct (Hok fl' Hr) as (lo & hi & Hm & Hf & Hx).
        assert (Elo : rec_lo fl' = lo) by (destruct Hm as (_ & _ & _ & E & _); exact E).
        assert (Ehi : rec_hi fl' = hi) by (destruct Hm as (_ & _ & _ & _ & E); exact E).
        unfold rst. rewrite Elo, Ehi. clear Elo Ehi.
        destruct ((lo =? L.st_dur_lo sg) && (hi =? L.st_dur_hi sg))%bool eqn:E.
        - apply andb_true_iff in E. destruct E as (E1 & E2).
          apply Z.eqb_eq in E1. apply Z.eqb_eq in E2. subst lo hi. split.
          + apply (G_reset1 s fl' sg); try assumption; reflexivity.
          + left. repeat split.
        - destruct Hx as [(H1 & H2) | (Hcond & H1 & H2)].
          + exfalso. rewrite H1, H2, !Z.eqb_refl in E. discriminate E.
          + subst lo hi. split.
            * apply (G_reset2 s fl' sg); try assumption; reflexivity.
            * right. split; [exact Hcond | repeat split].
Qed.

(* ========================================================================== *)
(* Steps of the spec                                                          *)
(* ========================================================================== *)

Definition bh2 {A : Type} (a b : A) : behavior A :=
        fun n => match n with O => a | S _ => b end.

Lemma names_in x o :
        o = Some (op_name x) ->
                o = Some "tl_log_setup"%string \/ o = Some "tl_log_append"%string
                \/ o = Some "tl_log_read"%string \/ o = Some "tl_log_truncate_prefix"%string
                \/ o = Some "tl_log_flush"%string \/ o = Some "tl_log_stat"%string.
Proof.
        intros ->. destruct x;
                [left | right; left | right; right; left | right; right; right; left
                | right; right; right; right; left | right; right; right; right; right];
                reflexivity.
Qed.

Lemma ext_next a b :
        L._st_op a = None ->
        L._st_internal a = None ->
        L._st_reset b = false ->
        L._st_internal b = None ->
        L.st_setup b = L.st_setup a ->
        L.st_log b = L.st_log a ->
        L.st_truncate_offset b = L.st_truncate_offset a ->
        L.st_dur_lo b = L.st_dur_lo a ->
        L.st_dur_hi b = L.st_dur_hi a ->
                L.next (bh2 a b).
Proof.
        intros H1 H2 H3 H4 H5 H6 H7 H8 H9. left.
        unfold L.next_extrn, Lift2. cbn [bh2].
        split; [rewrite H1, H2; intros [E | [E | [E | [E | [E | [E | E]]]]]];
                [discriminate E .. | exact (E eq_refl)] |].
        repeat split; assumption.
Qed.

Lemma in_next x sg0 a b :
        L._st_op sg0 = Some (op_name x) ->
        L._st_internal sg0 = None ->
        (a = sg0 \/ a = tck x sg0 \/ a = hid x sg0) ->
        (b = tck x sg0 \/ b = hid x sg0) ->
                L.next (bh2 a b).
Proof.
        intros Hop Hin Ha Hb. right. right. left.
        unfold L.next_internal, Lift2. cbn [bh2].
        split.
        - destruct Ha as [-> | [-> | ->]].
          + pose proof (names_in x _ Hop). tauto.
          + right; right; right; right; right; right. cbn. discriminate.
          + right; right; right; right; right; right. cbn. discriminate.
        - destruct Hb as [-> | ->]; destruct Ha as [-> | [-> | ->]];
                (split; [reflexivity |]);
                (split; [rewrite ?Hin; first [exact (eq_sym Hop) | reflexivity] |]);
                repeat split.
Qed.

Lemma reset_next a b :
        L._st_reset b = true ->
        L._st_internal b = None ->
        L.st_setup b = None ->
        L.log_op_reset a b ->
                L.next (bh2 a b).
Proof.
        intros H1 H2 H3 H4. right. left. unfold L.next_reset, Lift2. cbn [bh2].
        repeat split; assumption.
Qed.

Lemma ret_next x l sgp s' a :
        (a = ent x l sgp \/ a = tck x (ent x l sgp) \/ a = hid x (ent x l sgp)) ->
        ret_op x (ent x l sgp) (zt l) (zr x l s') (ret_state x (ent x l sgp) l s') ->
                L.next_op (bh2 a (ret_state x (ent x l sgp) l s')).
Proof.
        intros Ha H. destruct x.
        - left. unfold L.next_op_setup, Lift2. cbn [bh2].
          split; [destruct Ha as [-> | [-> | ->]]; [left | left | right]; reflexivity |].
          destruct Ha as [-> | [-> | ->]]; repeat (split; [reflexivity |]); exact H.
        - right; left. unfold L.next_op_append, Lift2. cbn [bh2].
          split; [destruct Ha as [-> | [-> | ->]]; [left | left | right]; reflexivity |].
          destruct Ha as [-> | [-> | ->]]; repeat (split; [reflexivity |]); exact H.
        - right; right; left. unfold L.next_op_read, Lift2. cbn [bh2].
          split; [destruct Ha as [-> | [-> | ->]]; [left | left | right]; reflexivity |].
          destruct Ha as [-> | [-> | ->]]; repeat (split; [reflexivity |]); exact H.
        - right; right; right; left. unfold L.next_op_truncate_prefix, Lift2. cbn [bh2].
          split; [destruct Ha as [-> | [-> | ->]]; [left | left | right]; reflexivity |].
          destruct Ha as [-> | [-> | ->]]; repeat (split; [reflexivity |]); exact H.
        - right; right; right; right; left. unfold L.next_op_flush, Lift2. cbn [bh2].
          unfold ret_op in H. rewrite zr_res in H.
          unfold ret_state, ret_abs in *. cbv beta iota zeta in *.
          revert H. destruct (abi_signed_res0 s' =? 0); intros H;
                (split; [destruct Ha as [-> | [-> | ->]]; [left | left | right]; reflexivity |]);
                destruct Ha as [-> | [-> | ->]]; repeat (split; [reflexivity |]); exact H.
        - right; right; right; right; right. unfold L.next_op_stat, Lift2. cbn [bh2].
          split; [destruct Ha as [-> | [-> | ->]]; [left | left | right]; reflexivity |].
          destruct Ha as [-> | [-> | ->]]; repeat (split; [reflexivity |]); exact H.
Qed.

Lemma next_reads :
        util_reads 2 L.next.
Proof.
        unfold L.next, L.next_op. repeat apply or_reads; apply lift2_reads.
Qed.

Lemma op_reads :
        util_reads 2 L.next_op.
Proof.
        unfold L.next_op. repeat apply or_reads; apply lift2_reads.
Qed.

Lemma reads_bh2 {A : Type} (P : property A) (b : behavior A) k :
        util_reads 2 P ->
        P (bh2 (b k) (b (S k))) ->
                P (util_suffix b k).
Proof.
        intros HP H. apply (HP (bh2 (b k) (b (S k)))); [| exact H].
        intros i Hi. unfold util_suffix. destruct i as [| [| i]]; cbn [bh2].
        - rewrite Nat.add_0_r. reflexivity.
        - rewrite Nat.add_1_r. reflexivity.
        - lia.
Qed.

Lemma op_active b :
        L.next_op b -> L._st_op (b 0%nat) <> None \/ L._st_internal (b 0%nat) <> None.
Proof.
        intros [H | [H | [H | [H | [H | H]]]]]; destruct H as ([E | E] & _);
                [left | right | left | right | left | right | left | right | left | right | left | right];
                rewrite E; discriminate.
Qed.

Lemma wf_gen {St V : Type} (b : behavior St) (P : property St) (v : St -> V) :
        (forall k,
                (forall j, Enabled (NonStutter P v) (util_suffix b (k + j)%nat)) ->
                        exists m, NonStutter P v (util_suffix b (k + m)%nat)) ->
                WeakFairness v P b.
Proof.
        intros H k Hen. destruct (H k) as (m & Hm).
        - intros j. rewrite <- util_suffix_shift. exact (Hen j).
        - exists m. rewrite util_suffix_shift. exact Hm.
Qed.

Lemma wf_intro {St V : Type} (b : behavior St) (A : St -> St -> Prop) (v : St -> V) :
        (forall k,
                (forall j, exists s', A (b (k + j)%nat) s') ->
                        exists m,
                        A (b (k + m)%nat) (b (S (k + m)))
                        /\ v (b (k + m)%nat) <> v (b (S (k + m)))) ->
                (\wf (\lift2 A) \sub v)%tla b.
Proof.
        intros H k Hen.
        destruct (H k) as (m & HA & Hne).
        - intros j. destruct (Hen j) as (beh' & H0 & (HA & _)).
          exists (beh' 1%nat). unfold Lift2 in HA. rewrite H0 in HA.
          unfold util_suffix in HA. rewrite Nat.add_0_r in HA. exact HA.
        - exists m. split.
          + unfold Lift2, util_suffix.
            rewrite Nat.add_0_r, Nat.add_1_r, Nat.add_succ_r. exact HA.
          + unfold Not, Unchanged, Lift2, util_suffix.
            rewrite Nat.add_0_r, Nat.add_1_r, Nat.add_succ_r. exact Hne.
Qed.

(* ========================================================================== *)
(* The model along a run                                                      *)
(* ========================================================================== *)

Inductive phase : Type :=
        | Pout
        | Pin (x : op) (l : state) (sg0 : L.state).

(* The phase, the spec state, the machine state of the spec, the state shown. *)
Record mst : Type := Mst {
        m_ph : phase ;
        m_sg : L.state ;
        m_g : state ;
        m_b : state * bool ;
        }.

(* The step of the glue of the spec. *)
Definition gl (s s' : (state * bool) * L.state) : Prop :=
        (snd (fst s') = true <-> L._st_reset (snd s') = true)
        /\ (L._st_reset (snd s') = false ->
                L._st_internal (snd s') = None ->
                tl_log_stepcond e_static (fst (fst s)) (snd s) (fst (fst s')) (snd s'))
        /\ (L._st_reset (snd s') = false ->
                L._st_internal (snd s') <> None ->
                stepcond_internal (fst (fst s)) (fst (fst s'))).

Definition nx mu (k : nat) (m : mst) : mst :=
        if rb mu (S k) then
                Mst Pout (if rb mu k then m_sg m else rst (m_sg m) (rfl mu (S k)))
                        (zt (rs mu (S k))) (fst (mu (S k)))
        else match m_ph m with
                | Pout =>
                        match op_at (rs mu (S k)) with
                                | Some x =>
                                        Mst (Pin x (rs mu (S k)) (ent x (rs mu (S k)) (m_sg m)))
                                                (ent x (rs mu (S k)) (m_sg m))
                                                (zt (rs mu (S k))) (fst (mu (S k)))
                                | None =>
                                        Mst Pout (out (m_sg m)) (zt (rs mu (S k))) (fst (mu (S k)))
                                end
                | Pin x l sg0 =>
                        if pc_internal e_static (rs mu (S k)) then
                                Mst (Pin x l sg0) (hid x sg0) (zt (cp l)) (cp l, false)
                        else if Z.eqb (_pc_addr (rs mu (S k))) (op_addr x) then
                                Mst (Pin x l sg0) (tck x sg0) (zt (rs mu (S k))) (fst (mu (S k)))
                        else
                                Mst Pout (ret_state x sg0 l (rs mu (S k)))
                                        (zr x l (rs mu (S k))) (fst (mu (S k)))
                end.

Fixpoint mdl mu (n : nat) : mst :=
        match n with
                | O => Mst Pout sg_init (zt (rs mu 0%nat)) (fst (mu 0%nat))
                | S k => nx mu k (mdl mu k)
                end.

Definition dl mu (n : nat) : (state * bool) * L.state :=
        ((m_g (mdl mu n), rb mu n), m_sg (mdl mu n)).

Lemma mdl_S mu k :
        mdl mu (S k) = nx mu k (mdl mu k).
Proof.
        reflexivity.
Qed.

Definition inv_out mu (k : nat) (m : mst) : Prop :=
        addr_in_log_sec e_static (_pc_addr (rs mu k)) = false
        /\ G (rs mu k) (rfs mu k) (rfl mu k) (m_sg m)
        /\ L._st_op (m_sg m) = None
        /\ L._st_internal (m_sg m) = None
        /\ (rb mu k = true -> L.st_setup (m_sg m) = None /\ L._st_reset (m_sg m) = true)
        /\ m_b m = fst (mu k)
        /\ st_regs (m_g m) = st_regs (rs mu k)
        /\ (forall a, in_tl (definitions.bv_unsigned a) = false -> st_mem (m_g m) a = st_mem (rs mu k) a).

Definition inv_in
                mu (HC : forall x, contract x)
                (k : nat) (m : mst) (x : op) (l : state) (sg0 : L.state) : Prop :=
        rb mu k = false
        /\ C x (HC x) l sg0 (rs mu k) (rfs mu k) (rfl mu k)
        /\ _pc_addr l = op_addr x
        /\ E_precond e_static l
        /\ sbnd sg0
        /\ (exists sgp, sg0 = ent x l sgp)
        /\ ((pc_internal e_static (rs mu k) = true
                /\ m_sg m = hid x sg0 /\ m_g m = zt (cp l) /\ m_b m = (cp l, false))
            \/ (_pc_addr (rs mu k) = op_addr x
                /\ (m_sg m = sg0 \/ m_sg m = tck x sg0)
                /\ m_g m = zt (rs mu k) /\ m_b m = fst (mu k))).

Definition inv mu (HC : forall x, contract x) (k : nat) : Prop :=
        match m_ph (mdl mu k) with
                | Pout => inv_out mu k (mdl mu k)
                | Pin x l sg0 => inv_in mu HC k (mdl mu k) x l sg0
                end.

Definition stp mu (k : nat) : Prop :=
        (L.next (bh2 (m_sg (mdl mu k)) (m_sg (mdl mu (S k)))) \/ m_sg (mdl mu k) = m_sg (mdl mu (S k)))
        /\ gl (dl mu k) (dl mu (S k)).

(* ========================================================================== *)
(* Facts of the run                                                           *)
(* ========================================================================== *)

Lemma reset_start mu (Hrun : run mu) k :
        rb mu k = true -> start (rs mu k).
Proof.
        destruct k as [| k]; intros H.
        - destruct (r_init mu Hrun) as (H0 & _). rewrite H0 in H. discriminate H.
        - exact (proj1 (r_reset mu Hrun k H)).
Qed.

(* A reset from a running state resets the file. *)
Lemma reset_file mu (Hrun : run mu) k :
        rb mu (S k) = true ->
        rb mu k = false ->
                rfs mu (S k) = None /\ FT.fs_op_reset (rfl mu k) (rfl mu (S k)).
Proof.
        intros H1 H0. destruct (r_reset mu Hrun k H1) as (_ & [(E & _) | H]).
        - rewrite H0 in E. discriminate E.
        - exact H.
Qed.

Lemma c_log (HC : forall x, contract x) x l sg s fs fl :
        C x (HC x) l sg s fs fl -> addr_in_log_sec e_static (_pc_addr s) = true.
Proof.
        intros H. apply log_sec_iff. destruct (c_in x (HC x) _ _ _ _ _ H) as ([Hs | Hf] & _).
        - apply in_sec_iff in Hs. exact (sec_log x _ Hs).
        - destruct (fop_at s) as [y |] eqn:E; [| exfalso; exact (Hf eq_refl)].
          exact (proj1 (flab_log _ (fop_at_some s y E))).
Qed.

Lemma stay_files mu (HC : forall x, contract x) (Hrun : run mu) k x l sg :
        C x (HC x) l sg (rs mu k) (rfs mu k) (rfl mu k) ->
        rb mu (S k) = false ->
        rs mu (S k) = rs mu k ->
                rfs mu (S k) = rfs mu k /\ rfl mu (S k) = rfl mu k.
Proof.
        intros H Hb Hs. destruct (fop_at (rs mu k)) as [y |] eqn:E.
        - destruct (c_file x (HC x) _ _ _ _ _ y H E) as (Hp & Hra).
          exact (r_stay mu Hrun k y Hb Hs E Hp Hra).
        - exact (r_off mu Hrun k Hb E).
Qed.

Lemma c_next mu (HC : forall x, contract x) (Hrun : run mu) k x l sg :
        C x (HC x) l sg (rs mu k) (rfs mu k) (rfl mu k) ->
        rb mu (S k) = false ->
                (rs mu (S k) = rs mu k /\ rfs mu (S k) = rfs mu k /\ rfl mu (S k) = rfl mu k)
                \/ (rs mu (S k) <> rs mu k
                    /\ STEP (rs mu k) (rfs mu k) (rfl mu k) (rs mu (S k)) (rfs mu (S k)) (rfl mu (S k))
                    /\ (RET x l sg (rs mu k) (rs mu (S k)) (rfs mu (S k)) (rfl mu (S k))
                        \/ (C x (HC x) l sg (rs mu (S k)) (rfs mu (S k)) (rfl mu (S k))
                            /\ ((M x (HC x) l sg (rs mu (S k)) (rfs mu (S k)) (rfl mu (S k))
                                    < M x (HC x) l sg (rs mu k) (rfs mu k) (rfl mu k))%nat
                                \/ (exec_eval_step_2 (rs mu k) (rs mu (S k))
                                    /\ M x (HC x) l sg (rs mu (S k)) (rfs mu (S k)) (rfl mu (S k))
                                        = M x (HC x) l sg (rs mu k) (rfs mu k) (rfl mu k)))))).
Proof.
        intros H Hb. destruct (excluded_middle (rs mu (S k) = rs mu k)) as [Hs | Hs].
        - left. split; [exact Hs |]. exact (stay_files mu HC Hrun k x l sg H Hb Hs).
        - right.
          assert (Hra : forall y, fop_at (rs mu k) = Some y -> abi_ra (rs mu k) <> _pc_addr (rs mu k))
                  by (intros y Hy; exact (proj2 (c_file x (HC x) _ _ _ _ _ y H Hy))).
          pose proof (r_step mu Hrun k Hb Hs Hra) as Hst. split; [exact Hs |]. split; [exact Hst |].
          exact (c_step x (HC x) _ _ _ _ _ _ _ _ H Hst Hs).
Qed.

Lemma c_cont mu (HC : forall x, contract x) (Hrun : run mu) k x l sg :
        C x (HC x) l sg (rs mu k) (rfs mu k) (rfl mu k) ->
        rb mu (S k) = false ->
        addr_in_log_sec e_static (_pc_addr (rs mu (S k))) = true ->
                C x (HC x) l sg (rs mu (S k)) (rfs mu (S k)) (rfl mu (S k)).
Proof.
        intros H Hb Hl. destruct (c_next mu HC Hrun k x l sg H Hb) as [(Hs & Hf & Hg) | (_ & _ & [Hret | (Hc & _)])].
        - rewrite Hs, Hf, Hg. exact H.
        - destruct Hret as (Hn & _). rewrite Hn in Hl. discriminate Hl.
        - exact Hc.
Qed.

Lemma out_quiet mu (HC : forall x, contract x) k :
        m_ph (mdl mu k) = Pout ->
        inv mu HC k ->
                forall y, ~ (lab_at y (m_g (mdl mu k)) \/ int_at y (m_sg (mdl mu k))).
Proof.
        intros Ep Hi y. unfold inv in Hi. rewrite Ep in Hi.
        destruct Hi as (Hl & _ & _ & Hin & _ & _ & Hr & _).
        intros [Hy | Hy].
        - unfold lab_at in Hy. rewrite (pc_regs _ _ Hr) in Hy. apply (out_lab _ Hl). rewrite Hy. exact (lab_is y).
        - unfold int_at in Hy. rewrite Hin in Hy. discriminate Hy.
Qed.

Lemma rec_at mu (HC : forall x, contract x) k :
        inv mu HC k ->
        rb mu k = false ->
                rec_ok (rfl mu k) (m_sg (mdl mu k)) /\ sbnd (m_sg (mdl mu k)).
Proof.
        intros Hi Hb. unfold inv in Hi. destruct (m_ph (mdl mu k)) as [| x l sg0].
        - destruct Hi as (_ & HG & _). exact (conj (G_rec _ _ _ _ HG) (proj1 HG)).
        - destruct Hi as (_ & HCk & _ & _ & Hsb & (sgp & Esg) & Hpos).
          assert (Hn : L._st_internal sg0 = None) by (rewrite Esg; reflexivity).
          pose proof (c_reset x (HC x) _ _ _ _ _ HCk) as Hr.
          destruct Hpos as [(Hpi & -> & _) | (Hpc & [-> | ->] & _)].
          + destruct (Z.eqb_spec (_pc_addr (rs mu k)) (op_addr x)) as [E | E].
            * exfalso. apply pc_internal_iff in Hpi. apply (proj2 Hpi). rewrite E. exact (lab_is x).
            * exact (conj Hr Hsb).
          + rewrite Hpc, Z.eqb_refl in Hr. exact (conj Hr Hsb).
          + rewrite Hpc, Z.eqb_refl in Hr. exact (conj (rec_tck x _ _ Hn Hr) Hsb).
Qed.

(* ========================================================================== *)
(* A step of the model                                                        *)
(* ========================================================================== *)

Lemma step_reset mu (HC : forall x, contract x) (Hrun : run mu) k :
        inv mu HC k ->
        rb mu (S k) = true ->
                inv mu HC (S k) /\ stp mu k.
Proof.
        intros Hi Hb1.
        assert (Hs1 : start (rs mu (S k))) by exact (reset_start mu Hrun (S k) Hb1).
        destruct (rb mu k) eqn:Hb0.
        - (* a reset again: the spec stays *)
          assert (Ep : m_ph (mdl mu k) = Pout).
          { unfold inv in Hi. destruct (m_ph (mdl mu k)) as [| x l sg0]; [reflexivity |].
            destruct Hi as (Hb & _). congruence. }
          unfold inv in Hi. rewrite Ep in Hi.
          destruct Hi as (Hl & HG & Hop & Hin & Hr & Hbt & Hreg & Hmem).
          destruct (Hr Hb0) as (Hset & Hrs).
          assert (Em : mdl mu (S k) = Mst Pout (m_sg (mdl mu k)) (zt (rs mu (S k))) (fst (mu (S k)))).
          { rewrite mdl_S. unfold nx. rewrite Hb1, Hb0. reflexivity. }
          assert (Hf : rfs mu (S k) = rfs mu k /\ rfl mu (S k) = rfl mu k).
          { pose proof HG as HG'. unfold G in HG'. rewrite Hset in HG'. cbv beta iota in HG'.
            destruct HG' as (_ & _ & _ & _ & _ & Hfs & Hcl & _).
            destruct (r_reset mu Hrun k Hb1) as (_ & [Hx | (Hfs' & Hrr)]).
            - exact (proj2 Hx).
            - split; [congruence | exact (reset_id _ _ Hcl Hrr)]. }
          split.
          + unfold inv. rewrite Em. cbn [m_ph]. unfold inv_out. cbn [m_sg m_g m_b].
            split; [exact (start_out _ Hs1) |].
            split.
            { rewrite (proj1 Hf), (proj2 Hf). apply (G_tl _ _ _ _ _ HG).
              intros a Ha. destruct Hs1 as (_ & Z1). destruct (reset_start mu Hrun k Hb0) as (_ & Z0).
              rewrite (Z1 a Ha), (Z0 a Ha). reflexivity. }
            split; [exact Hop |]. split; [exact Hin |]. split; [intros _; exact (conj Hset Hrs) |].
            split; [reflexivity |]. split; [reflexivity |]. intros a Ha. exact (zt_out _ a Ha).
          + unfold stp, dl. rewrite Em. cbn [m_sg m_g]. split; [right; reflexivity |].
            unfold gl. cbn [fst snd]. split; [rewrite Hb1, Hrs; tauto |].
            split; intros H; rewrite Hrs in H; discriminate H.
        - (* the first reset *)
          destruct (reset_file mu Hrun k Hb1 Hb0) as (Hfs & Hrr).
          destruct (rec_at mu HC k Hi Hb0) as (Hrec & Hsb).
          destruct (rst_ok _ _ _ _ Hs1 Hrr Hrec Hsb) as (HG1 & Hop1).
          destruct (rst_fields (m_sg (mdl mu k)) (rfl mu (S k))) as (F1 & F2 & F3 & F4).
          assert (Em : mdl mu (S k) = Mst Pout (rst (m_sg (mdl mu k)) (rfl mu (S k))) (zt (rs mu (S k))) (fst (mu (S k)))).
          { rewrite mdl_S. unfold nx. rewrite Hb1, Hb0. reflexivity. }
          split.
          + unfold inv. rewrite Em. cbn [m_ph]. unfold inv_out. cbn [m_sg m_g m_b].
            split; [exact (start_out _ Hs1) |].
            split; [rewrite Hfs; exact HG1 |].
            split; [exact F2 |]. split; [exact F3 |]. split; [intros _; exact (conj F4 F1) |].
            split; [reflexivity |]. split; [reflexivity |]. intros a Ha. exact (zt_out _ a Ha).
          + unfold stp, dl. rewrite Em. cbn [m_sg m_g].
            split; [left; exact (reset_next _ _ F1 F3 F4 Hop1) |].
            unfold gl. cbn [fst snd]. split; [rewrite Hb1, F1; tauto |].
            split; intros H; rewrite F1 in H; discriminate H.
Qed.

Lemma step_out mu (HC : forall x, contract x) (Hrun : run mu) k :
        inv mu HC k ->
        m_ph (mdl mu k) = Pout ->
        rb mu (S k) = false ->
                inv mu HC (S k) /\ stp mu k.
Proof.
        intros Hi Ep Hb1.
        pose proof (out_quiet mu HC k Ep Hi) as Hq.
        unfold inv in Hi. rewrite Ep in Hi.
        destruct Hi as (Hl & HG & Hop & Hin & _ & Hbt & Hreg & Hmem).
        destruct (r_off mu Hrun k Hb1 (out_fop _ Hl)) as (Hfs & Hfl).
        pose proof (r_data mu Hrun k Hl Hb1) as Htl.
        assert (HG1 : G (rs mu (S k)) (rfs mu (S k)) (rfl mu (S k)) (m_sg (mdl mu k))).
        { rewrite Hfs, Hfl. exact (G_tl _ _ _ _ _ HG Htl). }
        destruct (op_at (rs mu (S k))) as [y |] eqn:Eop.
        - (* the entry of a call *)
          assert (Em : mdl mu (S k) = Mst (Pin y (rs mu (S k)) (ent y (rs mu (S k)) (m_sg (mdl mu k))))
                        (ent y (rs mu (S k)) (m_sg (mdl mu k))) (zt (rs mu (S k))) (fst (mu (S k)))).
          { rewrite mdl_S. unfold nx. rewrite Hb1, Ep, Eop. reflexivity. }
          pose proof (op_at_some _ _ Eop) as Hpc.
          assert (Hlab : at_label e_static (rs mu (S k)) = true).
          { apply at_label_iff. rewrite Hpc. exact (lab_is y). }
          pose proof (r_pre mu Hrun k Hl Hlab) as HE.
          assert (HGe : G (rs mu (S k)) (rfs mu (S k)) (rfl mu (S k)) (ent y (rs mu (S k)) (m_sg (mdl mu k)))).
          { apply (G_mono _ _ _ (m_sg (mdl mu k))); try reflexivity. exact HG1. }
          pose proof (c_entry y (HC y) _ _ _ _ Hpc HE HGe eq_refl) as HCe.
          split.
          + unfold inv. rewrite Em. cbn [m_ph]. unfold inv_in. cbn [m_sg m_g m_b].
            split; [exact Hb1 |]. split; [exact HCe |]. split; [exact Hpc |]. split; [exact HE |].
            split; [exact (proj1 HG) |]. split; [exists (m_sg (mdl mu k)); reflexivity |].
            right. split; [exact Hpc |]. split; [left; reflexivity |]. split; reflexivity.
          + unfold stp, dl. rewrite Em. cbn [m_sg m_g].
            split; [left; apply ext_next; first [exact Hop | exact Hin | reflexivity] |].
            unfold gl. cbn [fst snd]. split; [rewrite Hb1; split; intros H; discriminate H |].
            split; [intros _ _; exact (tls_none _ _ _ _ Hq) |].
            intros _ H. exfalso. exact (H eq_refl).
        - (* outside still *)
          assert (Em : mdl mu (S k) = Mst Pout (out (m_sg (mdl mu k))) (zt (rs mu (S k))) (fst (mu (S k)))).
          { rewrite mdl_S. unfold nx. rewrite Hb1, Ep, Eop. reflexivity. }
          assert (Hl1 : addr_in_log_sec e_static (_pc_addr (rs mu (S k))) = false).
          { destruct (addr_in_log_sec e_static (_pc_addr (rs mu (S k)))) eqn:E; [| reflexivity]. exfalso.
            assert (Hpi : pc_internal e_static (rs mu (S k)) = true).
            { apply pc_internal_iff. split; [exact (proj1 (log_sec_iff _) E) | exact (op_at_none_lab _ Eop)]. }
            assert (Hpi0 : pc_internal e_static (rs mu k) = false).
            { apply pc_internal_false. intros (H & _). exact (proj1 (log_sec_false _) Hl H). }
            pose proof (r_enter mu Hrun k Hpi0 Hpi) as Hat. apply at_label_iff in Hat. exact (out_lab _ Hl Hat). }
          split.
          + unfold inv. rewrite Em. cbn [m_ph]. unfold inv_out. cbn [m_sg m_g m_b].
            split; [exact Hl1 |].
            split; [apply (G_mono _ _ _ (m_sg (mdl mu k))); try reflexivity; exact HG1 |].
            split; [reflexivity |]. split; [reflexivity |]. split; [intros H; rewrite Hb1 in H; discriminate H |].
            split; [reflexivity |]. split; [reflexivity |]. intros a Ha. exact (zt_out _ a Ha).
          + unfold stp, dl. rewrite Em. cbn [m_sg m_g].
            split; [left; apply ext_next; first [exact Hop | exact Hin | reflexivity] |].
            unfold gl. cbn [fst snd]. split; [rewrite Hb1; split; intros H; discriminate H |].
            split; [intros _ _; exact (tls_none _ _ _ _ Hq) |].
            intros _ H. exfalso. exact (H eq_refl).
Qed.

Lemma step_in mu (HC : forall x, contract x) (Hrun : run mu) k x l sg0 :
        inv mu HC k ->
        m_ph (mdl mu k) = Pin x l sg0 ->
        rb mu (S k) = false ->
                inv mu HC (S k) /\ stp mu k.
Proof.
        intros Hi Ep Hb1.
        unfold inv in Hi. rewrite Ep in Hi.
        destruct Hi as (Hb0 & HCk & Hpl & HE & Hsb & (sgp & Esg) & Hpos). subst sg0.
        assert (Hra : addr_in_log_sec e_static (abi_ra l) = false)
                by (destruct HE as (_ & _ & _ & H & _); exact H).
        assert (Hlc : lab_eq (zt l) (zt (cp l))) by exact (leq_zt _ _ (lab_cp l)).
        assert (Hlab : lab_eq (zt l) (m_g (mdl mu k))).
        { destruct Hpos as [(_ & _ & -> & _) | (Hpc & _ & -> & _)].
          - exact Hlc.
          - exact (leq_zt _ _ (c_lab x (HC x) _ _ _ _ _ HCk Hpc)). }
        assert (Hsg : m_sg (mdl mu k) = ent x l sgp \/ m_sg (mdl mu k) = tck x (ent x l sgp)
                        \/ m_sg (mdl mu k) = hid x (ent x l sgp)).
        { destruct Hpos as [(_ & -> & _) | (_ & [-> | ->] & _)]; tauto. }
        assert (Hnra : forall a, in_log a -> a <> abi_ra l).
        { intros a Ha E. apply (proj1 (log_sec_false _) Hra). rewrite <- E. exact Ha. }
        destruct (pc_internal e_static (rs mu (S k))) eqn:Epi.
        - (* inside *)
          assert (Em : mdl mu (S k) = Mst (Pin x l (ent x l sgp)) (hid x (ent x l sgp)) (zt (cp l)) (cp l, false)).
          { rewrite mdl_S. unfold nx. rewrite Hb1, Ep, Epi. reflexivity. }
          assert (HC1 : C x (HC x) l (ent x l sgp) (rs mu (S k)) (rfs mu (S k)) (rfl mu (S k))).
          { apply (c_cont mu HC Hrun k x l _ HCk Hb1). apply pc_internal_iff in Epi. apply log_sec_iff. exact (proj1 Epi). }
          split.
          + unfold inv. rewrite Em. cbn [m_ph]. unfold inv_in. cbn [m_sg m_g m_b].
            split; [exact Hb1 |]. split; [exact HC1 |]. split; [exact Hpl |]. split; [exact HE |].
            split; [exact Hsb |]. split; [exists sgp; reflexivity |].
            left. split; [exact Epi |]. repeat split.
          + unfold stp, dl. rewrite Em. cbn [m_sg m_g]. split.
            * left. apply (in_next x (ent x l sgp)); [reflexivity | reflexivity | exact Hsg | right; reflexivity].
            * unfold gl. cbn [fst snd]. split; [rewrite Hb1; split; intros H; discriminate H |].
              split; [intros _ H; discriminate H |].
              intros _ _. apply (sci l _ _ Hlab Hlc).
              change (_pc_addr (zt (cp l))) with (_pc_addr (cp l)). rewrite (cp_lab x l Hpl).
              apply Hnra. apply (sec_log x). pose proof (sz_ge x). lia.
        - destruct (Z.eqb_spec (_pc_addr (rs mu (S k))) (op_addr x)) as [Epc | Epc].
          + (* at the label again *)
            assert (Em : mdl mu (S k) = Mst (Pin x l (ent x l sgp)) (tck x (ent x l sgp))
                        (zt (rs mu (S k))) (fst (mu (S k)))).
            { rewrite mdl_S. unfold nx. rewrite Hb1, Ep, Epi, (proj2 (Z.eqb_eq _ _) Epc). reflexivity. }
            assert (HC1 : C x (HC x) l (ent x l sgp) (rs mu (S k)) (rfs mu (S k)) (rfl mu (S k))).
            { apply (c_cont mu HC Hrun k x l _ HCk Hb1). rewrite Epc. apply log_sec_iff. exact (lab_log x). }
            split.
            * unfold inv. rewrite Em. cbn [m_ph]. unfold inv_in. cbn [m_sg m_g m_b].
              split; [exact Hb1 |]. split; [exact HC1 |]. split; [exact Hpl |]. split; [exact HE |].
              split; [exact Hsb |]. split; [exists sgp; reflexivity |].
              right. split; [exact Epc |]. split; [right; reflexivity |]. split; reflexivity.
            * unfold stp, dl. rewrite Em. cbn [m_sg m_g]. split.
              -- left. apply (in_next x (ent x l sgp)); [reflexivity | reflexivity | exact Hsg | left; reflexivity].
              -- unfold gl. cbn [fst snd]. split; [rewrite Hb1; split; intros H; discriminate H |].
                 split; [intros _ H; discriminate H |].
                 intros _ _. apply (sci l _ _ Hlab (leq_zt _ _ (c_lab x (HC x) _ _ _ _ _ HC1 Epc))).
                 change (_pc_addr (zt (rs mu (S k)))) with (_pc_addr (rs mu (S k))). rewrite Epc.
                 apply Hnra. exact (lab_log x).
          + (* the return *)
            assert (Em : mdl mu (S k) = Mst Pout (ret_state x (ent x l sgp) l (rs mu (S k)))
                        (zr x l (rs mu (S k))) (fst (mu (S k)))).
            { rewrite mdl_S. unfold nx. rewrite Hb1, Ep, Epi, (proj2 (Z.eqb_neq _ _) Epc). reflexivity. }
            assert (Hnot : forall s fs fl, C x (HC x) l (ent x l sgp) s fs fl -> s = rs mu (S k) -> False).
            { intros s fs fl H ->. destruct (c_in x (HC x) _ _ _ _ _ H) as (_ & _ & _ & [H' | H']).
              - rewrite Epi in H'. discriminate H'.
              - exact (Epc H'). }
            assert (HRET : RET x l (ent x l sgp) (rs mu k) (rs mu (S k)) (rfs mu (S k)) (rfl mu (S k))).
            { destruct (c_next mu HC Hrun k x l _ HCk Hb1) as [(Hs & _ & _) | (_ & _ & [H | (H & _)])].
              - exfalso. exact (Hnot _ _ _ HCk (eq_sym Hs)).
              - exact H.
              - exfalso. exact (Hnot _ _ _ H eq_refl). }
            destruct HRET as (Hlog & Hfr & Htls & Hrop & HG1).
            assert (Hopr : L._st_op (ret_state x (ent x l sgp) l (rs mu (S k))) = None).
            { unfold ret_state. cbn [L._st_op]. rewrite (op_at_none _ (out_lab _ Hlog)). reflexivity. }
            assert (Htls' : tl_log_stepcond e_static (m_g (mdl mu k)) (m_sg (mdl mu k))
                        (zr x l (rs mu (S k))) (ret_state x (ent x l sgp) l (rs mu (S k)))).
            { destruct Hpos as [(_ & -> & -> & _) | (Hpc0 & Hsg0 & -> & _)].
              - exact Htls.
              - pose proof (leq_zt _ _ (c_lab x (HC x) _ _ _ _ _ HCk Hpc0)) as Hls.
                apply (tls_only x).
                + intros y [Hy | Hy].
                  * apply addr_inj. unfold lab_at in Hy. rewrite <- Hy. exact Hpc0.
                  * unfold int_at in Hy. destruct Hsg0 as [E | E]; rewrite E in Hy; cbn [L._st_internal ent tck] in Hy.
                    -- discriminate Hy.
                    -- injection Hy as Hy. apply name_inj. symmetry. exact Hy.
                + intros Hp. apply (sc_tr x (zt l) (zt (cp l)) (zt (rs mu k)) _ _ Hlc Hls).
                  apply (tls_get x _ _ _ _ Htls); [right; reflexivity |].
                  exact (pre_tr x (zt l) (zt (rs mu k)) (zt (cp l)) Hls Hlc Hp). }
            assert (Hnx : L.next_op (bh2 (m_sg (mdl mu k)) (ret_state x (ent x l sgp) l (rs mu (S k)))))
                    by exact (ret_next x l sgp _ _ Hsg Hrop).
            split.
            * unfold inv. rewrite Em. cbn [m_ph]. unfold inv_out. cbn [m_sg m_g m_b].
              split; [exact Hlog |]. split; [exact HG1 |]. split; [exact Hopr |]. split; [reflexivity |].
              split; [intros H; rewrite Hb1 in H; discriminate H |]. split; [reflexivity |].
              split; [exact (zr_regs x l _) |]. intros a Ha. exact (zr_mem x l _ a Hfr Ha).
            * unfold stp, dl. rewrite Em. cbn [m_sg m_g]. split.
              -- left. right. right. right. exact Hnx.
              -- unfold gl. cbn [fst snd]. split; [rewrite Hb1; split; intros H; discriminate H |].
                 split; [intros _ _; exact Htls' |].
                 intros _ H. exfalso. exact (H eq_refl).
Qed.

Lemma step_all mu (HC : forall x, contract x) (Hrun : run mu) k :
        inv mu HC k -> inv mu HC (S k) /\ stp mu k.
Proof.
        intros Hi. destruct (rb mu (S k)) eqn:Hb1.
        - exact (step_reset mu HC Hrun k Hi Hb1).
        - destruct (m_ph (mdl mu k)) as [| x l sg0] eqn:Ep.
          + exact (step_out mu HC Hrun k Hi Ep Hb1).
          + exact (step_in mu HC Hrun k x l sg0 Hi Ep Hb1).
Qed.

Lemma inv_all mu (HC : forall x, contract x) (Hrun : run mu) k :
        inv mu HC k.
Proof.
        induction k as [| k IH].
        - unfold inv. cbn [mdl m_ph]. unfold inv_out. cbn [m_sg m_g m_b].
          destruct (r_init mu Hrun) as (Hb & Hs & Hfs & Hfl).
          split; [exact (start_out _ Hs) |]. split; [rewrite Hfs, Hfl; exact (G_init _ Hs) |].
          split; [reflexivity |]. split; [reflexivity |]. split; [intros H; rewrite Hb in H; discriminate H |].
          split; [reflexivity |]. split; [reflexivity |]. intros a Ha. exact (zt_out _ a Ha).
        - exact (proj1 (step_all mu HC Hrun k IH)).
Qed.

Lemma stp_all mu (HC : forall x, contract x) (Hrun : run mu) k :
        stp mu k.
Proof.
        exact (proj2 (step_all mu HC Hrun k (inv_all mu HC Hrun k))).
Qed.

(* ========================================================================== *)
(* A call ends: it returns or a reset comes                                   *)
(* ========================================================================== *)

Definition other (x : op) : op :=
        match x with
                | Osetup => Oappend
                | _ => Osetup
                end.

Lemma other_out x :
        ~ (op_addr x <= op_addr (other x) < op_addr x + sz x).
Proof.
        destruct x; cbn; lia.
Qed.

(* The code of a call has no undefined step. *)
Lemma ub_free (HC : forall x, contract x) x l sg s fs fl :
        C x (HC x) l sg s fs fl ->
        in_sec x s ->
                exists s1, forall s', exec_eval_step_1 s s' -> s' = s1.
Proof.
        intros HCs Hsec.
        destruct (eval_step (rv64d.try_step 0 true) s) as [[u s1] |] eqn:E.
        - exists s1. intros s' H. unfold exec_eval_step_1 in H. cbv zeta in H. rewrite E in H. exact H.
        - exfalso.
          assert (Hr : 0 <= op_addr (other x) < 2 ^ 64).
          { pose proof (addr_range (other x)). pose proof (sz_ge (other x)). lia. }
          pose proof (reg_pc _ _ (ret_to_pc (op_addr (other x)) s) Hr) as Hpt.
          assert (Hne : ret_to (op_addr (other x)) s <> s).
          { intros Et. apply (other_out x). rewrite <- Hpt, Et. apply in_sec_iff. exact Hsec. }
          assert (Hst : STEP s fs fl (ret_to (op_addr (other x)) s) fs fl).
          { split.
            - intros _. split; [left | split; reflexivity].
              unfold exec_eval_step_1. cbv zeta. rewrite E. exact I.
            - intros y Hy. rewrite (sec_fop x s Hsec) in Hy. discriminate Hy. }
          destruct (c_step x (HC x) _ _ _ _ _ _ _ _ HCs Hst Hne) as [(Hl & _) | (Ht & _)].
          + rewrite Hpt in Hl. apply (proj1 (log_sec_false _) Hl). exact (lab_log (other x)).
          + destruct (c_in x (HC x) _ _ _ _ _ Ht) as ([Hs | Hf] & _).
            * apply in_sec_iff in Hs. rewrite Hpt in Hs. exact (other_out x Hs).
            * apply Hf. apply fop_at_none. rewrite Hpt. unfold is_flab. destruct x; cbn; lia.
Qed.

Lemma fret_pc y s fs fl s' fs' fl' :
        fret y s fs fl s' fs' fl' -> _pc_addr s' = abi_ra s.
Proof.
        destruct y; cbn [fret].
        - intros ((_ & _ & H) & _). exact H.
        - intros (_ & _ & H & _). exact H.
        - intros ((_ & _ & H) & _). exact H.
        - intros ((_ & _ & H) & _). exact H.
Qed.

Definition Mx mu (HC : forall x, contract x) (x : op) (l : state) (sg : L.state) (j : nat) : nat :=
        M x (HC x) l sg (rs mu j) (rfs mu j) (rfl mu j).

Lemma never_forever mu (HC : forall x, contract x) (Hrun : run mu) x l sg k :
        (forall j, (k <= j)%nat ->
                C x (HC x) l sg (rs mu j) (rfs mu j) (rfl mu j) /\ rb mu (S j) = false) ->
                False.
Proof.
        intros H.
        assert (Hstep : forall j, (k <= j)%nat ->
                (rs mu (S j) = rs mu j /\ rfs mu (S j) = rfs mu j /\ rfl mu (S j) = rfl mu j)
                \/ (rs mu (S j) <> rs mu j
                    /\ STEP (rs mu j) (rfs mu j) (rfl mu j) (rs mu (S j)) (rfs mu (S j)) (rfl mu (S j))
                    /\ ((Mx mu HC x l sg (S j) < Mx mu HC x l sg j)%nat
                        \/ (exec_eval_step_2 (rs mu j) (rs mu (S j)) /\ Mx mu HC x l sg (S j) = Mx mu HC x l sg j)))).
        { intros j Hj. destruct (H j Hj) as (HCj & Hb).
          destruct (c_next mu HC Hrun j x l sg HCj Hb) as [Hs | (Hs & Hst & [Hret | (_ & Hm)])].
          - left. exact Hs.
          - exfalso. destruct Hret as (Hl & _). destruct (H (S j) ltac:(lia)) as (HC1 & _).
            rewrite (c_log HC _ _ _ _ _ _ HC1) in Hl. discriminate Hl.
          - right. exact (conj Hs (conj Hst Hm)). }
        assert (Hle : forall j, (k <= j)%nat -> (Mx mu HC x l sg (S j) <= Mx mu HC x l sg j)%nat).
        { intros j Hj. destruct (Hstep j Hj) as [(Hs & Hf & Hg) | (_ & _ & [Hm | (_ & Hm)])].
          - unfold Mx. rewrite Hs, Hf, Hg. lia.
          - lia.
          - lia. }
        assert (Hall : forall m j, (k <= j)%nat -> Mx mu HC x l sg j = m -> False).
        { induction m as [m IH] using lt_wf_ind. intros j Hj Hmj.
          destruct (excluded_middle (exists j', (j <= j')%nat /\ (Mx mu HC x l sg j' < m)%nat))
                  as [(j' & Hj' & Hlt) | Hno].
          { exact (IH _ Hlt j' ltac:(lia) eq_refl). }
          assert (Heq : forall d, Mx mu HC x l sg (j + d)%nat = m).
          { induction d as [| d IHd].
            - rewrite Nat.add_0_r. exact Hmj.
            - rewrite Nat.add_succ_r. pose proof (Hle (j + d)%nat ltac:(lia)) as H1.
              assert (H2 : ~ (Mx mu HC x l sg (S (j + d)) < m)%nat).
              { intros H2. apply Hno. exists (S (j + d)). split; [lia | exact H2]. }
              lia. }
          (* from `j` on, every step is a stutter or a tick *)
          assert (Htk : forall d,
                  (rs mu (S (j + d)) = rs mu (j + d) /\ rfs mu (S (j + d)) = rfs mu (j + d)
                        /\ rfl mu (S (j + d)) = rfl mu (j + d))
                  \/ (rs mu (S (j + d)) <> rs mu (j + d)
                      /\ STEP (rs mu (j + d)) (rfs mu (j + d)) (rfl mu (j + d))
                                (rs mu (S (j + d))) (rfs mu (S (j + d))) (rfl mu (S (j + d)))
                      /\ exec_eval_step_2 (rs mu (j + d)) (rs mu (S (j + d))))).
          { intros d. destruct (Hstep (j + d)%nat ltac:(lia)) as [Hs | (Hs & Hst & [Hm | (Ht & _)])].
            - left. exact Hs.
            - exfalso. pose proof (Heq d) as E1. pose proof (Heq (S d)) as E2.
              rewrite Nat.add_succ_r in E2. lia.
            - right. exact (conj Hs (conj Hst Ht)). }
          (* a tick keeps the PC and the file *)
          assert (Hkeep : forall d,
                  _pc_addr (rs mu (S (j + d))) = _pc_addr (rs mu (j + d))
                  /\ rfs mu (S (j + d)) = rfs mu (j + d) /\ rfl mu (S (j + d)) = rfl mu (j + d)).
          { intros d. destruct (Htk d) as [(Hs & Hf & Hg) | (Hs & Hst & Ht)].
            - rewrite Hs. exact (conj eq_refl (conj Hf Hg)).
            - pose proof (pc_tick _ _ Ht) as Hpc. split; [exact Hpc |].
              destruct (H (j + d)%nat ltac:(lia)) as (HCj & _).
              destruct (fop_at (rs mu (j + d))) as [y |] eqn:Ef.
              + exfalso. destruct (c_file x (HC x) _ _ _ _ _ y HCj Ef) as (Hp & Hra).
                pose proof (fret_pc _ _ _ _ _ _ _ (proj2 Hst y Ef Hp)) as Hr. congruence.
              + destruct (c_in x (HC x) _ _ _ _ _ HCj) as ([Hsec | Hf] & _); [| exfalso; exact (Hf Ef)].
                destruct (proj1 Hst (ex_intro _ x Hsec)) as (_ & Hf & Hg). exact (conj Hf Hg). }
          assert (Hsame : forall d, rfs mu (j + d)%nat = rfs mu j /\ rfl mu (j + d)%nat = rfl mu j).
          { induction d as [| d IHd].
            - rewrite Nat.add_0_r. split; reflexivity.
            - rewrite Nat.add_succ_r. destruct (Hkeep d) as (_ & E2 & E3). destruct IHd as (F2 & F3).
              split; congruence. }
          destruct (H j Hj) as (HCj & _).
          destruct (fop_at (rs mu j)) as [y |] eqn:Ef.
          - (* at a label of the file: the file answers *)
            destruct (c_file x (HC x) _ _ _ _ _ y HCj Ef) as (Hp & Hra).
            destruct (r_fair_file mu Hrun j y Ef Hp Hra) as (j1 & Hj1 & Es & Efs & Efl & [Hn | Hb]).
            + pose proof (Htk (j1 - j)%nat) as Hk. replace (j + (j1 - j))%nat with j1 in Hk by lia.
              destruct Hk as [(Hs & _) | (_ & Hst & Ht)]; [exact (Hn Hs) |].
              assert (Ef1 : fop_at (rs mu j1) = Some y) by (rewrite Es; exact Ef).
              assert (Hp1 : fpre y (rs mu j1) (rfs mu j1)) by (rewrite Es, Efs; exact Hp).
              pose proof (fret_pc _ _ _ _ _ _ _ (proj2 Hst y Ef1 Hp1)) as Hr.
              pose proof (pc_tick _ _ Ht) as Hpc. rewrite Es in Hr, Hpc. congruence.
            + destruct (H j1 ltac:(lia)) as (_ & Hb'). congruence.
          - (* in the code: the code runs *)
            destruct (c_in x (HC x) _ _ _ _ _ HCj) as ([Hsec | Hf] & _); [| exfalso; exact (Hf Ef)].
            pose (P := fun s => C x (HC x) l sg s (rfs mu j) (rfl mu j) /\ in_sec x s).
            assert (P1 : forall s, P s -> in_sec x s) by (intros s Hs; exact (proj2 Hs)).
            assert (P2 : forall s, P s -> exists s', exec_eval_step_1 s s' /\ s' <> s).
            { intros s (Hs & Hq). exact (c_enabled x (HC x) _ _ _ _ _ Hs (ex_intro _ x Hq)). }
            assert (P3 : forall s s', P s -> exec_eval_step_2 s s' -> P s').
            { intros s s' (Hs & Hq) Ht.
              pose proof (pc_tick _ _ Ht) as Hpc.
              assert (Hq' : in_sec x s') by (apply in_sec_iff; rewrite Hpc; apply in_sec_iff; exact Hq).
              destruct (excluded_middle (s' = s)) as [-> | Hne]; [exact (conj Hs Hq) |].
              assert (Hst : STEP s (rfs mu j) (rfl mu j) s' (rfs mu j) (rfl mu j)).
              { split.
                - intros _. split; [right; exact Ht | split; reflexivity].
                - intros z Hz. rewrite (sec_fop x s Hq) in Hz. discriminate Hz. }
              destruct (c_step x (HC x) _ _ _ _ _ _ _ _ Hs Hst Hne) as [(Hl & _) | (Hc & _)].
              - exfalso. apply in_sec_iff in Hq'. apply (proj1 (log_sec_false _) Hl). exact (sec_log x _ Hq').
              - exact (conj Hc Hq'). }
            destruct (r_fair_exec mu Hrun x P P1 P2 P3 j (conj HCj Hsec)) as (j1 & Hj1 & (HP & Hq) & [Hx | Hb]).
            + destruct (ub_free HC x l sg _ _ _ HP Hq) as (s1 & Hdet).
              pose proof (Htk (j1 - j)%nat) as Hk. replace (j + (j1 - j))%nat with j1 in Hk by lia.
              destruct Hk as [(Hs & _) | (Hs & Hst & Ht)].
              * destruct (c_enabled x (HC x) _ _ _ _ _ HP (ex_intro _ x Hq)) as (s2 & H2 & Hne).
                rewrite Hs in Hx. apply Hne. rewrite (Hdet _ H2), (Hdet _ Hx). reflexivity.
              * (* a step of the code moves the PC, a tick keeps it *)
                destruct (H j1 ltac:(lia)) as (HC1 & _).
                apply (c_move x (HC x) _ _ _ _ _ _ HC1 (ex_intro _ x Hq) Hx).
                exact (pc_tick _ _ Ht).
            + destruct (H j1 ltac:(lia)) as (_ & Hb'). congruence. }
        exact (Hall _ k (le_n k) eq_refl).
Qed.

Lemma pin_next mu j x l sg0 :
        m_ph (mdl mu j) = Pin x l sg0 ->
                m_ph (mdl mu (S j)) = Pout \/ m_ph (mdl mu (S j)) = Pin x l sg0.
Proof.
        intros Ep. rewrite mdl_S. unfold nx. rewrite Ep.
        destruct (rb mu (S j)); [left; reflexivity |].
        destruct (pc_internal e_static (rs mu (S j))); [right; reflexivity |].
        destruct (_pc_addr (rs mu (S j)) =? op_addr x); [right | left]; reflexivity.
Qed.

Lemma call_ends mu (HC : forall x, contract x) (Hrun : run mu) k x l sg0 :
        m_ph (mdl mu k) = Pin x l sg0 ->
                exists j, (k <= j)%nat /\ m_ph (mdl mu j) <> Pout /\ m_ph (mdl mu (S j)) = Pout.
Proof.
        intros Ep.
        destruct (excluded_middle (exists j, (k <= j)%nat /\ m_ph (mdl mu j) <> Pout /\ m_ph (mdl mu (S j)) = Pout))
                as [H | Hno]; [exact H |].
        exfalso.
        assert (Hall : forall d, m_ph (mdl mu (k + d)) = Pin x l sg0).
        { induction d as [| d IH].
          - rewrite Nat.add_0_r. exact Ep.
          - rewrite Nat.add_succ_r. destruct (pin_next mu _ _ _ _ IH) as [E | E]; [| exact E].
            exfalso. apply Hno. exists (k + d)%nat. split; [lia |]. split; [rewrite IH; discriminate | exact E]. }
        apply (never_forever mu HC Hrun x l sg0 k). intros j Hj.
        pose proof (Hall (j - k)%nat) as E. replace (k + (j - k))%nat with j in E by lia.
        pose proof (inv_all mu HC Hrun j) as Hi. unfold inv in Hi. rewrite E in Hi.
        destruct Hi as (_ & HCj & _).
        split; [exact HCj |].
        destruct (rb mu (S j)) eqn:Hb; [| reflexivity].
        exfalso. pose proof (Hall (S (j - k))) as E1. replace (k + S (j - k))%nat with (S j) in E1 by lia.
        rewrite mdl_S in E1. unfold nx in E1. rewrite Hb in E1. discriminate E1.
Qed.

(* ========================================================================== *)
(* The spec                                                                   *)
(* ========================================================================== *)

Lemma lab_all mu (HC : forall x, contract x) (Hrun : run mu) n :
        tl_log_labels_eq e_static (m_g (mdl mu n)) (m_sg (mdl mu n))
        /\ tl_log_args_eq e_static (m_g (mdl mu n)) (m_sg (mdl mu n)).
Proof.
        pose proof (inv_all mu HC Hrun n) as Hi. destruct (m_ph (mdl mu n)) as [| x l sg0] eqn:Ep.
        - pose proof (out_quiet mu HC n Ep Hi) as Hq. unfold inv in Hi. rewrite Ep in Hi.
          destruct Hi as (_ & _ & Hop & _).
          split.
          + apply labels_ok. intros y. rewrite Hop.
            split; [intros H; exfalso; exact (Hq y (or_introl H)) | intros H; discriminate H].
          + apply args_ok. intros y H. exfalso. exact (Hq y (or_introl H)).
        - unfold inv in Hi. rewrite Ep in Hi.
          destruct Hi as (_ & HCk & Hpl & _ & _ & (sgp & ->) & Hpos).
          destruct Hpos as [(Hpi & -> & -> & _) | (Hpc & Hsg & -> & _)].
          + assert (Hn : forall y, ~ lab_at y (zt (cp l))).
            { intros y H. unfold lab_at in H. change (_pc_addr (zt (cp l))) with (_pc_addr (cp l)) in H.
              apply (proj2 (proj1 (pc_internal_iff _) (cp_internal x l Hpl))). rewrite H. exact (lab_is y). }
            split.
            * apply labels_ok. intros y.
              split; [intros H; exfalso; exact (Hn y H) | intros H; discriminate H].
            * apply args_ok. intros y H. exfalso. exact (Hn y H).
          + pose proof (c_lab x (HC x) _ _ _ _ _ HCk Hpc) as Hle.
            assert (Hop : L._st_op (m_sg (mdl mu n)) = Some (op_name x))
                    by (destruct Hsg as [E | E]; rewrite E; reflexivity).
            assert (Har : L.st_arg (m_sg (mdl mu n)) = arg_of x (zt l))
                    by (destruct Hsg as [E | E]; rewrite E; reflexivity).
            split.
            * apply labels_ok. intros y. rewrite Hop. unfold lab_at.
              change (_pc_addr (zt (rs mu n))) with (_pc_addr (rs mu n)). rewrite Hpc. split.
              -- intros H. apply addr_inj in H. subst y. reflexivity.
              -- intros H. injection H as H. apply name_inj in H. subst y. reflexivity.
            * apply args_ok. intros y H. unfold lab_at in H.
              change (_pc_addr (zt (rs mu n))) with (_pc_addr (rs mu n)) in H.
              rewrite Hpc in H. apply addr_inj in H. subst y. rewrite Har. symmetry.
              exact (arg_of_lab x l _ Hle).
Qed.

Lemma spec_L mu (HC : forall x, contract x) (Hrun : run mu) :
        L.spec (fun n => m_sg (mdl mu n)).
Proof.
        split; [| split].
        - unfold L.init, Lift1. cbn. repeat split.
        - intros k. destruct (stp_all mu HC Hrun k) as (Hn & _). destruct Hn as [Hn | Hn].
          + left. exact (reads_bh2 L.next (fun n => m_sg (mdl mu n)) k next_reads Hn).
          + right. unfold Unchanged, Lift2, util_suffix. cbv beta. rewrite Nat.add_0_r, Nat.add_1_r. exact Hn.
        - unfold L.F. apply wf_gen. intros k Hen. exfalso.
          assert (Hact : forall j, (k <= j)%nat -> m_ph (mdl mu j) <> Pout).
          { intros j Hj Ep. destruct (Hen (j - k)%nat) as (beh' & H0 & Hn & _).
            replace (k + (j - k))%nat with j in H0 by lia.
            pose proof (op_active beh' Hn) as Ha. rewrite H0 in Ha. unfold util_suffix in Ha.
            cbv beta in Ha. rewrite Nat.add_0_r in Ha.
            pose proof (inv_all mu HC Hrun j) as Hi. unfold inv in Hi. rewrite Ep in Hi.
            destruct Hi as (_ & _ & Hop & Hin & _). rewrite Hop, Hin in Ha. tauto. }
          destruct (m_ph (mdl mu k)) as [| x l sg0] eqn:Ep; [exact (Hact k (le_n k) Ep) |].
          destruct (call_ends mu HC Hrun k x l sg0 Ep) as (j & Hkj & _ & Hj1).
          exact (Hact (S j) ltac:(lia) Hj1).
Qed.

Lemma spec_h mu (HC : forall x, contract x) (Hrun : run mu) :
        exists beta : behavior (state * bool),
        (forall n, rm e_static (beta n) = rm e_static (fst (mu n)))
        /\ (\rel_map (hide e_static) (tl_log_spec e_static))%tla beta.
Proof.
        exists (fun n => m_b (mdl mu n)). split.
        - intros n. pose proof (inv_all mu HC Hrun n) as Hi. unfold inv in Hi.
          destruct (m_ph (mdl mu n)) as [| x l sg0].
          + destruct Hi as (_ & _ & _ & _ & _ & -> & _). reflexivity.
          + destruct Hi as (Hb & _ & Hpl & _ & _ & _ & [(Hpi & _ & _ & ->) | (_ & _ & _ & ->)]); [| reflexivity].
            unfold rm. cbn [fst snd]. rewrite (cp_internal x l Hpl).
            change (fst (fst (mu n))) with (rs mu n). change (snd (fst (mu n))) with (rb mu n).
            rewrite Hpi, Hb. reflexivity.
        - exists (fun n => (m_g (mdl mu n), rb mu n)). split.
          + apply stuttering_equivalent0_pointwise. intros n.
            pose proof (inv_all mu HC Hrun n) as Hi. unfold inv in Hi. unfold hide. cbn [fst snd].
            destruct (m_ph (mdl mu n)) as [| x l sg0].
            * destruct Hi as (_ & _ & _ & _ & _ & -> & Hreg & Hmem).
              split; [reflexivity |]. split; [exact (eq_sym Hreg) |].
              intros a Ha. symmetry. apply Hmem. apply not_true_iff_false. intros E.
              exact (Ha (proj2 (data_sec_in_tl _) E)).
            * destruct Hi as (Hb & _ & _ & _ & _ & _ & [(_ & _ & -> & ->) | (_ & _ & -> & ->)]).
              -- cbn [fst snd]. split; [exact (eq_sym Hb) |]. split; [reflexivity |].
                 intros a Ha. symmetry. apply zt_out. apply not_true_iff_false. intros E.
                 exact (Ha (proj2 (data_sec_in_tl _) E)).
              -- split; [reflexivity |]. split; [reflexivity |].
                 intros a Ha. symmetry. apply zt_out. apply not_true_iff_false. intros E.
                 exact (Ha (proj2 (data_sec_in_tl _) E)).
          + exists (dl mu). split; [apply stuttering_equivalent_pointwise; intros n; reflexivity |].
            split; [| split; [| split]].
            * exists (fun n => m_sg (mdl mu n)). split; [| exact (spec_L mu HC Hrun)].
              apply stuttering_equivalent0_pointwise. intros n. reflexivity.
            * intros n. unfold Lift1, util_suffix. cbv beta. rewrite Nat.add_0_r. exact (lab_all mu HC Hrun n).
            * intros n. left. unfold Lift2, util_suffix. cbv beta. rewrite Nat.add_0_r, Nat.add_1_r.
              exact (proj2 (stp_all mu HC Hrun n)).
            * apply wf_gen. intros k Hen. exfalso.
              assert (Hact : forall j, (k <= j)%nat -> m_ph (mdl mu j) <> Pout).
              { intros j Hj Ep. destruct (Hen (j - k)%nat) as (beh' & H0 & Hn & _).
                replace (k + (j - k))%nat with j in H0 by lia.
                unfold Lift2 in Hn. rewrite H0 in Hn. unfold util_suffix in Hn. cbv beta in Hn.
                rewrite Nat.add_0_r in Hn.
                destruct Hn as (_ & Hf). destruct (fair_some _ _ _ _ Hf) as (y & Hy).
                exact (out_quiet mu HC j Ep (inv_all mu HC Hrun j) y Hy). }
              destruct (m_ph (mdl mu k)) as [| x l sg0] eqn:Ep; [exact (Hact k (le_n k) Ep) |].
              destruct (call_ends mu HC Hrun k x l sg0 Ep) as (j & Hkj & _ & Hj1).
              exact (Hact (S j) ltac:(lia) Hj1).
Qed.

Lemma spec_of_run (mu : behavior ((state * bool) * FT.state)) :
        run mu ->
        (forall x, contract x) ->
                exists beta : behavior (state * bool),
                (forall n, rm e_static (beta n) = rm e_static (fst (mu n)))
                /\ (\rel_map (hide e_static) (tl_log_spec e_static))%tla beta.
Proof.
        intros Hr HC. exact (spec_h mu HC Hr).
Qed.
