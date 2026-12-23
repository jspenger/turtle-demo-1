(* SPDX-License-Identifier: NoAssertionLicense *)
(* GENERATED_BY_AI: CLAUDE_FABLE_5_2 OR OPUS_5_5 *)

(* Lemmas that the contracts of the six procedures share. *)

Require Import Stdlib.Bool.Bool.
Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Lists.List.

Require Import turtle.compat.sail.riscv.prelude_all.
Require Import turtle.compat.sail.riscv.lib.unsafe.extern.prelude_all.
Require Import turtle.compat.sail.riscv.lib.conf.preserve_conf.
Require Import turtle.gen.e_proof.
Require Import turtle.gen.f_proof.
Require Import turtle.gen.j_proof.
Require Import turtle.gen.k_proof.
Require Import turtle.demo.log.conf_default.
Require Import turtle.demo.log.tl_log_spec.
Require Import turtle.demo.log.thm_def.
Require Import turtle.demo.log.gen.log_mem.
Require Import turtle.demo.log.gen.log_if.

Module T := rv64d_types.
Module L := turtle.demo.log.tl_log_spec_tla.

#[local] Open Scope Z_scope.

(* ========================================================================== *)
(* The conf                                                                   *)
(* ========================================================================== *)

Lemma conf_keep s s' :
        preserve_conf s s' ->
        conf_default s ->
                conf_default s'.
Proof.
        unfold preserve_conf, conf_default.
        intros (P0 & P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14)
                (C0 & C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13 & C14).
        repeat split; congruence.
Qed.

Lemma conf_same s s' :
        conf_default s ->
        conf_default s' ->
                preserve_conf s s'.
Proof.
        unfold preserve_conf, conf_default.
        intros (C0 & C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13 & C14)
                (D0 & D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8 & D9 & D10 & D11 & D12 & D13 & D14).
        repeat split; congruence.
Qed.

Lemma conf_default_only l s s' :
        forallb (fun r => negb (reg_in l r)) preserve_conf_regs = true ->
        only l s s' ->
        conf_default s ->
                conf_default s'.
Proof.
        intros Hl Ho. exact (conf_keep s s' (preserve_conf_only l s s' Hl Ho)).
Qed.

(* ========================================================================== *)
(* The regs that the ABI keeps                                                *)
(* ========================================================================== *)

Definition abi_keep_regs : list T.register :=
        T.R_bitvector_64 T.x2 :: T.R_bitvector_64 T.x3 :: T.R_bitvector_64 T.x4 ::
        T.R_bitvector_64 T.x8 :: T.R_bitvector_64 T.x9 ::
        T.R_bitvector_64 T.x18 :: T.R_bitvector_64 T.x19 :: T.R_bitvector_64 T.x20 ::
        T.R_bitvector_64 T.x21 :: T.R_bitvector_64 T.x22 :: T.R_bitvector_64 T.x23 ::
        T.R_bitvector_64 T.x24 :: T.R_bitvector_64 T.x25 :: T.R_bitvector_64 T.x26 ::
        T.R_bitvector_64 T.x27 :: nil.

Lemma abi_stepcond_refl s :
        abi_stepcond s s.
Proof.
        unfold abi_stepcond, abi_stepcond_preserve_regs, abi_stepcond_preserve_conf, preserve_conf.
        repeat split.
Qed.

Lemma abi_stepcond_trans a b c :
        abi_stepcond a b ->
        abi_stepcond b c ->
                abi_stepcond a c.
Proof.
        unfold abi_stepcond, abi_stepcond_preserve_regs, abi_stepcond_preserve_conf, preserve_conf.
        intros H1 H2. repeat match goal with H : _ /\ _ |- _ => destruct H end.
        repeat split; congruence.
Qed.

Lemma abi_stepcond_sym a b :
        abi_stepcond a b ->
                abi_stepcond b a.
Proof.
        unfold abi_stepcond, abi_stepcond_preserve_regs, abi_stepcond_preserve_conf, preserve_conf.
        intros H. repeat match goal with H : _ /\ _ |- _ => destruct H end.
        repeat split; congruence.
Qed.

(* Two states with the same regs. *)
Lemma abi_stepcond_regs a b a' b' :
        st_regs a' = st_regs a ->
        st_regs b' = st_regs b ->
        abi_stepcond a b ->
                abi_stepcond a' b'.
Proof.
        intros Ha Hb.
        unfold abi_stepcond, abi_stepcond_preserve_regs, abi_stepcond_preserve_conf, preserve_conf,
                _state_regs_to_bv, st_regs_read, _regs_read.
        rewrite Ha, Hb. exact (fun H => H).
Qed.

(* A step that writes none of the kept regs and none of the conf. *)
Lemma abi_stepcond_only l s s' :
        forallb (fun r => negb (reg_in l r)) (abi_keep_regs ++ preserve_conf_regs) = true ->
        only l s s' ->
                abi_stepcond s s'.
Proof.
        intros Hl Ho. rewrite forallb_app in Hl. apply andb_true_iff in Hl. destruct Hl as (Hk & Hc).
        split; [| exact (preserve_conf_only l s s' Hc Ho)].
        destruct Ho as (_ & Ho).
        assert (Hr : forall r, In (T.R_bitvector_64 r) abi_keep_regs ->
                _state_regs_to_bv s r = _state_regs_to_bv s' r).
        { intros r Hin. unfold _state_regs_to_bv, st_regs_read, _regs_read. symmetry.
          apply (Ho (T.R_bitvector_64 r)).
          rewrite forallb_forall in Hk. specialize (Hk _ Hin).
          destruct (reg_in l _); [discriminate Hk | reflexivity]. }
        unfold abi_stepcond_preserve_regs. repeat split; apply Hr; cbn; tauto.
Qed.

(* ========================================================================== *)
(* The states of the spec side                                                *)
(* ========================================================================== *)

Lemma cp_pc l :
        0 <= _pc_addr l + 4 < 2 ^ 64 ->
                _pc_addr (cp l) = _pc_addr l + 4.
Proof.
        intros H. unfold cp. unfold _pc_addr at 1.
        unfold st_regs_read, st_regs_write, _regs_read, _regs_write. cbn [st_regs].
        rewrite T.register_lookup_set. apply definitions.Z_to_bv_small.
        unfold definitions.bv_modulus. exact H.
Qed.

Lemma cp_reg l r :
        r <> T.R_bitvector_64 T.PC ->
                T.register_lookup r (st_regs (cp l)) = T.register_lookup r (st_regs l).
Proof.
        intros Hr. unfold cp. apply (lookup_set_other r (T.R_bitvector_64 T.PC)).
        apply not_true_iff_false. intros E. apply Hr.
        destruct r; try discriminate E. f_equal.
        apply T.register_bitvector_64_beq_iff. exact E.
Qed.

Lemma cp_mem l :
        st_mem (cp l) = st_mem l.
Proof.
        reflexivity.
Qed.

Lemma abi_stepcond_cp l :
        abi_stepcond l (cp l).
Proof.
        apply (abi_stepcond_only (T.R_bitvector_64 T.PC :: nil)); [vm_compute; reflexivity |].
        split; [reflexivity |]. intros r Hr. apply cp_reg. intros ->.
        vm_compute in Hr. discriminate Hr.
Qed.

Lemma abi_stepcond_zt a b :
        abi_stepcond a b ->
                abi_stepcond (zt a) (zt b).
Proof.
        exact (abi_stepcond_regs a b (zt a) (zt b) eq_refl eq_refl).
Qed.

(* The memory of `zt` outside the data of tl_log. *)
Lemma zt_mem_out s x :
        0 <= x < 2 ^ 64 ->
        in_tl x = false ->
                st_mem (zt s) (definitions.Z_to_bv 64 x) = st_mem s (definitions.Z_to_bv 64 x).
Proof.
        intros Hx Ht. unfold zt. cbn [st_mem].
        rewrite definitions.Z_to_bv_small by (unfold definitions.bv_modulus; exact Hx).
        rewrite Ht. reflexivity.
Qed.

Lemma data_sec_in_tl a :
        addr_in_data_sec e_static a <-> in_tl a = true.
Proof.
        unfold addr_in_data_sec, in_tl, TL.
        match goal with |- context [e_static ?n] => change (e_static n) with 0x100000 end.
        match goal with |- context [_section_size ?c] => change (_section_size c) with 48 end.
        split.
        - intros H. apply andb_true_iff. split; [apply Z.leb_le | apply Z.ltb_lt]; lia.
        - intros H. apply andb_true_iff in H. destruct H as (H1 & H2).
          apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia.
Qed.

(* The bytes of a buffer that is not in the data of tl_log. *)
Lemma mem_bytes_zt s a n :
        0 <= a ->
        a + n <= 2 ^ 64 ->
        addr_not_in_tl_log e_static a n ->
                _mem_bytes (zt s) a n = _mem_bytes s a n.
Proof.
        intros Ha Hn Ho. unfold _mem_bytes. cbv zeta. apply map_ext_in. intros i Hi.
        apply in_seq in Hi.
        rewrite (zt_mem_out s (a + Z.of_nat i)); [reflexivity | lia |].
        destruct (in_tl (a + Z.of_nat i)) eqn:E; [| reflexivity].
        exfalso. apply (Ho (a + Z.of_nat i)); [lia |]. apply data_sec_in_tl. exact E.
Qed.

Lemma mem64_zt s a :
        0 <= a ->
        a + 8 <= 2 ^ 64 ->
        addr_not_in_tl_log e_static a 8 ->
                _mem_64 (zt s) a = _mem_64 s a.
Proof.
        intros Ha Ha' Ho.
        assert (Hi : forall i, 0 <= i < 8 -> in_tl (a + i) = false).
        { intros i Hi. destruct (in_tl (a + i)) eqn:E; [| reflexivity].
          exfalso. apply (Ho (a + i)); [lia |]. apply data_sec_in_tl. exact E. }
        unfold _mem_64, st_mem_read, _mem_read.
        change (definitions.bv_seq (definitions.Z_to_bv 64 a) (Z.of_N 8))
                with (List.map (definitions.bv_add_Z (definitions.Z_to_bv 64 a))
                        (0 :: 1 :: 2 :: 3 :: 4 :: 5 :: 6 :: 7 :: nil)).
        cbn [List.map]. rewrite !bv_add_Z_64.
        rewrite !(zt_mem_out s) by first [lia | apply Hi; lia].
        reflexivity.
Qed.

(* A read of 8 bytes: two words. *)
Lemma mem_read_8 m a :
        definitions.bv_unsigned (_mem_read m (definitions.Z_to_bv 64 a) 8)
                = mw m a + 2 ^ 32 * mw m (a + 4).
Proof.
        unfold _mem_read. rewrite definitions.Z_to_bv_unsigned.
        change (definitions.bv_seq (definitions.Z_to_bv 64 a) (Z.of_N 8))
                with (List.map (definitions.bv_add_Z (definitions.Z_to_bv 64 a))
                        (0 :: 1 :: 2 :: 3 :: 4 :: 5 :: 6 :: 7 :: nil)).
        cbn [List.map]. rewrite !bv_add_Z_64.
        unfold definitions.little_endian_to_bv. simpl.
        fold (mb m (a + 0)) (mb m (a + 1)) (mb m (a + 2)) (mb m (a + 3))
                (mb m (a + 4)) (mb m (a + 5)) (mb m (a + 6)) (mb m (a + 7)).
        rewrite Z.add_0_r. rewrite ?Z.lor_0_r.
        assert (B0 := mb_range m a). assert (B1 := mb_range m (a + 1)).
        assert (B2 := mb_range m (a + 2)). assert (B3 := mb_range m (a + 3)).
        assert (B4 := mb_range m (a + 4)). assert (B5 := mb_range m (a + 5)).
        assert (B6 := mb_range m (a + 6)). assert (B7 := mb_range m (a + 7)).
        rewrite (lor_shiftl_8 (mb m (a + 6))) by lia.
        rewrite (lor_shiftl_8 (mb m (a + 5))) by lia.
        rewrite (lor_shiftl_8 (mb m (a + 4))) by lia.
        rewrite (lor_shiftl_8 (mb m (a + 3))) by lia.
        rewrite (lor_shiftl_8 (mb m (a + 2))) by lia.
        rewrite (lor_shiftl_8 (mb m (a + 1))) by lia.
        rewrite (lor_shiftl_8 (mb m a)) by lia.
        unfold definitions.bv_wrap, definitions.bv_modulus.
        change (2 ^ Z.of_N (8 * 8)) with (2 ^ 64).
        unfold mw.
        replace (a + 4 + 1) with (a + 5) by lia. replace (a + 4 + 2) with (a + 6) by lia.
        replace (a + 4 + 3) with (a + 7) by lia.
        rewrite Z.mod_small by lia. lia.
Qed.

(* A 64-bit value of two words, the high one zero. *)
Lemma mem64_words s a lo :
        0 <= a ->
        a + 8 <= 2 ^ 64 ->
        mw (st_mem s) a = lo ->
        mw (st_mem s) (a + 4) = 0 ->
                _mem_64 s a = lo.
Proof.
        intros _ _ Hlo Hhi. unfold _mem_64, st_mem_read, definitions.bv_signed.
        rewrite mem_read_8, Hlo, Hhi, Z.mul_0_r, Z.add_0_r.
        pose proof (mw_range (st_mem s) a) as Hr. rewrite Hlo in Hr.
        apply definitions.bv_swrap_small.
        match goal with |- context [definitions.bv_half_modulus ?n] =>
                let v := eval vm_compute in (definitions.bv_half_modulus n) in
                change (definitions.bv_half_modulus n) with v end.
        lia.
Qed.

(* ========================================================================== *)
(* The data of tl_log                                                         *)
(* ========================================================================== *)

Lemma tl_same_refl s :
        tl_same s s.
Proof.
        intros a _. reflexivity.
Qed.

Lemma tl_same_trans a b c :
        tl_same a b ->
        tl_same b c ->
                tl_same a c.
Proof.
        intros H1 H2 x Hx. rewrite (H2 x Hx). exact (H1 x Hx).
Qed.

Lemma tl_same_mem s s' :
        st_mem s' = st_mem s ->
                tl_same s s'.
Proof.
        intros H x _. unfold mb. rewrite H. reflexivity.
Qed.

Lemma in_tl_range a :
        TL <= a < TL + 48 ->
                in_tl a = true.
Proof.
        intros H. unfold in_tl. apply andb_true_iff. split; [apply Z.leb_le | apply Z.ltb_lt]; lia.
Qed.

Lemma w_same s s' off :
        tl_same s s' ->
        0 <= off <= 44 ->
                w s' off = w s off.
Proof.
        intros H Ho. unfold w, mw.
        rewrite (H (TL + off)), (H (TL + off + 1)), (H (TL + off + 2)), (H (TL + off + 3))
                by (apply in_tl_range; lia).
        reflexivity.
Qed.

(* `G` reads only the data of tl_log. *)
Lemma G_tl s s' fs fl sg :
        G s fs fl sg ->
        tl_same s s' ->
                G s' fs fl sg.
Proof.
        intros (Hb & Hg) Ht. split; [exact Hb |].
        rewrite !(w_same s s') by first [exact Ht | lia].
        rewrite !Ht by (apply in_tl_range; lia).
        exact Hg.
Qed.

(* ========================================================================== *)
(* The return                                                                 *)
(* ========================================================================== *)

(* The memory that the spec allows a call of `x` from `l` to change. *)
Definition mem_frame (x : op) (l s' : state) : Prop :=
        match x with
                | Oread =>
                        forall a,
                        (definitions.bv_unsigned a < abi_arg0 l
                         \/ abi_arg0 l + abi_arg1 l <= definitions.bv_unsigned a) ->
                        in_tl (definitions.bv_unsigned a) = false ->
                                st_mem s' a = st_mem l a
                | Ostat =>
                        forall a,
                        (definitions.bv_unsigned a < abi_arg0 l
                         \/ abi_arg0 l + 32 <= definitions.bv_unsigned a) ->
                        in_tl (definitions.bv_unsigned a) = false ->
                                st_mem s' a = st_mem l a
                | _ =>
                        forall a,
                        in_tl (definitions.bv_unsigned a) = false ->
                                st_mem s' a = st_mem l a
                end.

Lemma zt_cp_reg l r :
        r <> T.PC ->
                _state_regs_to_z (zt (cp l)) r = _state_regs_to_z l r.
Proof.
        intros Hr. unfold _state_regs_to_z, st_regs_read, _regs_read. cbn [zt st_regs].
        rewrite cp_reg; [reflexivity |]. intros H. injection H. exact Hr.
Qed.

Lemma ra_zt_cp l :
        abi_ra (zt (cp l)) = abi_ra l.
Proof.
        apply zt_cp_reg. discriminate.
Qed.

Lemma arg0_zt_cp l :
        abi_arg0 (zt (cp l)) = abi_arg0 l.
Proof.
        apply zt_cp_reg. discriminate.
Qed.

Lemma arg1_zt_cp l :
        abi_arg1 (zt (cp l)) = abi_arg1 l.
Proof.
        apply zt_cp_reg. discriminate.
Qed.

Lemma abi_stepcond_ret l s' :
        abi_stepcond l s' ->
                abi_stepcond (cp l) s'.
Proof.
        intros Hs. exact (abi_stepcond_trans _ _ _ (abi_stepcond_sym _ _ (abi_stepcond_cp l)) Hs).
Qed.

(* The step of the spec of setup, append, truncate_prefix and flush. *)
Lemma ret_keep l s' :
        abi_stepcond l s' ->
        _pc_addr s' = abi_ra l ->
                stepcond (zt (cp l)) (Build_state (st_regs s') (st_mem (zt l))).
Proof.
        intros Hs Hr. split; [| split].
        - exact (abi_stepcond_regs (cp l) s' _ _ eq_refl eq_refl (abi_stepcond_ret l s' Hs)).
        - reflexivity.
        - unfold abi_opt_stepcond_return. rewrite ra_zt_cp. exact Hr.
Qed.

Lemma ret_read l sg s' :
        abi_stepcond l s' ->
        mem_frame Oread l s' ->
        _pc_addr s' = abi_ra l ->
                read_stepcond (zt (cp l)) (zt s') (ret_state Oread sg l s').
Proof.
        intros Hs Hm Hr. split; [| split; [| split]].
        - exact (abi_stepcond_zt _ _ (abi_stepcond_ret l s' Hs)).
        - intros a Ha. rewrite arg0_zt_cp, arg1_zt_cp in Ha. unfold zt. cbn [st_mem].
          destruct (in_tl (definitions.bv_unsigned a)) eqn:E; [reflexivity |]. exact (Hm a Ha E).
        - unfold abi_opt_stepcond_return. rewrite ra_zt_cp. exact Hr.
        - unfold read_ret_eq. rewrite arg0_zt_cp. reflexivity.
Qed.

Lemma ret_stat l sg s' :
        abi_stepcond l s' ->
        mem_frame Ostat l s' ->
        _pc_addr s' = abi_ra l ->
                stat_stepcond (zt (cp l)) (zt s') (ret_state Ostat sg l s').
Proof.
        intros Hs Hm Hr. split; [| split; [| split]].
        - exact (abi_stepcond_zt _ _ (abi_stepcond_ret l s' Hs)).
        - intros a Ha. rewrite arg0_zt_cp in Ha. unfold zt. cbn [st_mem].
          destruct (in_tl (definitions.bv_unsigned a)) eqn:E; [reflexivity |]. exact (Hm a Ha E).
        - unfold abi_opt_stepcond_return. rewrite ra_zt_cp. exact Hr.
        - unfold stat_ret_eq. rewrite arg0_zt_cp. reflexivity.
Qed.

(* The return of a call, from the facts of the implementation. *)
Lemma ret_intro x l sg s s' fs' fl' :
        _pc_addr l = op_addr x ->
        E_precond e_static l ->
        abi_stepcond l s' ->
        mem_frame x l s' ->
        _pc_addr s' = abi_ra l ->
        ret_op x sg (zt l) (zr x l s') (ret_state x sg l s') ->
        G s' fs' fl' (ret_state x sg l s') ->
                RET x l sg s s' fs' fl'.
Proof.
        intros Hl He Hs Hm Hr Ho Hg.
        assert (Hpc : _pc_addr (zt (cp l)) = op_addr x + 4).
        { change (_pc_addr (zt (cp l))) with (_pc_addr (cp l)).
          rewrite cp_pc; rewrite Hl; [reflexivity |]. destruct x; cbn [op_addr]; lia. }
        unfold RET. split; [| split; [| split; [| split]]].
        - rewrite Hr. destruct He as (_ & _ & _ & He & _). exact He.
        - destruct x; first [exact I | exact Hm].
        - unfold tl_log_stepcond, setup_at_label, append_at_label, read_at_label,
                truncate_prefix_at_label, flush_at_label, stat_at_label,
                setup_internal, append_internal, read_internal,
                truncate_prefix_internal, flush_internal, stat_internal.
          rewrite Hpc.
          destruct x; refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))); intros [Ha | Hi] Hp;
                try (exfalso; vm_compute in Ha; discriminate Ha);
                cbn [hid L._st_internal op_name] in Hi; try discriminate Hi.
          all: first
                [ split; [exact (ret_keep l s' Hs Hr) | reflexivity]
                | exact (ret_read l sg s' Hs Hm Hr)
                | exact (ret_stat l sg s' Hs Hm Hr) ].
        - exact Ho.
        - exact Hg.
Qed.

(* The state at the label: `lab_eq` with itself. *)
Lemma lab_eq_refl l :
        lab_eq l l.
Proof.
        split; [apply abi_stepcond_refl |]. split; [apply abi_stepcond_refl |].
        repeat split.
Qed.
