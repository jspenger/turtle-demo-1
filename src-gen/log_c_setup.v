(* SPDX-License-Identifier: NoAssertionLicense *)
(* GENERATED_BY_AI: CLAUDE_FABLE_5_2 OR OPUS_5_5 *)

(* The contract of tl_log_setup. *)

Require Import Stdlib.Bool.Bool.
Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Strings.String.

Require Import turtle.compat.sail.riscv.prelude_all.
Require Import turtle.compat.sail.riscv.lib.unsafe.extern.prelude_all.
Require Import turtle.compat.sail.riscv.lib.conf.preserve_conf.
Require Import turtle.gen.e_proof.
Require Import turtle.gen.f_proof.
Require Import turtle.gen.i_proof.
Require Import turtle.gen.j_proof.
Require Import turtle.gen.k_proof.
Require Import turtle.demo.log.conf_default.
Require Import turtle.demo.log.tl_log_impl.
Require Import turtle.demo.log.tl_log_spec.
Require Import turtle.demo.log.thm_def.
Require Import turtle.demo.log.gen.log_mem.
Require Import turtle.demo.log.gen.log_if.
Require Import turtle.demo.log.gen.log_base.
Require Import turtle.demo.log.gen.log_file.
Require Import turtle.demo.log.gen.ins_setup_0.
Require Import turtle.demo.log.gen.ins_setup_1.
Require Import turtle.demo.log.gen.ins_setup_2.
Require Import turtle.demo.log.gen.ins_setup_3.
Require Import turtle.demo.log.gen.ins_setup_4.
Require Import turtle.demo.log.gen.ins_setup_5.
Require Import turtle.demo.log.gen.ins_setup_6.

Module T := rv64d_types.
Module L := turtle.demo.log.tl_log_spec_tla.
Module FT := turtle.demo.log.tl_file_spec_tla.
Module FG := turtle.demo.log.tl_file_spec.

#[local] Open Scope Z_scope.

(* ========================================================================== *)
(* Memory                                                                     *)
(* ========================================================================== *)

(* The memory of `s` is that of `l` outside the data of tl_log. *)
Definition setup_out (l s : state) : Prop :=
        forall a, in_tl (definitions.bv_unsigned a) = false -> st_mem s a = st_mem l a.

(* The bytes 0 to 23 of the data of tl_log are those of `l`. *)
Definition setup_lo24 (l : state) (m : memory) : Prop :=
        forall a, 0x100000 <= a < 0x100018 -> mb m a = mb (st_mem l) a.

(* The saved return address. *)
Definition setup_sv (l : state) (m : memory) : Prop :=
        mw m 0x100018 = abi_ra l mod 2 ^ 32
        /\ mw m 0x10001c = abi_ra l / 2 ^ 32.

(* The bytes 5 to 7 of the data: the high bytes of the word of sel. *)
Definition setup_z57 (m : memory) : Prop :=
        mb m 0x100005 = 0 /\ mb m 0x100006 = 0 /\ mb m 0x100007 = 0.

(* The status at the label. *)
Definition setup_stat (l : state) : Z :=
        mw (st_mem l) 0x100000.

Lemma setup_bv_range (a : definitions.bv 64) :
        0 <= definitions.bv_unsigned a < 2 ^ 64.
Proof.
        pose proof (definitions.bv_unsigned_in_range _ a) as Hr.
        unfold definitions.bv_modulus in Hr. exact Hr.
Qed.

Lemma setup_write_out m a v x :
        0x100000 <= a ->
        a + 4 <= 0x100030 ->
        in_tl (definitions.bv_unsigned x) = false ->
                _mem_write m (definitions.Z_to_bv 64 a) 4 v x = m x.
Proof.
        intros H1 H2 Hx. unfold in_tl, TL in Hx.
        pose proof (setup_bv_range x) as Hr.
        assert (Ho : definitions.bv_unsigned x < a \/ a + 4 <= definitions.bv_unsigned x).
        { apply andb_false_iff in Hx. destruct Hx as [Hx | Hx];
                  [apply Z.leb_gt in Hx | apply Z.ltb_ge in Hx]; lia. }
        pose proof (mem_write_out m a v (definitions.bv_unsigned x) ltac:(lia) ltac:(lia) Hr Ho) as H.
        unfold mb in H. rewrite definitions.Z_to_bv_bv_unsigned in H.
        apply definitions.bv_eq. exact H.
Qed.

Lemma setup_out_store l s s' a v :
        0x100000 <= a ->
        a + 4 <= 0x100030 ->
        setup_out l s ->
        st_mem s' = _mem_write (st_mem s) (definitions.Z_to_bv 64 a) 4 v ->
                setup_out l s'.
Proof.
        intros H1 H2 Ho Hm x Hx. rewrite Hm, (setup_write_out _ _ _ _ H1 H2 Hx). exact (Ho x Hx).
Qed.

Lemma setup_out_mem l s s' :
        setup_out l s ->
        st_mem s' = st_mem s ->
                setup_out l s'.
Proof.
        intros Ho Hm x Hx. rewrite Hm. exact (Ho x Hx).
Qed.

(* A call of the file that writes the memory `[lo, hi)` of the data. *)
Lemma setup_out_keep l s s' lo hi :
        0x100000 <= lo ->
        hi <= 0x100030 ->
        (forall a,
                (definitions.bv_unsigned a < lo \/ hi <= definitions.bv_unsigned a) ->
                st_mem s' a = st_mem s a) ->
        setup_out l s ->
                setup_out l s'.
Proof.
        intros H1 H2 Hk Ho x Hx. rewrite Hk; [exact (Ho x Hx) |].
        unfold in_tl, TL in Hx.
        apply andb_false_iff in Hx. destruct Hx as [Hx | Hx];
                [apply Z.leb_gt in Hx | apply Z.ltb_ge in Hx]; lia.
Qed.

Lemma setup_mb_keep s s' lo hi x :
        (forall a,
                (definitions.bv_unsigned a < lo \/ hi <= definitions.bv_unsigned a) ->
                st_mem s' a = st_mem s a) ->
        0 <= x < 2 ^ 64 ->
        (x < lo \/ hi <= x) ->
                mb (st_mem s') x = mb (st_mem s) x.
Proof.
        intros Hk Hx Ho. unfold mb. rewrite Hk; [reflexivity |].
        rewrite definitions.Z_to_bv_small; [exact Ho |].
        unfold definitions.bv_modulus. exact Hx.
Qed.

Lemma setup_mw_keep s s' lo hi x :
        (forall a,
                (definitions.bv_unsigned a < lo \/ hi <= definitions.bv_unsigned a) ->
                st_mem s' a = st_mem s a) ->
        0 <= x ->
        x + 4 <= 2 ^ 64 ->
        (x + 4 <= lo \/ hi <= x) ->
                mw (st_mem s') x = mw (st_mem s) x.
Proof.
        intros Hk H0 H1 Ho. unfold mw.
        rewrite !(setup_mb_keep s s' lo hi) by (first [exact Hk | lia]). reflexivity.
Qed.

Lemma setup_lo24_store l m a v :
        0x100018 <= a ->
        a + 4 <= 2 ^ 64 ->
        setup_lo24 l m ->
                setup_lo24 l (_mem_write m (definitions.Z_to_bv 64 a) 4 v).
Proof.
        intros H1 H2 Ho x Hx. rewrite mb_write_other by lia. exact (Ho x Hx).
Qed.

Lemma setup_lo24_mw l m k :
        setup_lo24 l m ->
        0 <= k <= 20 ->
                mw m (0x100000 + k) = mw (st_mem l) (0x100000 + k).
Proof.
        intros H Hk. unfold mw. rewrite !H by lia. reflexivity.
Qed.

Lemma setup_lo24_mb l m k :
        setup_lo24 l m ->
        0 <= k < 24 ->
                mb m (0x100000 + k) = mb (st_mem l) (0x100000 + k).
Proof.
        intros H Hk. apply H. lia.
Qed.

Lemma setup_sv_store l m a v :
        0 <= a ->
        a + 4 <= 0x100018 ->
        setup_sv l m ->
                setup_sv l (_mem_write m (definitions.Z_to_bv 64 a) 4 v).
Proof.
        intros H1 H2 (S1 & S2). split; rewrite mw_write_other by lia; assumption.
Qed.

Lemma setup_z57_store m a v :
        0 <= a ->
        a + 4 <= 0x100005 \/ 0x100008 <= a ->
        a + 4 <= 2 ^ 64 ->
        setup_z57 m ->
                setup_z57 (_mem_write m (definitions.Z_to_bv 64 a) 4 v).
Proof.
        intros H1 H2 H3 (Z5 & Z6 & Z7).
        split; [| split]; rewrite mb_write_other by lia; assumption.
Qed.

(* The bytes of a buffer. *)
Lemma setup_bytes_nth s a r i :
        (i < Z.to_nat r)%nat ->
                nth i (FG._mem_bytes s a r) 0 = mb (st_mem s) (a + Z.of_nat i).
Proof.
        intros Hi. unfold FG._mem_bytes.
        rewrite (nth_indep _ 0
                (definitions.bv_unsigned (st_mem s (definitions.Z_to_bv 64 (a + Z.of_nat 0%nat)))))
                by (rewrite length_map, length_seq; exact Hi).
        rewrite (map_nth (fun i0 : nat =>
                definitions.bv_unsigned (st_mem s (definitions.Z_to_bv 64 (a + Z.of_nat i0))))).
        rewrite seq_nth by exact Hi. reflexivity.
Qed.

(* The four bytes of a word read from the file. *)
Lemma setup_mw_bytes m a fl o :
        (forall i, 0 <= i < 4 -> mb m (a + i) = fbyte fl (o + i)) ->
                mw m a = fword fl o.
Proof.
        intros H. unfold mw, fword.
        pose proof (H 0 ltac:(lia)) as B0. rewrite !Z.add_0_r in B0.
        rewrite B0, (H 1), (H 2), (H 3) by lia. reflexivity.
Qed.

(* The code of tl_log stays where the memory below the data stays. *)
Lemma setup_text_kept stmnts addr s s' :
        (forall a, definitions.bv_unsigned a < TL -> st_mem s' a = st_mem s a) ->
        0 <= addr ->
        addr + 4 * Z.of_nat (List.length stmnts) <= TL ->
        _init_s_text stmnts addr s ->
                _init_s_text stmnts addr s'.
Proof.
        intros Hm. revert addr. induction stmnts as [| [ins] t IH]; intros addr H0 H1 H.
        - exact I.
        - cbn [List.length] in H1. destruct H as (Ht & Hi). split.
          + apply IH; [lia | lia | exact Ht].
          + pose proof (instr_mem_word ins addr s Hi) as Hw.
            assert (Hk : mem_kept TL (2 ^ 64) s s').
            { intros a Ha. apply Hm. pose proof (setup_bv_range a) as Hr.
              destruct (Z_lt_le_dec (definitions.bv_unsigned a) TL) as [E | E]; [exact E |].
              exfalso. apply Ha. split; [exact E | apply Hr]. }
            pose proof (mem_word_kept TL (2 ^ 64) addr _ s s' Hk H0
                    ltac:(unfold TL in *; lia) ltac:(unfold TL in *; lia) Hw) as Hw'.
            unfold mem_word in Hw'. unfold st_mem_read. rewrite Hw'.
            apply definitions.Z_to_bv_bv_unsigned.
Qed.

Lemma setup_src_kept sec addr s s' :
        (forall a, definitions.bv_unsigned a < TL -> st_mem s' a = st_mem s a) ->
        0 <= addr ->
        addr + _section_size sec <= TL ->
        exec_init_src_1 sec addr s ->
                exec_init_src_1 sec addr s'.
Proof.
        intros Hm H0 H1. destruct sec as [l | l]; cbn [exec_init_src_1 _section_size] in *.
        - apply setup_text_kept; [exact Hm | exact H0 | lia].
        - apply init_s_data_bytes; [lia | unfold TL in H1; lia |].
          intros a Ha. apply Hm. lia.
Qed.

Lemma setup_code_ok l s :
        E_precond e_static l ->
        setup_out l s ->
                code_ok s.
Proof.
        intros He Ho.
        destruct He as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & C0 & C1 & C2 & C3 & C4 & C5).
        assert (Hm : forall a, definitions.bv_unsigned a < TL -> st_mem s a = st_mem l a).
        { intros a Ha. apply Ho. unfold in_tl. apply andb_false_iff. left. apply Z.leb_gt. exact Ha. }
        unfold code_ok.
        refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
        all: apply (setup_src_kept _ _ l s Hm); [lia | vm_compute; congruence | assumption].
Qed.

(* The words of the code of tl_log_setup. *)
Definition setup_words (s : state) : Prop :=
        mem_word 0x11000 1049271 s /\ mem_word 0x11004 164499 s
        /\ mem_word 0x11008 1223715 s /\ mem_word 0x1100c 33608467 s
        /\ mem_word 0x11010 6467107 s /\ mem_word 0x11014 172803 s
        /\ mem_word 0x11018 1299 s /\ mem_word 0x1101c 1049491 s
        /\ mem_word 0x11020 141757539 s /\ mem_word 0x11024 134420579 s
        /\ mem_word 0x11028 2097939 s /\ mem_word 0x1102c 6463523 s
        /\ mem_word 0x11030 82103 s /\ mem_word 0x11034 32999 s
        /\ mem_word 0x11038 100998755 s /\ mem_word 0x1103c 1049911 s
        /\ mem_word 0x11040 328979 s /\ mem_word 0x11044 4523283 s
        /\ mem_word 0x11048 1050003 s /\ mem_word 0x1104c 1555 s
        /\ mem_word 0x11050 82103 s /\ mem_word 0x11054 268468455 s
        /\ mem_word 0x11058 1049363 s /\ mem_word 0x1105c 73735267 s
        /\ mem_word 0x11060 1049271 s /\ mem_word 0x11064 164499 s
        /\ mem_word 0x11068 4367107 s /\ mem_word 0x1106c 3347987 s
        /\ mem_word 0x11070 8783379 s /\ mem_word 0x11074 16942355 s
        /\ mem_word 0x11078 8390035 s /\ mem_word 0x1107c 82103 s
        /\ mem_word 0x11080 268468455 s /\ mem_word 0x11084 8389395 s
        /\ mem_word 0x11088 40179299 s /\ mem_word 0x1108c 1049271 s
        /\ mem_word 0x11090 164499 s /\ mem_word 0x11094 16950019 s
        /\ mem_word 0x11098 6464547 s /\ mem_word 0x1109c 21144323 s
        /\ mem_word 0x110a0 6465059 s /\ mem_word 0x110a4 1049363 s
        /\ mem_word 0x110a8 6463523 s /\ mem_word 0x110ac 1299 s
        /\ mem_word 0x110b0 8388719 s /\ mem_word 0x110b4 4293920019 s
        /\ mem_word 0x110b8 1049271 s /\ mem_word 0x110bc 164499 s
        /\ mem_word 0x110c0 29532931 s /\ mem_word 0x110c4 33755923 s
        /\ mem_word 0x110c8 25337987 s /\ mem_word 0x110cc 33591443 s
        /\ mem_word 0x110d0 33607827 s /\ mem_word 0x110d4 6348979 s
        /\ mem_word 0x110d8 32871 s.

Lemma setup_code_words s :
        code_ok s ->
                setup_words s.
Proof.
        intros (H & _).
        let l := eval vm_compute in (tl_log_setup_sec e_static) in
        change (tl_log_setup_sec e_static) with l in H.
        cbn [exec_init_src_1 _init_s_text] in H.
        repeat match goal with
                | H : _ /\ st_mem_read _ _ 4 = _ |- _ =>
                        let I := fresh "I" in destruct H as (H & I); instr_word I
                end.
        unfold setup_words. repeat match goal with |- _ /\ _ => split end; assumption.
Qed.

Lemma setup_sec_size :
        _section_size (tl_log_setup_sec e_static) = 220.
Proof.
        vm_compute. reflexivity.
Qed.

(* ========================================================================== *)
(* Regs                                                                       *)
(* ========================================================================== *)

Lemma setup_reg_eqm r v v' s :
        v mod 2 ^ 64 = v' mod 2 ^ 64 ->
        reg r v s ->
                reg r v' s.
Proof.
        unfold reg. intros E H. rewrite H. apply definitions.bv_eq.
        rewrite !definitions.Z_to_bv_unsigned. unfold definitions.bv_wrap, definitions.bv_modulus.
        change (2 ^ Z.of_N 64) with (2 ^ 64). exact E.
Qed.

Lemma setup_signed_reg r v s :
        reg r v s ->
        - 2 ^ 63 <= v < 2 ^ 63 ->
                _state_regs_to_signed_z s r = v.
Proof.
        unfold reg, _state_regs_to_signed_z, st_regs_read, _regs_read. intros H Hv. rewrite H.
        rewrite definitions.Z_to_bv_signed. apply definitions.bv_swrap_small.
        replace (definitions.bv_half_modulus 64) with (2 ^ 63) by reflexivity. lia.
Qed.

Lemma setup_reg_signed r s :
        reg r (_state_regs_to_signed_z s r) s
        /\ - 2 ^ 63 <= _state_regs_to_signed_z s r < 2 ^ 63.
Proof.
        unfold reg, _state_regs_to_signed_z, st_regs_read, _regs_read.
        set (b := T.register_lookup (T.R_bitvector_64 r) (st_regs s)).
        pose proof (definitions.bv_signed_in_range 64 b ltac:(discriminate)) as Hr.
        replace (definitions.bv_half_modulus 64) with (2 ^ 63) in Hr by reflexivity.
        split; [| exact Hr].
        apply definitions.bv_eq_signed. rewrite definitions.Z_to_bv_signed.
        symmetry. apply definitions.bv_swrap_small.
        replace (definitions.bv_half_modulus 64) with (2 ^ 63) by reflexivity. exact Hr.
Qed.

(* A word read by `lw`, small. *)
Lemma setup_sext (v : Z) :
        0 <= v < 2 ^ 31 ->
                (if v <? 2 ^ 31 then v else v - 2 ^ 32) = v.
Proof.
        intros H. destruct (Z.ltb_spec v (2 ^ 31)); lia.
Qed.

(* A word read by `lw`, then shifted to the high half. *)
Lemma setup_sext_hi (v : Z) :
        0 <= v < 2 ^ 32 ->
                ((if v <? 2 ^ 31 then v else v - 2 ^ 32) mod 2 ^ 64) * 2 ^ 32 mod 2 ^ 64
                        = (v * 2 ^ 32) mod 2 ^ 64.
Proof.
        intros H. rewrite Z.mul_mod_idemp_l by lia.
        destruct (Z.ltb_spec v (2 ^ 31)); [reflexivity |].
        replace ((v - 2 ^ 32) * 2 ^ 32) with (v * 2 ^ 32 + (-1) * 2 ^ 64) by ring.
        apply Z_mod_plus_full.
Qed.

Lemma setup_lor (x y k : Z) :
        0 <= k ->
        0 <= x < 2 ^ k ->
        0 <= y ->
                Z.lor x (y * 2 ^ k) = x + y * 2 ^ k.
Proof.
        intros Hk Hx Hy.
        assert (Hl : Z.land x (y * 2 ^ k) = 0).
        { rewrite <- Z.shiftl_mul_pow2 by lia.
          apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0.
          destruct (Z.lt_ge_cases i k).
          - rewrite Z.shiftl_spec_low by lia. apply andb_false_r.
          - destruct (Z.eq_dec x 0) as [-> | Hn]; [rewrite Z.bits_0; reflexivity |].
            rewrite (Z.bits_above_log2 x i); [reflexivity | lia |].
            pose proof (Z.log2_lt_pow2 x k ltac:(lia)). lia. }
        rewrite <- Z.lxor_lor by exact Hl. rewrite <- Z.add_nocarry_lxor by exact Hl. reflexivity.
Qed.

Lemma setup_ra_split (a : Z) :
        0 <= a < 2 ^ 64 ->
                Z.lor (a mod 2 ^ 32) (a / 2 ^ 32 * 2 ^ 32) = a.
Proof.
        intros H. rewrite setup_lor.
        - pose proof (Z.div_mod a (2 ^ 32) ltac:(lia)). lia.
        - lia.
        - apply Z.mod_pos_bound. lia.
        - apply Z.div_pos; lia.
Qed.

Lemma setup_ra_bounds (a : Z) :
        0 <= a < 2 ^ 64 ->
                0 <= a mod 2 ^ 32 < 2 ^ 32
                /\ 0 <= a / 2 ^ 32 < 2 ^ 32
                /\ 0 <= a mod 2 ^ 32 * 2 ^ 32 < 2 ^ 64
                /\ 0 <= a / 2 ^ 32 * 2 ^ 32 < 2 ^ 64.
Proof.
        intros H. pose proof (Z.mod_pos_bound a (2 ^ 32) ltac:(lia)).
        assert (0 <= a / 2 ^ 32 < 2 ^ 32).
        { split; [apply Z.div_pos; lia |]. apply Z.div_lt_upper_bound; lia. }
        lia.
Qed.

(* ========================================================================== *)
(* The conf, the kept regs, the memory outside the data                       *)
(* ========================================================================== *)

(* What holds in every state of a call. *)
Definition setup_base (l s : state) : Prop :=
        _pc_addr l = 0x11000
        /\ E_precond e_static l
        /\ conf_default s
        /\ abi_stepcond l s
        /\ setup_out l s.

Lemma setup_base_conf l s :
        setup_base l s ->
                conf_default s.
Proof.
        intros (_ & _ & H & _). exact H.
Qed.

Lemma setup_base_words l s :
        setup_base l s ->
                setup_words s.
Proof.
        intros (_ & He & _ & _ & Ho). exact (setup_code_words s (setup_code_ok l s He Ho)).
Qed.

Lemma setup_base_only L l s s' :
        forallb (fun r => negb (reg_in L r)) (abi_keep_regs ++ preserve_conf_regs) = true ->
        only L s s' ->
        setup_base l s ->
                setup_base l s'.
Proof.
        intros Hf Ho (H0 & H1 & H2 & H3 & H4).
        pose proof (abi_stepcond_only L s s' Hf Ho) as Ha.
        split; [exact H0 |]. split; [exact H1 |].
        split; [exact (conf_keep s s' (proj2 Ha) H2) |].
        split; [exact (abi_stepcond_trans _ _ _ H3 Ha) |].
        exact (setup_out_mem l s s' H4 (proj1 Ho)).
Qed.

Lemma setup_base_store L l s s' a v :
        forallb (fun r => negb (reg_in L r)) (abi_keep_regs ++ preserve_conf_regs) = true ->
        0x100000 <= a ->
        a + 4 <= 0x100030 ->
        only L (Build_state (st_regs s) (_mem_write (st_mem s) (definitions.Z_to_bv 64 a) 4 v)) s' ->
        setup_base l s ->
                setup_base l s'.
Proof.
        intros Hf Ha1 Ha2 Ho (H0 & H1 & H2 & H3 & H4).
        pose proof (abi_stepcond_only L _ s' Hf Ho) as Ha.
        split; [exact H0 |]. split; [exact H1 |].
        split; [exact (conf_keep _ s' (proj2 Ha) H2) |].
        split; [exact (abi_stepcond_trans _ _ _ H3 Ha) |].
        exact (setup_out_store l s s' a v Ha1 Ha2 H4 (proj1 Ho)).
Qed.

Lemma setup_elp_cond L s s' :
        forallb (fun r => negb (reg_in L r)) (abi_keep_regs ++ preserve_conf_regs_elp) = true ->
        only L s s' ->
        T.register_lookup (T.R_bitvector_1 T.elp) (st_regs s') = Values.mword_of_int 0 ->
        conf_default s ->
                abi_stepcond s s'.
Proof.
        intros Hf Ho He H2.
        rewrite forallb_app, andb_true_iff in Hf. destruct Hf as (Hk & Hc).
        assert (Hp : preserve_conf s s').
        { apply (preserve_conf_only_elp L s s' Hc Ho). rewrite He. symmetry.
          destruct H2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E & _). exact E. }
        split; [| exact Hp].
        rewrite forallb_forall in Hk.
        assert (Hr : forall r, In r abi_keep_regs ->
                T.register_lookup r (st_regs s') = T.register_lookup r (st_regs s)).
        { intros r Hin. apply (proj2 Ho). specialize (Hk r Hin).
          destruct (reg_in L r); [discriminate Hk | reflexivity]. }
        unfold abi_stepcond_preserve_regs, _state_regs_to_bv, st_regs_read, _regs_read.
        rewrite !Hr by (cbn; tauto). repeat split.
Qed.

Lemma setup_base_elp L l s s' :
        forallb (fun r => negb (reg_in L r)) (abi_keep_regs ++ preserve_conf_regs_elp) = true ->
        only L s s' ->
        T.register_lookup (T.R_bitvector_1 T.elp) (st_regs s') = Values.mword_of_int 0 ->
        setup_base l s ->
                setup_base l s'.
Proof.
        intros Hf Ho He (H0 & H1 & H2 & H3 & H4).
        pose proof (setup_elp_cond L s s' Hf Ho He H2) as Ha.
        split; [exact H0 |]. split; [exact H1 |].
        split; [exact (conf_keep s s' (proj2 Ha) H2) |].
        split; [exact (abi_stepcond_trans _ _ _ H3 Ha) |].
        exact (setup_out_mem l s s' H4 (proj1 Ho)).
Qed.

(* The return of a call of the file, with the frame of its writes. *)
Lemma setup_base_ret l s s' lo hi :
        0x100000 <= lo ->
        hi <= 0x100030 ->
        abi_stepcond s s' ->
        (forall a,
                (definitions.bv_unsigned a < lo \/ hi <= definitions.bv_unsigned a) ->
                st_mem s' a = st_mem s a) ->
        setup_base l s ->
                setup_base l s'.
Proof.
        intros H5 H6 Ha Hk (H0 & H1 & H2 & H3 & H4).
        split; [exact H0 |]. split; [exact H1 |].
        split; [exact (conf_keep s s' (proj2 Ha) H2) |].
        split; [exact (abi_stepcond_trans _ _ _ H3 Ha) |].
        exact (setup_out_keep l s s' lo hi H5 H6 Hk H4).
Qed.

Lemma setup_precond l s :
        setup_base l s ->
                abi_precond s.
Proof.
        intros (_ & (Hp & _) & _ & ((H2 & _) & _) & _).
        unfold abi_precond, abi_sp, _state_regs_to_z in *.
        unfold _state_regs_to_bv in H2. rewrite <- H2. exact Hp.
Qed.

Lemma setup_ra_even l :
        E_precond e_static l ->
                abi_ra l mod 2 = 0.
Proof.
        intros (_ & _ & H & _). exact H.
Qed.

(* The clock. *)
Definition setup_tk : list T.register :=
        T.R_bitvector_64 T.mcycle :: T.R_bitvector_64 T.mtime :: nil.

Lemma setup_tk_trans l s s' :
        only setup_tk l s ->
        only setup_tk s s' ->
                only setup_tk l s'.
Proof.
        intros (H1 & H2) (H3 & H4). split; [congruence |].
        intros r Hr. rewrite (H4 r Hr). exact (H2 r Hr).
Qed.

Lemma setup_tk_lab l s :
        only setup_tk l s ->
                lab_eq l s.
Proof.
        intros H. pose proof (abi_stepcond_only setup_tk l s eq_refl H) as Ha.
        split; [exact Ha |]. split; [exact (abi_stepcond_sym _ _ Ha) |].
        split; [exact (proj1 H) |].
        unfold abi_ra, abi_arg0, abi_arg1, abi_a0, abi_a1, abi_signed_arg2, abi_signed_a2,
                _state_regs_to_z, _state_regs_to_signed_z, st_regs_read, _regs_read.
        rewrite !(proj2 H) by reflexivity. repeat split.
Qed.

(* ========================================================================== *)
(* The spec: outside a call                                                   *)
(* ========================================================================== *)

(* The status at the label and the state of the spec. *)
Lemma setup_stat_cases l fs0 fl sg :
        G l fs0 fl sg ->
                (L.st_setup sg = None /\ setup_stat l = 0)
                \/ (L.st_setup sg = Some true /\ setup_stat l = 1)
                \/ (L.st_setup sg = Some false /\ setup_stat l = 2).
Proof.
        intros (_ & HG). unfold setup_stat. change (mw (st_mem l) 0x100000) with (w l 0).
        revert HG. destruct (L.st_setup sg) as [[|] |]; intros HG.
        - right. left. split; [reflexivity | exact (proj1 HG)].
        - right. right. split; [reflexivity | exact (proj1 HG)].
        - left. split; [reflexivity | exact (proj1 HG)].
Qed.

(* Before the setup: the file is clean, the marks are those of the spec. *)
Lemma setup_G_none l fs0 fl sg :
        G l fs0 fl sg ->
        L.st_setup sg = None ->
                sbnd sg
                /\ setup_z57 (st_mem l)
                /\ fs0 = None
                /\ all_clean fl
                /\ fmarks fl (L.st_dur_lo sg) (L.st_dur_hi sg)
                /\ fring fl sg (L.st_dur_lo sg) (L.st_dur_hi sg)
                /\ L.log_nxt sg = L.st_dur_hi sg
                /\ L.st_truncate_offset sg = L.st_dur_lo sg.
Proof.
        intros (Hs & HG) E. rewrite E in HG.
        destruct HG as (_ & H5 & H6 & H7 & Hf & Hc & Hm & Hr & Hn & Ht).
        split; [exact Hs |]. split; [split; [exact H5 | split; [exact H6 | exact H7]] |].
        repeat (split; [assumption |]). exact Ht.
Qed.

Lemma setup_sel fl lo hi :
        fmarks fl lo hi ->
                fbyte fl 0 = 0 \/ fbyte fl 0 = 1.
Proof.
        intros (H & _). exact H.
Qed.

Lemma setup_lbyte sg sg' o :
        L.st_log sg' = L.st_log sg ->
                lbyte sg' o = lbyte sg o.
Proof.
        intros E. unfold lbyte, L.log_nxt. rewrite E. reflexivity.
Qed.

Lemma setup_fring fl sg sg' lo hi :
        L.st_log sg' = L.st_log sg ->
        fring fl sg lo hi ->
                fring fl sg' lo hi.
Proof.
        intros E H o Ho. rewrite (setup_lbyte sg sg' o E). exact (H o Ho).
Qed.

(* `G` reads the fields of the spec and the bytes 0 to 23 of the data. *)
Lemma setup_G_same s s' fs fl sg sg' :
        L.st_setup sg' = L.st_setup sg ->
        L.st_log sg' = L.st_log sg ->
        L.st_truncate_offset sg' = L.st_truncate_offset sg ->
        L.st_dur_lo sg' = L.st_dur_lo sg ->
        L.st_dur_hi sg' = L.st_dur_hi sg ->
        (forall a, 0x100000 <= a < 0x100018 -> mb (st_mem s') a = mb (st_mem s) a) ->
        G s fs fl sg ->
                G s' fs fl sg'.
Proof.
        intros E1 E2 E3 E4 E5 Hm (Hs & HG).
        assert (Hn : L.log_nxt sg' = L.log_nxt sg) by (unfold L.log_nxt; rewrite E2; reflexivity).
        assert (Hw : forall k, 0 <= k <= 20 -> w s' k = w s k).
        { intros k Hk. unfold w, mw, TL. rewrite !Hm by lia. reflexivity. }
        split.
        - unfold sbnd in *. rewrite E3, E4, E5, Hn. exact Hs.
        - rewrite E1. revert HG. destruct (L.st_setup sg) as [[|] |] eqn:E; intros HG.
          + destruct HG as (H0 & H4 & H8 & H12 & H16 & H20 & Hf & Hfm & Hfr & Hhi).
            rewrite !Hw by lia. rewrite E3, E4, E5, Hn.
            split; [exact H0 |]. split; [exact H4 |]. split; [exact H8 |]. split; [exact H12 |].
            split; [exact H16 |]. split; [exact H20 |]. split; [exact Hf |]. split; [exact Hfm |].
            split; [exact (setup_fring _ _ _ _ _ E2 Hfr) |].
            intros o Ho. rewrite (setup_lbyte sg sg' o E2). exact (Hhi o Ho).
          + destruct HG as (H0 & Hr). split; [rewrite Hw by lia; exact H0 |].
            intros l' Hl'. destruct (Hr l' Hl') as (lo & hi & Hfm & Hfr & Hd).
            exists lo, hi. split; [exact Hfm |]. split; [exact (setup_fring _ _ _ _ _ E2 Hfr) |].
            rewrite E3, E4, E5, Hn. destruct Hd as [Hd | (_ & Hd)]; [left; exact Hd |].
            right. split; [left; exact E1 | exact Hd].
          + destruct HG as (H0 & H5 & H6 & H7 & Hf & Hc & Hfm & Hfr & Hnx & Ht).
            unfold TL in *. rewrite Hw by lia. rewrite !Hm by lia. rewrite E3, E4, E5, Hn.
            split; [exact H0 |]. split; [exact H5 |]. split; [exact H6 |]. split; [exact H7 |].
            split; [exact Hf |]. split; [exact Hc |]. split; [exact Hfm |].
            split; [exact (setup_fring _ _ _ _ _ E2 Hfr) |]. split; [exact Hnx | exact Ht].
Qed.

(* A reset of a clean file recovers the marks of the spec. *)
Lemma setup_rec_none fl sg sg' :
        all_clean fl ->
        fmarks fl (L.st_dur_lo sg) (L.st_dur_hi sg) ->
        fring fl sg (L.st_dur_lo sg) (L.st_dur_hi sg) ->
        L.st_log sg' = L.st_log sg ->
        L.st_dur_lo sg' = L.st_dur_lo sg ->
        L.st_dur_hi sg' = L.st_dur_hi sg ->
                rec_ok fl sg'.
Proof.
        intros Hc Hm Hr E2 E4 E5 l' Hl'. rewrite (reset_id fl l' Hc Hl').
        exists (L.st_dur_lo sg), (L.st_dur_hi sg).
        split; [exact Hm |]. split; [exact (setup_fring _ _ _ _ _ E2 Hr) |].
        left. split; symmetry; assumption.
Qed.

Lemma setup_clean fl o :
        all_clean fl ->
                fclean fl o.
Proof.
        intros H. unfold fclean, FT.log_find.
        destruct (find (fun le => Z.eqb o (FT.le_offset le)) fl) as [le |] eqn:E; [| reflexivity].
        apply find_some in E. exact (H le (proj1 E)).
Qed.

(* ========================================================================== *)
(* The spec: the return                                                       *)
(* ========================================================================== *)

(* What the return of the call gives: the result `r` of the spec, the data
        related to the spec state after the return, the saved return address. *)
Definition setup_fin (l : state) (sg : L.state) (s : state) (fs : option bool) (fl : FT.log) (r : Z) : Prop :=
        L.log_op_setup (hid Osetup sg) r (ret_abs Osetup sg r)
        /\ G s fs fl (ret_abs Osetup sg r)
        /\ setup_sv l (st_mem s).

Lemma setup_fin_mem l sg s s' fs fl r :
        st_mem s' = st_mem s ->
        setup_fin l sg s fs fl r ->
                setup_fin l sg s' fs fl r.
Proof.
        intros Hm (H1 & H2 & H3). split; [exact H1 |].
        split; [exact (G_tl s s' fs fl _ H2 (tl_same_mem s s' Hm)) |].
        rewrite Hm. exact H3.
Qed.

Lemma setup_fin_r l sg s fs fl r :
        setup_fin l sg s fs fl r ->
                r = 0 \/ r = -1.
Proof.
        intros (H & _). unfold L.log_op_setup in H. cbv zeta in H.
        destruct H as [(_ & H & _) | [(_ & H & _) | [(_ & H & _) | (_ & H & _)]]];
                [left | right | right | left]; exact H.
Qed.

Lemma setup_op_cases sg r :
        (L.st_setup sg = None /\ r = 0)
        \/ (L.st_setup sg = None /\ r = -1)
        \/ (L.st_setup sg = Some false /\ r = -1)
        \/ (L.st_setup sg = Some true /\ r = 0) ->
                L.log_op_setup (hid Osetup sg) r (ret_abs Osetup sg r).
Proof.
        intros H. unfold L.log_op_setup. cbv zeta.
        change (L.st_setup (hid Osetup sg)) with (L.st_setup sg).
        change (L.st_setup (ret_abs Osetup sg r)) with (if Z.eqb r 0 then Some true else Some false).
        destruct H as [(E & ->) | [(E & ->) | [(E & ->) | (E & ->)]]]; rewrite E; cbn [Z.eqb];
                [left | right; left | right; right; left | right; right; right]; repeat split.
Qed.

(* Setup done before: 0. *)
Lemma setup_fin_T l sg s fs fl :
        G l fs fl sg ->
        L.st_setup sg = Some true ->
        setup_lo24 l (st_mem s) ->
        setup_sv l (st_mem s) ->
                setup_fin l sg s fs fl 0.
Proof.
        intros HG E Hlo Hsv. split; [| split; [| exact Hsv]].
        - apply setup_op_cases. right. right. right. split; [exact E | reflexivity].
        - apply (setup_G_same l s fs fl sg); try reflexivity.
          + rewrite E. reflexivity.
          + intros a Ha. exact (Hlo a Ha).
          + exact HG.
Qed.

(* Setup failed before: -1. *)
Lemma setup_fin_F l sg s fs fl :
        G l fs fl sg ->
        L.st_setup sg = Some false ->
        setup_lo24 l (st_mem s) ->
        setup_sv l (st_mem s) ->
                setup_fin l sg s fs fl (-1).
Proof.
        intros HG E Hlo Hsv. split; [| split; [| exact Hsv]].
        - apply setup_op_cases. right. right. left. split; [exact E | reflexivity].
        - apply (setup_G_same l s fs fl sg); try reflexivity.
          + rewrite E. reflexivity.
          + intros a Ha. exact (Hlo a Ha).
          + exact HG.
Qed.

(* The setup of the file or a read failed: -1, the status 2. *)
Lemma setup_fin_N l sg s fs0 fs fl :
        G l fs0 fl sg ->
        L.st_setup sg = None ->
        mw (st_mem s) 0x100000 = 2 ->
        setup_sv l (st_mem s) ->
                setup_fin l sg s fs fl (-1).
Proof.
        intros HG E H0 Hsv.
        destruct (setup_G_none l fs0 fl sg HG E) as (Hs & _ & _ & Hc & Hfm & Hfr & _).
        split; [| split; [| exact Hsv]].
        - apply setup_op_cases. right. left. split; [exact E | reflexivity].
        - split; [exact Hs |].
          change (L.st_setup (ret_abs Osetup sg (-1))) with (Some false). cbv beta iota.
          split; [exact H0 |].
          exact (setup_rec_none fl sg (ret_abs Osetup sg (-1)) Hc Hfm Hfr eq_refl eq_refl eq_refl).
Qed.

(* The setup done: 0, the status 1, the marks read from the file. *)
Lemma setup_fin_ok l sg s fs0 fl :
        G l fs0 fl sg ->
        L.st_setup sg = None ->
        mw (st_mem s) 0x100000 = 1 ->
        mb (st_mem s) 0x100004 = fbyte fl 0 ->
        setup_z57 (st_mem s) ->
        mw (st_mem s) 0x100008 = L.st_dur_lo sg ->
        mw (st_mem s) 0x10000c = L.st_dur_hi sg ->
        mw (st_mem s) 0x100010 = L.st_dur_lo sg ->
        mw (st_mem s) 0x100014 = L.st_dur_hi sg ->
        setup_sv l (st_mem s) ->
                setup_fin l sg s (Some true) fl 0.
Proof.
        intros HG E H0 H4 (Z5 & Z6 & Z7) H8 H12 H16 H20 Hsv.
        destruct (setup_G_none l fs0 fl sg HG E) as (Hs & _ & _ & Hc & Hfm & Hfr & Hn & Ht).
        split; [| split; [| exact Hsv]].
        - apply setup_op_cases. left. split; [exact E | reflexivity].
        - split; [exact Hs |].
          change (L.st_setup (ret_abs Osetup sg 0)) with (Some true). cbv beta iota.
          assert (H4' : w s 4 = fbyte fl 0).
          { unfold w, mw, TL. change (0x100000 + 4) with 0x100004.
            change (0x100004 + 1) with 0x100005. change (0x100004 + 2) with 0x100006.
            change (0x100004 + 3) with 0x100007. rewrite H4, Z5, Z6, Z7. ring. }
          assert (H8' : w s 8 = L.st_truncate_offset sg) by (rewrite Ht; exact H8).
          assert (H12' : w s 12 = L.log_nxt sg) by (rewrite Hn; exact H12).
          split; [exact H0 |]. split; [exact H4' |]. split; [exact H8' |]. split; [exact H12' |].
          split; [exact H16 |]. split; [exact H20 |]. split; [reflexivity |].
          split; [exact Hfm |]. split; [exact Hfr |].
          intros o Ho. exfalso. revert Ho.
          change (L.st_dur_hi sg <= o < L.log_nxt sg -> False). lia.
Qed.

Lemma setup_op_eq x r sg1 sg2 :
        L.st_setup sg2 = L.st_setup sg1 ->
        L.log_op_setup x r sg1 ->
                L.log_op_setup x r sg2.
Proof.
        intros E. unfold L.log_op_setup. rewrite E. exact (fun H => H).
Qed.

(* The return of the call, by `ret`. *)
Lemma setup_ret l sg s s' fs fl r :
        setup_base l s ->
        setup_fin l sg s fs fl r ->
        reg T.x10 r s ->
        only (step_regs_elp (T.R_bitvector_64 T.PC)) s s' ->
        T.register_lookup (T.R_bitvector_1 T.elp) (st_regs s') = Values.mword_of_int 0 ->
        reg T.PC (abi_ra l) s' ->
                RET Osetup l sg s s' fs fl.
Proof.
        intros Hb Hf Hx Hl He Hpc.
        pose proof (setup_fin_r l sg s fs fl r Hf) as Hr.
        destruct Hf as (Hop & HG & _).
        destruct Hb as (Hl0 & He0 & Hc & Ha & Ho).
        assert (Hx' : reg T.x10 r s') by (eapply reg_only; [exact Hl | exact Hx | reflexivity]).
        assert (Hres : abi_signed_res0 s' = r).
        { unfold abi_signed_res0, abi_signed_a0. apply setup_signed_reg; [exact Hx' | lia]. }
        assert (Hm : st_mem s' = st_mem s) by exact (proj1 Hl).
        assert (E1 : L.st_setup (ret_state Osetup sg l s') = L.st_setup (ret_abs Osetup sg r)).
        { unfold ret_state. cbn [L.st_setup]. rewrite Hres. reflexivity. }
        apply ret_intro.
        - exact Hl0.
        - exact He0.
        - exact (abi_stepcond_trans _ _ _ Ha (setup_elp_cond (step_regs_elp (T.R_bitvector_64 T.PC)) s s' eq_refl Hl He Hc)).
        - cbn [mem_frame]. intros a Ha'. rewrite Hm. exact (Ho a Ha').
        - exact (reg_pc _ _ Hpc (abi_range T.x1 l)).
        - cbn [ret_op]. change (abi_signed_res0 (zr Osetup l s')) with (abi_signed_res0 s').
          rewrite Hres. exact (setup_op_eq _ _ _ _ E1 Hop).
        - apply (setup_G_same s s' fs fl (ret_abs Osetup sg r)).
          + exact E1.
          + reflexivity.
          + reflexivity.
          + reflexivity.
          + reflexivity.
          + intros a _. rewrite Hm. reflexivity.
          + exact HG.
Qed.

(* ========================================================================== *)
(* The points of a call                                                       *)
(* ========================================================================== *)

(* The setup of the file in progress: the status 2. *)
Definition setup_n0 (l : state) (sg : L.state) (m : memory) : Prop :=
        L.st_setup sg = None
        /\ mw m 0x100000 = 2
        /\ setup_z57 m
        /\ setup_sv l m.

(* The selector read. *)
Definition setup_n1 (l : state) (sg : L.state) (fl : FT.log) (m : memory) (fs : option bool) : Prop :=
        mb m 0x100004 = fbyte fl 0
        /\ fs = Some true
        /\ setup_n0 l sg m.

(* The marks read. *)
Definition setup_n2 (l : state) (sg : L.state) (fl : FT.log) (m : memory) (fs : option bool) : Prop :=
        mw m 0x100010 = L.st_dur_lo sg
        /\ mw m 0x100014 = L.st_dur_hi sg
        /\ setup_n1 l sg fl m fs.

(* The instructions 0 to 54, then the calls of the file: 55 tl_file_setup,
        56 the read of sel, 57 the read of the marks. *)
Definition setup_pc (i : nat) : Z :=
        if (i <? 55)%nat then 0x11000 + 4 * Z.of_nat i
        else if (i =? 55)%nat then 0x14000
        else 0x14100.

(* The facts at a point, in a call from `l` with the spec `sg` and the file
        `fs0`, `fl` at the label. *)
Definition setup_pt (l : state) (sg : L.state) (fs0 : option bool) (fl : FT.log)
                (i : nat) (s : state) (fs : option bool) : Prop :=
        match i with
                | 0%nat => only setup_tk l s /\ fs = fs0
                | 1%nat | 2%nat =>
                        reg T.x5 0x100000 s /\ reg T.x1 (abi_ra l) s
                        /\ st_mem s = st_mem l /\ fs = fs0
                | 3%nat =>
                        reg T.x5 0x100000 s /\ reg T.x1 (abi_ra l) s
                        /\ setup_lo24 l (st_mem s) /\ mw (st_mem s) 0x100018 = abi_ra l mod 2 ^ 32
                        /\ fs = fs0
                | 4%nat =>
                        reg T.x5 0x100000 s /\ reg T.x6 (abi_ra l / 2 ^ 32) s
                        /\ setup_lo24 l (st_mem s) /\ mw (st_mem s) 0x100018 = abi_ra l mod 2 ^ 32
                        /\ fs = fs0
                | 5%nat =>
                        reg T.x5 0x100000 s
                        /\ setup_lo24 l (st_mem s) /\ setup_sv l (st_mem s) /\ fs = fs0
                | 6%nat =>
                        reg T.x5 0x100000 s /\ reg T.x6 (setup_stat l) s
                        /\ setup_lo24 l (st_mem s) /\ setup_sv l (st_mem s) /\ fs = fs0
                | 7%nat =>
                        reg T.x5 0x100000 s /\ reg T.x6 (setup_stat l) s /\ reg T.x10 0 s
                        /\ setup_lo24 l (st_mem s) /\ setup_sv l (st_mem s) /\ fs = fs0
                | 8%nat =>
                        reg T.x5 0x100000 s /\ reg T.x6 (setup_stat l) s /\ reg T.x10 0 s
                        /\ reg T.x7 1 s
                        /\ setup_lo24 l (st_mem s) /\ setup_sv l (st_mem s) /\ fs = fs0
                | 9%nat =>
                        reg T.x5 0x100000 s /\ reg T.x6 (setup_stat l) s /\ setup_stat l <> 1
                        /\ setup_lo24 l (st_mem s) /\ setup_sv l (st_mem s) /\ fs = fs0
                | 10%nat =>
                        reg T.x5 0x100000 s /\ L.st_setup sg = None
                        /\ setup_lo24 l (st_mem s) /\ setup_sv l (st_mem s) /\ fs = fs0
                | 11%nat =>
                        reg T.x5 0x100000 s /\ reg T.x6 2 s /\ L.st_setup sg = None
                        /\ setup_lo24 l (st_mem s) /\ setup_sv l (st_mem s) /\ fs = fs0
                | 12%nat => setup_n0 l sg (st_mem s) /\ fs = fs0
                | 13%nat => reg T.x1 0x14000 s /\ setup_n0 l sg (st_mem s) /\ fs = fs0
                | 55%nat => reg T.x1 0x11038 s /\ setup_n0 l sg (st_mem s) /\ fs = fs0
                | 14%nat =>
                        exists r, reg T.x10 r s /\ ((r = 0 /\ fs = Some true) \/ r = -1)
                        /\ setup_n0 l sg (st_mem s)
                | 15%nat => fs = Some true /\ setup_n0 l sg (st_mem s)
                | 16%nat | 17%nat =>
                        reg T.x10 0x100000 s /\ fs = Some true /\ setup_n0 l sg (st_mem s)
                | 18%nat =>
                        reg T.x10 0x100004 s /\ fs = Some true /\ setup_n0 l sg (st_mem s)
                | 19%nat =>
                        reg T.x10 0x100004 s /\ reg T.x11 1 s
                        /\ fs = Some true /\ setup_n0 l sg (st_mem s)
                | 20%nat =>
                        reg T.x10 0x100004 s /\ reg T.x11 1 s /\ reg T.x12 0 s
                        /\ fs = Some true /\ setup_n0 l sg (st_mem s)
                | 21%nat =>
                        reg T.x10 0x100004 s /\ reg T.x11 1 s /\ reg T.x12 0 s /\ reg T.x1 0x14000 s
                        /\ fs = Some true /\ setup_n0 l sg (st_mem s)
                | 56%nat =>
                        reg T.x10 0x100004 s /\ reg T.x11 1 s /\ reg T.x12 0 s /\ reg T.x1 0x11058 s
                        /\ fs = Some true /\ setup_n0 l sg (st_mem s)
                | 22%nat =>
                        exists r, reg T.x10 r s
                        /\ ((r = 1 /\ mb (st_mem s) 0x100004 = fbyte fl 0) \/ r = -1)
                        /\ fs = Some true /\ setup_n0 l sg (st_mem s)
                | 23%nat =>
                        exists r, reg T.x10 r s
                        /\ ((r = 1 /\ mb (st_mem s) 0x100004 = fbyte fl 0) \/ r = -1)
                        /\ reg T.x6 1 s /\ fs = Some true /\ setup_n0 l sg (st_mem s)
                | 24%nat => setup_n1 l sg fl (st_mem s) fs
                | 25%nat | 26%nat => reg T.x5 0x100000 s /\ setup_n1 l sg fl (st_mem s) fs
                | 27%nat =>
                        reg T.x5 0x100000 s /\ reg T.x6 (fbyte fl 0) s
                        /\ setup_n1 l sg fl (st_mem s) fs
                | 28%nat =>
                        reg T.x5 0x100000 s /\ reg T.x12 (fbyte fl 0 * 2 ^ 3) s
                        /\ setup_n1 l sg fl (st_mem s) fs
                | 29%nat =>
                        reg T.x5 0x100000 s /\ reg T.x12 (fbyte fl 0 * 2 ^ 3 + 8) s
                        /\ setup_n1 l sg fl (st_mem s) fs
                | 30%nat =>
                        reg T.x10 0x100010 s /\ reg T.x12 (fbyte fl 0 * 2 ^ 3 + 8) s
                        /\ setup_n1 l sg fl (st_mem s) fs
                | 31%nat =>
                        reg T.x10 0x100010 s /\ reg T.x11 8 s /\ reg T.x12 (fbyte fl 0 * 2 ^ 3 + 8) s
                        /\ setup_n1 l sg fl (st_mem s) fs
                | 32%nat =>
                        reg T.x10 0x100010 s /\ reg T.x11 8 s /\ reg T.x12 (fbyte fl 0 * 2 ^ 3 + 8) s
                        /\ reg T.x1 0x14000 s /\ setup_n1 l sg fl (st_mem s) fs
                | 57%nat =>
                        reg T.x10 0x100010 s /\ reg T.x11 8 s /\ reg T.x12 (fbyte fl 0 * 2 ^ 3 + 8) s
                        /\ reg T.x1 0x11084 s /\ setup_n1 l sg fl (st_mem s) fs
                | 33%nat =>
                        exists r, reg T.x10 r s
                        /\ ((r = 8 /\ mw (st_mem s) 0x100010 = L.st_dur_lo sg
                                /\ mw (st_mem s) 0x100014 = L.st_dur_hi sg)
                            \/ (-1 <= r < 8))
                        /\ setup_n1 l sg fl (st_mem s) fs
                | 34%nat =>
                        exists r, reg T.x10 r s
                        /\ ((r = 8 /\ mw (st_mem s) 0x100010 = L.st_dur_lo sg
                                /\ mw (st_mem s) 0x100014 = L.st_dur_hi sg)
                            \/ (-1 <= r < 8))
                        /\ reg T.x6 8 s /\ setup_n1 l sg fl (st_mem s) fs
                | 35%nat => setup_n2 l sg fl (st_mem s) fs
                | 36%nat | 37%nat => reg T.x5 0x100000 s /\ setup_n2 l sg fl (st_mem s) fs
                | 38%nat =>
                        reg T.x5 0x100000 s /\ reg T.x6 (L.st_dur_lo sg) s
                        /\ setup_n2 l sg fl (st_mem s) fs
                | 39%nat =>
                        reg T.x5 0x100000 s /\ mw (st_mem s) 0x100008 = L.st_dur_lo sg
                        /\ setup_n2 l sg fl (st_mem s) fs
                | 40%nat =>
                        reg T.x5 0x100000 s /\ reg T.x6 (L.st_dur_hi sg) s
                        /\ mw (st_mem s) 0x100008 = L.st_dur_lo sg
                        /\ setup_n2 l sg fl (st_mem s) fs
                | 41%nat =>
                        reg T.x5 0x100000 s
                        /\ mw (st_mem s) 0x100008 = L.st_dur_lo sg
                        /\ mw (st_mem s) 0x10000c = L.st_dur_hi sg
                        /\ setup_n2 l sg fl (st_mem s) fs
                | 42%nat =>
                        reg T.x5 0x100000 s /\ reg T.x6 1 s
                        /\ mw (st_mem s) 0x100008 = L.st_dur_lo sg
                        /\ mw (st_mem s) 0x10000c = L.st_dur_hi sg
                        /\ setup_n2 l sg fl (st_mem s) fs
                | 43%nat => setup_fin l sg s fs fl 0
                | 44%nat => reg T.x10 0 s /\ setup_fin l sg s fs fl 0
                | 45%nat => setup_fin l sg s fs fl (-1)
                | 46%nat => exists r, reg T.x10 r s /\ setup_fin l sg s fs fl r
                | 47%nat | 48%nat =>
                        exists r, reg T.x10 r s /\ setup_fin l sg s fs fl r
                        /\ reg T.x5 0x100000 s
                | 49%nat =>
                        exists r, reg T.x10 r s /\ setup_fin l sg s fs fl r
                        /\ reg T.x5 0x100000 s
                        /\ reg T.x6 ((if abi_ra l / 2 ^ 32 <? 2 ^ 31 then abi_ra l / 2 ^ 32
                                else abi_ra l / 2 ^ 32 - 2 ^ 32) mod 2 ^ 64) s
                | 50%nat =>
                        exists r, reg T.x10 r s /\ setup_fin l sg s fs fl r
                        /\ reg T.x5 0x100000 s /\ reg T.x6 (abi_ra l / 2 ^ 32 * 2 ^ 32) s
                | 51%nat =>
                        exists r, reg T.x10 r s /\ setup_fin l sg s fs fl r
                        /\ reg T.x1 ((if abi_ra l mod 2 ^ 32 <? 2 ^ 31 then abi_ra l mod 2 ^ 32
                                else abi_ra l mod 2 ^ 32 - 2 ^ 32) mod 2 ^ 64) s
                        /\ reg T.x6 (abi_ra l / 2 ^ 32 * 2 ^ 32) s
                | 52%nat =>
                        exists r, reg T.x10 r s /\ setup_fin l sg s fs fl r
                        /\ reg T.x1 (abi_ra l mod 2 ^ 32 * 2 ^ 32) s
                        /\ reg T.x6 (abi_ra l / 2 ^ 32 * 2 ^ 32) s
                | 53%nat =>
                        exists r, reg T.x10 r s /\ setup_fin l sg s fs fl r
                        /\ reg T.x1 (abi_ra l mod 2 ^ 32) s
                        /\ reg T.x6 (abi_ra l / 2 ^ 32 * 2 ^ 32) s
                | 54%nat =>
                        exists r, reg T.x10 r s /\ setup_fin l sg s fs fl r
                        /\ reg T.x1 (abi_ra l) s
                | _ => False
                end.

Lemma setup_pt_le l sg fs0 fl i s fs :
        setup_pt l sg fs0 fl i s fs ->
                (i <= 57)%nat.
Proof.
        intros H. do 58 (destruct i as [| i]; [lia |]). destruct H.
Qed.

(* The instructions left, at most: the return address of a call of the file
        stands for it. *)
Definition setup_M (s : state) : nat :=
        match fop_at s with
                | Some _ => Z.to_nat (0x11102 - abi_ra s)
                | None => Z.to_nat (0x11100 - _pc_addr s)
                end.

Lemma setup_fop_code s p :
        reg T.PC p s ->
        0x11000 <= p < 0x110dc ->
                fop_at s = None.
Proof.
        intros Hpc Hp. pose proof (reg_pc p s Hpc ltac:(lia)) as E.
        unfold fop_at. cbv zeta. rewrite E.
        destruct (Z.eqb_spec p 0x14000); [lia |].
        destruct (Z.eqb_spec p 0x14100); [lia |].
        destruct (Z.eqb_spec p 0x14200); [lia |].
        destruct (Z.eqb_spec p 0x14300); [lia |].
        reflexivity.
Qed.

Lemma setup_M_code s p :
        reg T.PC p s ->
        0x11000 <= p < 0x110dc ->
                setup_M s = Z.to_nat (0x11100 - p).
Proof.
        intros Hpc Hp. unfold setup_M. rewrite (setup_fop_code s p Hpc Hp).
        rewrite (reg_pc p s Hpc ltac:(lia)). reflexivity.
Qed.

Lemma setup_M_file s p a :
        reg T.PC p s ->
        (p = 0x14000 \/ p = 0x14100) ->
        reg T.x1 a s ->
        0 <= a < 2 ^ 64 ->
                setup_M s = Z.to_nat (0x11102 - a).
Proof.
        intros Hpc Hp Hra Ha. pose proof (reg_pc p s Hpc ltac:(lia)) as E.
        pose proof (reg_abi T.x1 a s Hra Ha) as Ea.
        unfold setup_M, fop_at. cbv zeta. rewrite E. unfold abi_ra. rewrite Ea.
        destruct Hp as [-> | ->]; reflexivity.
Qed.

Lemma setup_M_tick s s' :
        only setup_tk s s' ->
                setup_M s' = setup_M s.
Proof.
        intros H. unfold setup_M, fop_at, abi_ra, _pc_addr, _state_regs_to_z, st_regs_read, _regs_read.
        rewrite !(proj2 H) by reflexivity. reflexivity.
Qed.

(* `setup_M s' < setup_M s` from the PC (and at a file label the return
        address) of both. *)
Ltac setup_m :=
        repeat match goal with
                | H : reg T.PC ?p ?x |- context [setup_M ?x] =>
                        rewrite (setup_M_code x p H) by lia
                | H : reg T.PC ?p ?x, Ha : reg T.x1 ?a ?x |- context [setup_M ?x] =>
                        rewrite (setup_M_file x p a H ltac:(lia) Ha ltac:(lia))
                end;
        lia.

(* The facts of a point after a step: what the step wrote is already stated,
        the rest is kept. `Hl : only _ s s'`. *)
Ltac setup_keep Hl :=
        let Hm := fresh "Hm" in
        pose proof (proj1 Hl) as Hm;
        repeat match goal with
                | H : _ /\ _ |- _ => destruct H
                end;
        repeat match goal with
                | |- _ /\ _ => split
                end;
        try rewrite Hm;
        first
                [ assumption
                | (eapply reg_only; [exact Hl | eassumption | reflexivity])
                | (eapply setup_fin_mem; [exact Hm | eassumption])
                | (eapply setup_tk_trans; [eassumption | exact Hl])
                | lia ].

(* The conclusion of a step from a point. *)
Definition setup_next (l : state) (sg : L.state) (fs0 : option bool) (fl : FT.log)
                (s s' : state) (fs : option bool) : Prop :=
        (exists i,
                setup_base l s'
                /\ reg T.PC (setup_pc i) s'
                /\ setup_pt l sg fs0 fl i s' fs
                /\ (setup_M s' < setup_M s)%nat)
        \/ RET Osetup l sg s s' fs fl.

Ltac setup_conf :=
        lazymatch goal with
                | Hb : setup_base _ ?s |- conf_default ?s => exact (setup_base_conf _ _ Hb)
                end.

Ltac setup_word :=
        lazymatch goal with
                | Hb : setup_base _ ?s |- mem_word _ _ ?s =>
                        let W := fresh "W" in
                        pose proof (setup_base_words _ _ Hb) as W; unfold setup_words in W;
                        repeat match type of W with
                                | _ /\ _ => let W1 := fresh "W" in destruct W as (W1 & W)
                                end;
                        assumption
                end.


(* A step to the point `i` that writes regs: the facts of the point
        are left. *)
Ltac setup_to i Ho Hl Hpc' :=
        eexists; split; [exact Ho |]; left; exists i;
        split; [refine (setup_base_only _ _ _ _ _ Hl _); [reflexivity | eassumption] |];
        split; [exact Hpc' |];
        split; [cbn [setup_pt] | setup_m].

Ltac setup_go i Ho Hl Hpc' := setup_to i Ho Hl Hpc'; setup_keep Hl.

(* A step that stores a word. *)
Ltac setup_st i Ho Hl Hpc' Hb :=
        eexists; split; [exact Ho |]; left; exists i;
        split; [refine (setup_base_store _ _ _ _ _ _ _ _ _ Hl Hb); first [reflexivity | lia] |];
        split; [exact Hpc' |];
        split; [cbn [setup_pt] | setup_m].

(* A step by `jalr`. *)
Ltac setup_je i Ho Hl He Hpc' Hb :=
        eexists; split; [exact Ho |]; left; exists i;
        split; [refine (setup_base_elp _ _ _ _ _ Hl He Hb); reflexivity |];
        split; [exact Hpc' |];
        split; [cbn [setup_pt] | setup_m].

(* What a step from a point gives. *)
Definition setup_ok (l : state) (sg : L.state) (fs0 : option bool) (fl : FT.log)
                (s : state) (fs : option bool) : Prop :=
        forall n b, exists s', outcome (rv64d.try_step n b) s (res_val false s')
                /\ setup_next l sg fs0 fl s s' fs.

Lemma setup_neq a b :
        - 2 ^ 63 <= a < 2 ^ 63 ->
        - 2 ^ 63 <= b < 2 ^ 63 ->
        a <> b ->
                a mod 2 ^ 64 <> b mod 2 ^ 64.
Proof.
        intros Ha Hb Hn E. apply Hn.
        pose proof (Z.div_mod a (2 ^ 64) ltac:(lia)).
        pose proof (Z.div_mod b (2 ^ 64) ltac:(lia)).
        pose proof (Z.mod_pos_bound a (2 ^ 64) ltac:(lia)).
        pose proof (Z.mod_pos_bound b (2 ^ 64) ltac:(lia)).
        lia.
Qed.

Lemma setup_w4 m v :
        mb m 0x100004 = v ->
        setup_z57 m ->
                mw m 0x100004 = v.
Proof.
        intros H (Z5 & Z6 & Z7). unfold mw.
        change (0x100004 + 1) with 0x100005. change (0x100004 + 2) with 0x100006.
        change (0x100004 + 3) with 0x100007. rewrite H, Z5, Z6, Z7. ring.
Qed.

Lemma setup_sel_G l fs0 fl sg :
        G l fs0 fl sg ->
        L.st_setup sg = None ->
                fbyte fl 0 = 0 \/ fbyte fl 0 = 1.
Proof.
        intros HG E. destruct (setup_G_none l fs0 fl sg HG E) as (_ & _ & _ & _ & Hfm & _).
        exact (setup_sel _ _ _ Hfm).
Qed.

Lemma setup_n0_store l sg m a v :
        0x100008 <= a ->
        a + 4 <= 0x100018 ->
        setup_n0 l sg m ->
                setup_n0 l sg (_mem_write m (definitions.Z_to_bv 64 a) 4 v).
Proof.
        intros H1 H2 (E & H0 & Hz & Hsv). split; [exact E |].
        split; [rewrite mw_write_other by lia; exact H0 |].
        split; [exact (setup_z57_store m a v ltac:(lia) ltac:(lia) ltac:(lia) Hz) |].
        exact (setup_sv_store l m a v ltac:(lia) H2 Hsv).
Qed.

Lemma setup_n2_store l sg fl m fs a v :
        0x100008 <= a ->
        a + 4 <= 0x100010 ->
        setup_n2 l sg fl m fs ->
                setup_n2 l sg fl (_mem_write m (definitions.Z_to_bv 64 a) 4 v) fs.
Proof.
        intros H1 H2 (H16 & H20 & H4 & Hfs & Hn0).
        split; [rewrite mw_write_other by lia; exact H16 |].
        split; [rewrite mw_write_other by lia; exact H20 |].
        split; [rewrite mb_write_other by lia; exact H4 |].
        split; [exact Hfs |].
        exact (setup_n0_store l sg m a v H1 ltac:(lia) Hn0).
Qed.

(* A call of the file that writes `[lo, hi)`. *)
Lemma setup_n0_keep l sg s s' lo hi :
        (forall a,
                (definitions.bv_unsigned a < lo \/ hi <= definitions.bv_unsigned a) ->
                st_mem s' a = st_mem s a) ->
        0x100004 <= lo ->
        hi <= 0x100018 ->
        (hi <= 0x100005 \/ 0x100008 <= lo) ->
        setup_n0 l sg (st_mem s) ->
                setup_n0 l sg (st_mem s').
Proof.
        intros Hk H1 H2 H3 (E & H0 & (Z5 & Z6 & Z7) & (S0 & S1)).
        split; [exact E |].
        split; [rewrite (setup_mw_keep s s' lo hi) by (first [exact Hk | lia]); exact H0 |].
        split; [split; [| split] | split].
        - rewrite (setup_mb_keep s s' lo hi) by (first [exact Hk | lia]). exact Z5.
        - rewrite (setup_mb_keep s s' lo hi) by (first [exact Hk | lia]). exact Z6.
        - rewrite (setup_mb_keep s s' lo hi) by (first [exact Hk | lia]). exact Z7.
        - rewrite (setup_mw_keep s s' lo hi) by (first [exact Hk | lia]). exact S0.
        - rewrite (setup_mw_keep s s' lo hi) by (first [exact Hk | lia]). exact S1.
Qed.

Lemma setup_n1_keep l sg fl s s' fs lo hi :
        (forall a,
                (definitions.bv_unsigned a < lo \/ hi <= definitions.bv_unsigned a) ->
                st_mem s' a = st_mem s a) ->
        0x100008 <= lo ->
        hi <= 0x100018 ->
        setup_n1 l sg fl (st_mem s) fs ->
                setup_n1 l sg fl (st_mem s') fs.
Proof.
        intros Hk H1 H2 (H4 & Hfs & Hn0).
        split; [rewrite (setup_mb_keep s s' lo hi) by (first [exact Hk | lia]); exact H4 |].
        split; [exact Hfs |].
        exact (setup_n0_keep l sg s s' lo hi Hk ltac:(lia) H2 ltac:(lia) Hn0).
Qed.

(* The arguments of a call of the file. *)
Lemma setup_args s a0 a1 a2 :
        reg T.x10 a0 s -> 0 <= a0 < 2 ^ 64 ->
        reg T.x11 a1 s -> 0 <= a1 < 2 ^ 64 ->
        reg T.x12 a2 s -> - 2 ^ 63 <= a2 < 2 ^ 63 ->
                abi_arg0 s = a0 /\ abi_arg1 s = a1 /\ abi_signed_arg2 s = a2.
Proof.
        intros X0 R0 X1 R1 X2 R2.
        split; [exact (reg_abi T.x10 a0 s X0 R0) |].
        split; [exact (reg_abi T.x11 a1 s X1 R1) |].
        exact (setup_signed_reg T.x12 a2 s X2 R2).
Qed.

(* The marks read from the file. *)
Lemma setup_rd8 s fl o :
        FG._mem_bytes s 0x100010 8 = FT.log_find_count fl o 8 ->
                mw (st_mem s) 0x100010 = fword fl o
                /\ mw (st_mem s) 0x100014 = fword fl (o + 4).
Proof.
        intros H.
        assert (Hb : forall i, 0 <= i < 8 -> mb (st_mem s) (0x100010 + i) = fbyte fl (o + i)).
        { intros i Hi. pose proof (f_equal (fun x => nth (Z.to_nat i) x 0) H) as E. cbv beta in E.
          rewrite (setup_bytes_nth s 0x100010 8 (Z.to_nat i) ltac:(lia)) in E.
          rewrite (find_count_nth fl o 8 (Z.to_nat i) ltac:(lia) ltac:(lia)) in E.
          rewrite Z2Nat.id in E by lia. exact E. }
        split; apply setup_mw_bytes; intros i Hi.
        - exact (Hb i ltac:(lia)).
        - replace (0x100014 + i) with (0x100010 + (4 + i)) by lia.
          replace (o + 4 + i) with (o + (4 + i)) by lia. exact (Hb (4 + i) ltac:(lia)).
Qed.

(* ========================================================================== *)
(* The steps                                                                  *)
(* ========================================================================== *)

Lemma setup_s0 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x11000 s -> setup_pt l sg fs0 fl 0 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp. destruct Hp as (Ht & Hf).
        assert (X1 : reg T.x1 (abi_ra l) s) by (eapply reg_only; [exact Ht | apply abi_reg | reflexivity]).
        destruct (setup_0 n b s ltac:(setup_conf) Hpc ltac:(setup_word)) as (s' & Ho & Hl & Hpc' & Hx).
        assert (Hml : st_mem s = st_mem l) by exact (proj1 Ht).
        clear Ht. setup_go 1%nat Ho Hl Hpc'.
Qed.

Lemma setup_s1 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x11004 s -> setup_pt l sg fs0 fl 1 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp. destruct Hp as (X5 & X1 & Hml & Hf).
        destruct (setup_1 n b s _ ltac:(setup_conf) Hpc X5 ltac:(setup_word)) as (s' & Ho & Hl & Hpc' & Hx).
        setup_go 2%nat Ho Hl Hpc'.
Qed.

Lemma setup_s2 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x11008 s -> setup_pt l sg fs0 fl 2 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp. destruct Hp as (X5 & X1 & Hml & Hf).
        destruct (setup_2 n b s _ ltac:(setup_conf) Hpc X5 X1 ltac:(setup_word)) as (s' & Ho & Hl & Hpc').
        pose proof (proj1 Hl) as Hm. cbn [st_mem] in Hm.
        setup_st 3%nat Ho Hl Hpc' Hb.
        refine (conj _ (conj _ (conj _ (conj _ Hf)))).
        - eapply reg_only; [exact Hl | exact X5 | reflexivity].
        - eapply reg_only; [exact Hl | exact X1 | reflexivity].
        - rewrite Hm. apply setup_lo24_store; [lia | lia |]. rewrite Hml. intros a _. reflexivity.
        - rewrite Hm. apply mw_write_same; lia.
Qed.

Lemma setup_s3 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x1100c s -> setup_pt l sg fs0 fl 3 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp. destruct Hp as (X5 & X1 & Hlo & H18 & Hf).
        destruct (setup_3 n b s (abi_ra l) ltac:(setup_conf) Hpc X1 (abi_range T.x1 l) ltac:(setup_word))
                as (s' & Ho & Hl & Hpc' & Hx).
        setup_go 4%nat Ho Hl Hpc'.
Qed.

Lemma setup_s4 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x11010 s -> setup_pt l sg fs0 fl 4 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp. destruct Hp as (X5 & X6 & Hlo & H18 & Hf).
        pose proof (setup_ra_bounds (abi_ra l) (abi_range T.x1 l)) as (B0 & B1 & B2 & B3).
        destruct (setup_4 n b s _ ltac:(setup_conf) Hpc X5 X6 ltac:(setup_word)) as (s' & Ho & Hl & Hpc').
        pose proof (proj1 Hl) as Hm. cbn [st_mem] in Hm.
        setup_st 5%nat Ho Hl Hpc' Hb.
        refine (conj _ (conj _ (conj _ Hf))).
        - eapply reg_only; [exact Hl | exact X5 | reflexivity].
        - rewrite Hm. apply setup_lo24_store; [lia | lia | exact Hlo].
        - rewrite Hm. split.
          + rewrite mw_write_other by lia. exact H18.
          + rewrite mw_write_same by lia. apply Z.mod_small. exact B1.
Qed.

Lemma setup_s5 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x11014 s -> setup_pt l sg fs0 fl 5 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp. destruct Hp as (X5 & Hlo & Hsv & Hf).
        pose proof (setup_lo24_mw l (st_mem s) 0 Hlo ltac:(lia)) as Hw. rewrite Z.add_0_r in Hw.
        change (mw (st_mem l) 0x100000) with (setup_stat l) in Hw.
        pose proof (setup_stat_cases l fs0 fl sg HG) as Hst.
        assert (Hr : 0 <= setup_stat l < 2 ^ 31)
                by (destruct Hst as [(_ & H) | [(_ & H) | (_ & H)]]; lia).
        destruct (setup_5 n b s (setup_stat l) ltac:(setup_conf) Hpc X5 (mem_read_of_mw _ _ _ Hw)
                ltac:(lia) ltac:(setup_word)) as (s' & Ho & Hl & Hpc' & Hx).
        rewrite (setup_sext _ Hr) in Hx.
        setup_go 6%nat Ho Hl Hpc'.
Qed.

Lemma setup_s6 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x11018 s -> setup_pt l sg fs0 fl 6 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp.
        destruct (setup_6 n b s ltac:(setup_conf) Hpc ltac:(setup_word)) as (s' & Ho & Hl & Hpc' & Hx).
        setup_go 7%nat Ho Hl Hpc'.
Qed.

Lemma setup_s7 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x1101c s -> setup_pt l sg fs0 fl 7 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp.
        destruct (setup_7 n b s ltac:(setup_conf) Hpc ltac:(setup_word)) as (s' & Ho & Hl & Hpc' & Hx).
        setup_go 8%nat Ho Hl Hpc'.
Qed.

Lemma setup_s8 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x11020 s -> setup_pt l sg fs0 fl 8 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp.
        destruct Hp as (X5 & X6 & X10 & X7 & Hlo & Hsv & Hf).
        pose proof (setup_stat_cases l fs0 fl sg HG) as Hst.
        assert (Hr : 0 <= setup_stat l <= 2)
                by (destruct Hst as [(_ & H) | [(_ & H) | (_ & H)]]; lia).
        destruct (Z.eq_dec (setup_stat l) 1) as [E1 | E1].
        - assert (E : L.st_setup sg = Some true)
                  by (destruct Hst as [(_ & H) | [(H & _) | (_ & H)]]; [lia | exact H | lia]).
          destruct (setup_8_t n b s (setup_stat l) 1 ltac:(setup_conf) Hpc X6 X7
                  ltac:(rewrite E1; reflexivity) ltac:(setup_word)) as (s' & Ho & Hl & Hpc').
          setup_to 46%nat Ho Hl Hpc'. exists 0.
          split; [eapply reg_only; [exact Hl | exact X10 | reflexivity] |].
          subst fs. apply (setup_fin_T l sg s' fs0 fl HG E); rewrite (proj1 Hl); assumption.
        - destruct (setup_8_n n b s (setup_stat l) 1 ltac:(setup_conf) Hpc X6 X7
                  (setup_neq (setup_stat l) 1 ltac:(lia) ltac:(lia) E1) ltac:(setup_word)) as (s' & Ho & Hl & Hpc').
          setup_go 9%nat Ho Hl Hpc'.
Qed.

Lemma setup_s9 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x11024 s -> setup_pt l sg fs0 fl 9 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp.
        destruct Hp as (X5 & X6 & E1 & Hlo & Hsv & Hf).
        pose proof (setup_stat_cases l fs0 fl sg HG) as Hst.
        assert (Hr : 0 <= setup_stat l <= 2)
                by (destruct Hst as [(_ & H) | [(_ & H) | (_ & H)]]; lia).
        destruct (Z.eq_dec (setup_stat l) 0) as [E0 | E0].
        - assert (E : L.st_setup sg = None)
                  by (destruct Hst as [(H & _) | [(_ & H) | (_ & H)]]; [exact H | lia | lia]).
          destruct (setup_9_n n b s (setup_stat l) ltac:(setup_conf) Hpc X6
                  ltac:(rewrite E0; reflexivity) ltac:(setup_word)) as (s' & Ho & Hl & Hpc').
          setup_go 10%nat Ho Hl Hpc'.
        - assert (E : L.st_setup sg = Some false)
                  by (destruct Hst as [(_ & H) | [(_ & H) | (H & _)]]; [lia | lia | exact H]).
          destruct (setup_9_t n b s (setup_stat l) ltac:(setup_conf) Hpc X6
                  (setup_neq (setup_stat l) 0 ltac:(lia) ltac:(lia) E0) ltac:(setup_word)) as (s' & Ho & Hl & Hpc').
          setup_to 45%nat Ho Hl Hpc'.
          subst fs. apply (setup_fin_F l sg s' fs0 fl HG E); rewrite (proj1 Hl); assumption.
Qed.

Lemma setup_s10 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x11028 s -> setup_pt l sg fs0 fl 10 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp.
        destruct (setup_10 n b s ltac:(setup_conf) Hpc ltac:(setup_word)) as (s' & Ho & Hl & Hpc' & Hx).
        setup_go 11%nat Ho Hl Hpc'.
Qed.

Lemma setup_s11 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x1102c s -> setup_pt l sg fs0 fl 11 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp.
        destruct Hp as (X5 & X6 & E & Hlo & Hsv & Hf).
        destruct (setup_G_none l fs0 fl sg HG E) as (_ & (Z5 & Z6 & Z7) & _).
        destruct (setup_11 n b s 2 ltac:(setup_conf) Hpc X5 X6 ltac:(setup_word)) as (s' & Ho & Hl & Hpc').
        pose proof (proj1 Hl) as Hm. cbn [st_mem] in Hm.
        setup_st 12%nat Ho Hl Hpc' Hb.
        split; [| exact Hf]. rewrite Hm.
        split; [exact E |]. split; [rewrite mw_write_same by lia; reflexivity |].
        split.
        - unfold setup_z57. rewrite !mb_write_other by lia. rewrite !Hlo by lia.
          split; [exact Z5 | split; [exact Z6 | exact Z7]].
        - apply setup_sv_store; [lia | lia | exact Hsv].
Qed.

Lemma setup_s12 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x11030 s -> setup_pt l sg fs0 fl 12 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp.
        destruct (setup_12 n b s ltac:(setup_conf) Hpc ltac:(setup_word)) as (s' & Ho & Hl & Hpc' & Hx).
        setup_go 13%nat Ho Hl Hpc'.
Qed.

Lemma setup_s13 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x11034 s -> setup_pt l sg fs0 fl 13 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp. destruct Hp as (X1 & Hn0 & Hf).
        destruct (setup_13 n b s ltac:(setup_conf) Hpc X1 ltac:(setup_word)) as (s' & Ho & Hl & He & Hpc' & Hx).
        setup_je 55%nat Ho Hl He Hpc' Hb. setup_keep Hl.
Qed.

Lemma setup_s14 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x11038 s -> setup_pt l sg fs0 fl 14 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp. destruct Hp as (r & X10 & Hr & Hn0).
        destruct Hr as [(-> & Hfs) | ->].
        - destruct (setup_14_n n b s 0 ltac:(setup_conf) Hpc X10 eq_refl ltac:(setup_word))
                  as (s' & Ho & Hl & Hpc').
          setup_go 15%nat Ho Hl Hpc'.
        - destruct (setup_14_t n b s (-1) ltac:(setup_conf) Hpc X10
                  (setup_neq (-1) 0 ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(setup_word))
                  as (s' & Ho & Hl & Hpc').
          setup_to 45%nat Ho Hl Hpc'. pose proof Hn0 as (E & H0 & _ & Hsv).
          apply (setup_fin_N l sg s' fs0 fs fl HG E); rewrite (proj1 Hl); assumption.
Qed.

Lemma setup_s15 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x1103c s -> setup_pt l sg fs0 fl 15 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp.
        destruct (setup_15 n b s ltac:(setup_conf) Hpc ltac:(setup_word)) as (s' & Ho & Hl & Hpc' & Hx).
        setup_go 16%nat Ho Hl Hpc'.
Qed.

Lemma setup_s16 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x11040 s -> setup_pt l sg fs0 fl 16 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp. destruct Hp as (X10 & Hfs & Hn0).
        destruct (setup_16 n b s _ ltac:(setup_conf) Hpc X10 ltac:(setup_word)) as (s' & Ho & Hl & Hpc' & Hx).
        setup_go 17%nat Ho Hl Hpc'.
Qed.

Lemma setup_s17 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x11044 s -> setup_pt l sg fs0 fl 17 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp. destruct Hp as (X10 & Hfs & Hn0).
        destruct (setup_17 n b s _ ltac:(setup_conf) Hpc X10 ltac:(setup_word)) as (s' & Ho & Hl & Hpc' & Hx).
        replace (0x100000 + 4) with 0x100004 in Hx by reflexivity.
        setup_go 18%nat Ho Hl Hpc'.
Qed.

Lemma setup_s18 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x11048 s -> setup_pt l sg fs0 fl 18 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp.
        destruct (setup_18 n b s ltac:(setup_conf) Hpc ltac:(setup_word)) as (s' & Ho & Hl & Hpc' & Hx).
        setup_go 19%nat Ho Hl Hpc'.
Qed.

Lemma setup_s19 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x1104c s -> setup_pt l sg fs0 fl 19 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp.
        destruct (setup_19 n b s ltac:(setup_conf) Hpc ltac:(setup_word)) as (s' & Ho & Hl & Hpc' & Hx).
        setup_go 20%nat Ho Hl Hpc'.
Qed.

Lemma setup_s20 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x11050 s -> setup_pt l sg fs0 fl 20 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp.
        destruct (setup_20 n b s ltac:(setup_conf) Hpc ltac:(setup_word)) as (s' & Ho & Hl & Hpc' & Hx).
        setup_go 21%nat Ho Hl Hpc'.
Qed.

Lemma setup_s21 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x11054 s -> setup_pt l sg fs0 fl 21 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp.
        destruct Hp as (X10 & X11 & X12 & X1 & Hfs & Hn0).
        destruct (setup_21 n b s ltac:(setup_conf) Hpc X1 ltac:(setup_word)) as (s' & Ho & Hl & He & Hpc' & Hx).
        setup_je 56%nat Ho Hl He Hpc' Hb. setup_keep Hl.
Qed.

Lemma setup_s22 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x11058 s -> setup_pt l sg fs0 fl 22 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp. destruct Hp as (r & Hp).
        destruct (setup_22 n b s ltac:(setup_conf) Hpc ltac:(setup_word)) as (s' & Ho & Hl & Hpc' & Hx).
        setup_to 23%nat Ho Hl Hpc'. exists r. setup_keep Hl.
Qed.

Lemma setup_s23 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x1105c s -> setup_pt l sg fs0 fl 23 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp. destruct Hp as (r & X10 & Hr & X6 & Hfs & Hn0).
        destruct Hr as [(-> & H4) | ->].
        - destruct (setup_23_n n b s 1 1 ltac:(setup_conf) Hpc X10 X6 eq_refl ltac:(setup_word))
                  as (s' & Ho & Hl & Hpc').
          setup_to 24%nat Ho Hl Hpc'. unfold setup_n1. setup_keep Hl.
        - destruct (setup_23_t n b s (-1) 1 ltac:(setup_conf) Hpc X10 X6
                  (setup_neq (-1) 1 ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(setup_word))
                  as (s' & Ho & Hl & Hpc').
          setup_to 45%nat Ho Hl Hpc'. pose proof Hn0 as (E & H0 & _ & Hsv).
          apply (setup_fin_N l sg s' fs0 fs fl HG E); rewrite (proj1 Hl); assumption.
Qed.

Lemma setup_s24 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x11060 s -> setup_pt l sg fs0 fl 24 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp.
        destruct (setup_24 n b s ltac:(setup_conf) Hpc ltac:(setup_word)) as (s' & Ho & Hl & Hpc' & Hx).
        setup_go 25%nat Ho Hl Hpc'.
Qed.

Lemma setup_s25 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x11064 s -> setup_pt l sg fs0 fl 25 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp. destruct Hp as (X5 & Hn1).
        destruct (setup_25 n b s _ ltac:(setup_conf) Hpc X5 ltac:(setup_word)) as (s' & Ho & Hl & Hpc' & Hx).
        setup_go 26%nat Ho Hl Hpc'.
Qed.

Lemma setup_s26 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x11068 s -> setup_pt l sg fs0 fl 26 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp. destruct Hp as (X5 & Hn1).
        pose proof Hn1 as (H4 & _ & E & _ & Hz & _).
        pose proof (setup_sel_G l fs0 fl sg HG E) as Hsel.
        destruct (setup_26 n b s (fbyte fl 0) ltac:(setup_conf) Hpc X5
                (mem_read_of_mw _ _ _ (setup_w4 _ _ H4 Hz)) ltac:(lia) ltac:(setup_word))
                as (s' & Ho & Hl & Hpc' & Hx).
        rewrite setup_sext in Hx by lia.
        setup_go 27%nat Ho Hl Hpc'.
Qed.

Lemma setup_s27 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x1106c s -> setup_pt l sg fs0 fl 27 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp. destruct Hp as (X5 & X6 & Hn1).
        pose proof Hn1 as (_ & _ & E & _).
        pose proof (setup_sel_G l fs0 fl sg HG E) as Hsel.
        destruct (setup_27 n b s _ ltac:(setup_conf) Hpc X6 ltac:(lia) ltac:(setup_word))
                as (s' & Ho & Hl & Hpc' & Hx).
        setup_go 28%nat Ho Hl Hpc'.
Qed.

Lemma setup_s28 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x11070 s -> setup_pt l sg fs0 fl 28 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp. destruct Hp as (X5 & X12 & Hn1).
        destruct (setup_28 n b s _ ltac:(setup_conf) Hpc X12 ltac:(setup_word)) as (s' & Ho & Hl & Hpc' & Hx).
        setup_go 29%nat Ho Hl Hpc'.
Qed.

Lemma setup_s29 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x11074 s -> setup_pt l sg fs0 fl 29 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp. destruct Hp as (X5 & X12 & Hn1).
        destruct (setup_29 n b s _ ltac:(setup_conf) Hpc X5 ltac:(setup_word)) as (s' & Ho & Hl & Hpc' & Hx).
        replace (0x100000 + 16) with 0x100010 in Hx by reflexivity.
        setup_go 30%nat Ho Hl Hpc'.
Qed.

Lemma setup_s30 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x11078 s -> setup_pt l sg fs0 fl 30 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp.
        destruct (setup_30 n b s ltac:(setup_conf) Hpc ltac:(setup_word)) as (s' & Ho & Hl & Hpc' & Hx).
        setup_go 31%nat Ho Hl Hpc'.
Qed.

Lemma setup_s31 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x1107c s -> setup_pt l sg fs0 fl 31 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp.
        destruct (setup_31 n b s ltac:(setup_conf) Hpc ltac:(setup_word)) as (s' & Ho & Hl & Hpc' & Hx).
        setup_go 32%nat Ho Hl Hpc'.
Qed.

Lemma setup_s32 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x11080 s -> setup_pt l sg fs0 fl 32 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp.
        destruct Hp as (X10 & X11 & X12 & X1 & Hn1).
        destruct (setup_32 n b s ltac:(setup_conf) Hpc X1 ltac:(setup_word)) as (s' & Ho & Hl & He & Hpc' & Hx).
        setup_je 57%nat Ho Hl He Hpc' Hb. setup_keep Hl.
Qed.

Lemma setup_s33 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x11084 s -> setup_pt l sg fs0 fl 33 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp. destruct Hp as (r & Hp).
        destruct (setup_33 n b s ltac:(setup_conf) Hpc ltac:(setup_word)) as (s' & Ho & Hl & Hpc' & Hx).
        setup_to 34%nat Ho Hl Hpc'. exists r. setup_keep Hl.
Qed.

Lemma setup_s34 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x11088 s -> setup_pt l sg fs0 fl 34 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp. destruct Hp as (r & X10 & Hr & X6 & Hn1).
        destruct Hr as [(-> & H16 & H20) | Hr].
        - destruct (setup_34_n n b s 8 8 ltac:(setup_conf) Hpc X10 X6 eq_refl ltac:(setup_word))
                  as (s' & Ho & Hl & Hpc').
          setup_to 35%nat Ho Hl Hpc'. unfold setup_n2. setup_keep Hl.
        - destruct (setup_34_t n b s r 8 ltac:(setup_conf) Hpc X10 X6
                  (setup_neq r 8 ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(setup_word))
                  as (s' & Ho & Hl & Hpc').
          setup_to 45%nat Ho Hl Hpc'. pose proof Hn1 as (_ & _ & E & H0 & _ & Hsv).
          apply (setup_fin_N l sg s' fs0 fs fl HG E); rewrite (proj1 Hl); assumption.
Qed.

Lemma setup_s35 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x1108c s -> setup_pt l sg fs0 fl 35 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp.
        destruct (setup_35 n b s ltac:(setup_conf) Hpc ltac:(setup_word)) as (s' & Ho & Hl & Hpc' & Hx).
        setup_go 36%nat Ho Hl Hpc'.
Qed.

Lemma setup_s36 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x11090 s -> setup_pt l sg fs0 fl 36 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp. destruct Hp as (X5 & Hn2).
        destruct (setup_36 n b s _ ltac:(setup_conf) Hpc X5 ltac:(setup_word)) as (s' & Ho & Hl & Hpc' & Hx).
        setup_go 37%nat Ho Hl Hpc'.
Qed.

Lemma setup_s37 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x11094 s -> setup_pt l sg fs0 fl 37 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp. destruct Hp as (X5 & Hn2).
        pose proof Hn2 as (H16 & _). pose proof (proj1 HG) as Hs. unfold sbnd in Hs.
        destruct (setup_37 n b s (L.st_dur_lo sg) ltac:(setup_conf) Hpc X5 (mem_read_of_mw _ _ _ H16)
                ltac:(lia) ltac:(setup_word)) as (s' & Ho & Hl & Hpc' & Hx).
        rewrite setup_sext in Hx by lia.
        setup_go 38%nat Ho Hl Hpc'.
Qed.

Lemma setup_s38 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x11098 s -> setup_pt l sg fs0 fl 38 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp. destruct Hp as (X5 & X6 & Hn2).
        pose proof (proj1 HG) as Hs. unfold sbnd in Hs.
        destruct (setup_38 n b s _ ltac:(setup_conf) Hpc X5 X6 ltac:(setup_word)) as (s' & Ho & Hl & Hpc').
        pose proof (proj1 Hl) as Hm. cbn [st_mem] in Hm.
        setup_st 39%nat Ho Hl Hpc' Hb.
        refine (conj _ (conj _ _)).
        - eapply reg_only; [exact Hl | exact X5 | reflexivity].
        - rewrite Hm, mw_write_same by lia. apply Z.mod_small. lia.
        - rewrite Hm. apply setup_n2_store; [lia | lia | exact Hn2].
Qed.

Lemma setup_s39 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x1109c s -> setup_pt l sg fs0 fl 39 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp. destruct Hp as (X5 & H8 & Hn2).
        pose proof Hn2 as (_ & H20 & _). pose proof (proj1 HG) as Hs. unfold sbnd in Hs.
        destruct (setup_39 n b s (L.st_dur_hi sg) ltac:(setup_conf) Hpc X5 (mem_read_of_mw _ _ _ H20)
                ltac:(lia) ltac:(setup_word)) as (s' & Ho & Hl & Hpc' & Hx).
        rewrite setup_sext in Hx by lia.
        setup_go 40%nat Ho Hl Hpc'.
Qed.

Lemma setup_s40 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x110a0 s -> setup_pt l sg fs0 fl 40 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp. destruct Hp as (X5 & X6 & H8 & Hn2).
        pose proof (proj1 HG) as Hs. unfold sbnd in Hs.
        destruct (setup_40 n b s _ ltac:(setup_conf) Hpc X5 X6 ltac:(setup_word)) as (s' & Ho & Hl & Hpc').
        pose proof (proj1 Hl) as Hm. cbn [st_mem] in Hm.
        setup_st 41%nat Ho Hl Hpc' Hb.
        refine (conj _ (conj _ (conj _ _))).
        - eapply reg_only; [exact Hl | exact X5 | reflexivity].
        - rewrite Hm, mw_write_other by lia. exact H8.
        - rewrite Hm, mw_write_same by lia. apply Z.mod_small. lia.
        - rewrite Hm. apply setup_n2_store; [lia | lia | exact Hn2].
Qed.

Lemma setup_s41 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x110a4 s -> setup_pt l sg fs0 fl 41 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp.
        destruct (setup_41 n b s ltac:(setup_conf) Hpc ltac:(setup_word)) as (s' & Ho & Hl & Hpc' & Hx).
        setup_go 42%nat Ho Hl Hpc'.
Qed.

Lemma setup_s42 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x110a8 s -> setup_pt l sg fs0 fl 42 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp. destruct Hp as (X5 & X6 & H8 & H12 & Hn2).
        pose proof Hn2 as (H16 & H20 & H4 & Hfs & E & H0 & Hz & Hsv).
        destruct (setup_42 n b s _ ltac:(setup_conf) Hpc X5 X6 ltac:(setup_word)) as (s' & Ho & Hl & Hpc').
        pose proof (proj1 Hl) as Hm. cbn [st_mem] in Hm.
        setup_st 43%nat Ho Hl Hpc' Hb.
        subst fs. apply (setup_fin_ok l sg s' fs0 fl HG E); rewrite Hm;
                first
                        [ (rewrite mw_write_same by lia; reflexivity)
                        | (rewrite mb_write_other by lia; assumption)
                        | (rewrite mw_write_other by lia; assumption)
                        | (apply setup_z57_store; [lia | lia | lia | exact Hz])
                        | (apply setup_sv_store; [lia | lia | exact Hsv]) ].
Qed.

Lemma setup_s43 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x110ac s -> setup_pt l sg fs0 fl 43 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp.
        destruct (setup_43 n b s ltac:(setup_conf) Hpc ltac:(setup_word)) as (s' & Ho & Hl & Hpc' & Hx).
        setup_go 44%nat Ho Hl Hpc'.
Qed.

Lemma setup_s44 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x110b0 s -> setup_pt l sg fs0 fl 44 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp.
        destruct (setup_44 n b s ltac:(setup_conf) Hpc ltac:(setup_word)) as (s' & Ho & Hl & Hpc').
        setup_to 46%nat Ho Hl Hpc'. exists 0. setup_keep Hl.
Qed.

Lemma setup_s45 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x110b4 s -> setup_pt l sg fs0 fl 45 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp.
        destruct (setup_45 n b s ltac:(setup_conf) Hpc ltac:(setup_word)) as (s' & Ho & Hl & Hpc' & Hx).
        setup_to 46%nat Ho Hl Hpc'. exists (-1). setup_keep Hl.
Qed.

Lemma setup_s46 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x110b8 s -> setup_pt l sg fs0 fl 46 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp. destruct Hp as (r & Hp).
        destruct (setup_46 n b s ltac:(setup_conf) Hpc ltac:(setup_word)) as (s' & Ho & Hl & Hpc' & Hx).
        setup_to 47%nat Ho Hl Hpc'. exists r. setup_keep Hl.
Qed.

Lemma setup_s47 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x110bc s -> setup_pt l sg fs0 fl 47 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp. destruct Hp as (r & X10 & Hfin & X5).
        destruct (setup_47 n b s _ ltac:(setup_conf) Hpc X5 ltac:(setup_word)) as (s' & Ho & Hl & Hpc' & Hx).
        setup_to 48%nat Ho Hl Hpc'. exists r. setup_keep Hl.
Qed.

Lemma setup_s48 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x110c0 s -> setup_pt l sg fs0 fl 48 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp. destruct Hp as (r & X10 & Hfin & X5).
        pose proof Hfin as (_ & _ & S0 & S1).
        pose proof (setup_ra_bounds (abi_ra l) (abi_range T.x1 l)) as (B0 & B1 & B2 & B3).
        destruct (setup_48 n b s (abi_ra l / 2 ^ 32) ltac:(setup_conf) Hpc X5 (mem_read_of_mw _ _ _ S1)
                B1 ltac:(setup_word)) as (s' & Ho & Hl & Hpc' & Hx).
        pose proof (setup_reg_eqm _ _ _ _ (eq_sym (Zmod_mod _ _)) Hx) as Hx'. clear Hx.
        setup_to 49%nat Ho Hl Hpc'. exists r. setup_keep Hl.
Qed.

Lemma setup_s49 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x110c4 s -> setup_pt l sg fs0 fl 49 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp. destruct Hp as (r & X10 & Hfin & X5 & X6).
        pose proof (setup_ra_bounds (abi_ra l) (abi_range T.x1 l)) as (B0 & B1 & B2 & B3).
        destruct (setup_49 n b s _ ltac:(setup_conf) Hpc X6 (Z.mod_pos_bound _ (2 ^ 64) ltac:(lia))
                ltac:(setup_word)) as (s' & Ho & Hl & Hpc' & Hx).
        pose proof (setup_reg_eqm _ _ (abi_ra l / 2 ^ 32 * 2 ^ 32) _ (setup_sext_hi _ B1) Hx) as Hx'.
        clear Hx.
        setup_to 50%nat Ho Hl Hpc'. exists r. setup_keep Hl.
Qed.

Lemma setup_s50 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x110c8 s -> setup_pt l sg fs0 fl 50 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp. destruct Hp as (r & X10 & Hfin & X5 & X6).
        pose proof Hfin as (_ & _ & S0 & S1).
        pose proof (setup_ra_bounds (abi_ra l) (abi_range T.x1 l)) as (B0 & B1 & B2 & B3).
        destruct (setup_50 n b s (abi_ra l mod 2 ^ 32) ltac:(setup_conf) Hpc X5 (mem_read_of_mw _ _ _ S0)
                B0 ltac:(setup_word)) as (s' & Ho & Hl & Hpc' & Hx).
        pose proof (setup_reg_eqm _ _ _ _ (eq_sym (Zmod_mod _ _)) Hx) as Hx'. clear Hx.
        setup_to 51%nat Ho Hl Hpc'. exists r. setup_keep Hl.
Qed.

Lemma setup_s51 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x110cc s -> setup_pt l sg fs0 fl 51 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp. destruct Hp as (r & X10 & Hfin & X1 & X6).
        pose proof (setup_ra_bounds (abi_ra l) (abi_range T.x1 l)) as (B0 & B1 & B2 & B3).
        destruct (setup_51 n b s _ ltac:(setup_conf) Hpc X1 (Z.mod_pos_bound _ (2 ^ 64) ltac:(lia))
                ltac:(setup_word)) as (s' & Ho & Hl & Hpc' & Hx).
        pose proof (setup_reg_eqm _ _ (abi_ra l mod 2 ^ 32 * 2 ^ 32) _ (setup_sext_hi _ B0) Hx) as Hx'.
        clear Hx.
        setup_to 52%nat Ho Hl Hpc'. exists r. setup_keep Hl.
Qed.

Lemma setup_s52 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x110d0 s -> setup_pt l sg fs0 fl 52 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp. destruct Hp as (r & X10 & Hfin & X1 & X6).
        pose proof (setup_ra_bounds (abi_ra l) (abi_range T.x1 l)) as (B0 & B1 & B2 & B3).
        destruct (setup_52 n b s _ ltac:(setup_conf) Hpc X1 B2 ltac:(setup_word))
                as (s' & Ho & Hl & Hpc' & Hx).
        rewrite Z.div_mul in Hx by lia.
        setup_to 53%nat Ho Hl Hpc'. exists r. setup_keep Hl.
Qed.

Lemma setup_s53 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x110d4 s -> setup_pt l sg fs0 fl 53 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp. destruct Hp as (r & X10 & Hfin & X1 & X6).
        pose proof (setup_ra_bounds (abi_ra l) (abi_range T.x1 l)) as (B0 & B1 & B2 & B3).
        destruct (setup_53 n b s _ _ ltac:(setup_conf) Hpc X1 ltac:(lia) X6 B3 ltac:(setup_word))
                as (s' & Ho & Hl & Hpc' & Hx).
        rewrite (setup_ra_split (abi_ra l) (abi_range T.x1 l)) in Hx.
        setup_to 54%nat Ho Hl Hpc'. exists r. setup_keep Hl.
Qed.

Lemma setup_s54 l sg fs0 fl s fs :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x110d8 s -> setup_pt l sg fs0 fl 54 s fs ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp n b. cbn [setup_pt] in Hp. destruct Hp as (r & X10 & Hfin & X1).
        pose proof Hb as (_ & He & _).
        destruct (setup_54 n b s (abi_ra l) ltac:(setup_conf) Hpc X1 (setup_ra_even l He) ltac:(setup_word))
                as (s' & Ho & Hl & He' & Hpc').
        exists s'. split; [exact Ho |]. right.
        exact (setup_ret l sg s s' fs fl r Hb Hfin X10 Hl He' Hpc').
Qed.

(* ========================================================================== *)
(* The calls of the file                                                      *)
(* ========================================================================== *)

(* The point after a call of the file. *)
Definition setup_after (l : state) (sg : L.state) (fs0 : option bool) (fl : FT.log)
                (s s' : state) (fs : option bool) : Prop :=
        exists i,
                setup_base l s'
                /\ reg T.PC (setup_pc i) s'
                /\ setup_pt l sg fs0 fl i s' fs
                /\ (setup_M s' < setup_M s)%nat.

(* tl_file_setup. *)
Lemma setup_f55 l sg fs0 fl s s' fs fs' fl' :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x14000 s -> setup_pt l sg fs0 fl 55 s fs ->
        fret Fsetup s fs fl s' fs' fl' ->
                fl' = fl /\ setup_after l sg fs0 fl s s' fs'.
Proof.
        intros HG Hb Hpc Hp Hf. cbn [fret] in Hf. destruct Hf as ((Ha & Hpm & Hret) & Hop & Hfl).
        unfold abi_opt_stepcond_preserve_mem in Hpm. unfold abi_opt_stepcond_return in Hret.
        cbn [setup_pt] in Hp. destruct Hp as (X1 & Hn0 & Hf). split; [exact Hfl |].
        pose proof Hn0 as (E & _).
        destruct (setup_G_none l fs0 fl sg HG E) as (_ & _ & H0 & _).
        subst fs. rewrite H0 in Hop.
        pose proof (setup_reg_signed T.x10 s') as (Xr & Rr).
        assert (Hra : abi_ra s = 0x11038) by exact (reg_abi T.x1 _ s X1 ltac:(lia)).
        assert (Hpc' : reg T.PC 0x11038 s') by (apply pc_reg; rewrite Hret; exact Hra).
        exists 14%nat.
        split; [exact (setup_base_ret l s s' 0x100000 0x100000 ltac:(lia) ltac:(lia) Ha
                (fun a _ => f_equal (fun m => m a) (eq_sym Hpm)) Hb) |].
        split; [exact Hpc' |].
        split.
        - cbn [setup_pt]. exists (abi_signed_res0 s'). split; [exact Xr |].
          split; [| rewrite <- Hpm; exact Hn0].
          unfold FT.fs_op_setup in Hop.
          destruct Hop as [(_ & -> & ->) | [(_ & -> & _) | [(H & _) | (H & _)]]].
          + left. split; reflexivity.
          + right. reflexivity.
          + discriminate H.
          + discriminate H.
        - setup_m.
Qed.

(* tl_file_pread of the selector. *)
Lemma setup_f56 l sg fs0 fl s s' fs fs' fl' :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x14100 s -> setup_pt l sg fs0 fl 56 s fs ->
        fret Fpread s fs fl s' fs' fl' ->
                fl' = fl /\ setup_after l sg fs0 fl s s' fs'.
Proof.
        intros HG Hb Hpc Hp Hf. cbn [fret] in Hf. destruct Hf as (Ha & Hk & Hret & Hop & Hfs' & Hfl).
        unfold abi_opt_stepcond_return in Hret.
        cbn [setup_pt] in Hp. destruct Hp as (X10 & X11 & X12 & X1 & Hfs & Hn0). split; [exact Hfl |].
        pose proof Hn0 as (E & _).
        destruct (setup_G_none l fs0 fl sg HG E) as (_ & _ & _ & Hc & _).
        destruct (setup_args s 0x100004 1 0 X10 ltac:(lia) X11 ltac:(lia) X12 ltac:(lia)) as (A0 & A1 & A2).
        rewrite A0, A1 in Hk. rewrite A0, A1, A2 in Hop. change (0x100004 + 1) with 0x100005 in Hk.
        pose proof (setup_reg_signed T.x10 s') as (Xr & Rr).
        assert (Hra : abi_ra s = 0x11058) by exact (reg_abi T.x1 _ s X1 ltac:(lia)).
        assert (Hpc' : reg T.PC 0x11058 s') by (apply pc_reg; rewrite Hret; exact Hra).
        exists 22%nat.
        split; [exact (setup_base_ret l s s' 0x100004 0x100005 ltac:(lia) ltac:(lia) Ha Hk Hb) |].
        split; [exact Hpc' |].
        split.
        - cbn [setup_pt]. exists (abi_signed_res0 s'). split; [exact Xr |].
          split; [| split; [rewrite Hfs'; exact Hfs |
                  exact (setup_n0_keep l sg s s' _ _ Hk ltac:(lia) ltac:(lia) ltac:(lia) Hn0)]].
          unfold FT.fs_op_pread in Hop. destruct Hop as [(Hr & _ & Hb1) | Hr]; [left | right; exact Hr].
          assert (E1 : abi_signed_res0 s' = 1) by lia. split; [exact E1 |].
          rewrite E1 in Hb1.
          pose proof (Hb1 (fun o _ => setup_clean fl o Hc)) as Hbytes.
          pose proof (f_equal (fun x => nth 0 x 0) Hbytes) as En. cbv beta in En.
          rewrite (setup_bytes_nth s' 0x100004 1 0 ltac:(lia)) in En.
          rewrite (find_count_nth fl 0 1 0 ltac:(lia) ltac:(lia)) in En.
          exact En.
        - setup_m.
Qed.

(* tl_file_pread of the marks. *)
Lemma setup_f57 l sg fs0 fl s s' fs fs' fl' :
        G l fs0 fl sg -> setup_base l s -> reg T.PC 0x14100 s -> setup_pt l sg fs0 fl 57 s fs ->
        fret Fpread s fs fl s' fs' fl' ->
                fl' = fl /\ setup_after l sg fs0 fl s s' fs'.
Proof.
        intros HG Hb Hpc Hp Hf. cbn [fret] in Hf. destruct Hf as (Ha & Hk & Hret & Hop & Hfs' & Hfl).
        unfold abi_opt_stepcond_return in Hret.
        cbn [setup_pt] in Hp. destruct Hp as (X10 & X11 & X12 & X1 & Hn1). split; [exact Hfl |].
        pose proof Hn1 as (H4 & Hfs & E & _).
        destruct (setup_G_none l fs0 fl sg HG E) as (_ & _ & _ & Hc & Hfm & _).
        pose proof (setup_sel _ _ _ Hfm) as Hsel.
        destruct (setup_args s 0x100010 8 (fbyte fl 0 * 2 ^ 3 + 8) X10 ltac:(lia) X11 ltac:(lia)
                X12 ltac:(lia)) as (A0 & A1 & A2).
        rewrite A0, A1 in Hk. rewrite A0, A1, A2 in Hop. change (0x100010 + 8) with 0x100018 in Hk.
        pose proof (setup_reg_signed T.x10 s') as (Xr & Rr).
        assert (Hra : abi_ra s = 0x11084) by exact (reg_abi T.x1 _ s X1 ltac:(lia)).
        assert (Hpc' : reg T.PC 0x11084 s') by (apply pc_reg; rewrite Hret; exact Hra).
        exists 33%nat.
        split; [exact (setup_base_ret l s s' 0x100010 0x100018 ltac:(lia) ltac:(lia) Ha Hk Hb) |].
        split; [exact Hpc' |].
        split.
        - cbn [setup_pt]. exists (abi_signed_res0 s'). split; [exact Xr |].
          split; [| rewrite Hfs'; exact (setup_n1_keep l sg fl s s' fs _ _ Hk ltac:(lia) ltac:(lia) Hn1)].
          unfold FT.fs_op_pread in Hop. destruct Hop as [(Hr & _ & Hb1) | Hr]; [| right; lia].
          destruct (Z.eq_dec (abi_signed_res0 s') 8) as [E8 | E8]; [left | right; lia].
          split; [exact E8 |]. rewrite E8 in Hb1.
          pose proof (Hb1 (fun o _ => setup_clean fl o Hc)) as Hbytes.
          destruct (setup_rd8 s' fl _ Hbytes) as (W0 & W1).
          destruct Hfm as (_ & _ & _ & F0 & F1).
          replace (fbyte fl 0 * 2 ^ 3 + 8) with (8 + 8 * fbyte fl 0) in W0, W1 by lia.
          replace (8 + 8 * fbyte fl 0 + 4) with (12 + 8 * fbyte fl 0) in W1 by lia.
          rewrite W0, W1, F0, F1. split; reflexivity.
        - setup_m.
Qed.

(* ========================================================================== *)
(* A tick, a step                                                             *)
(* ========================================================================== *)

Ltac setup_tick_tac Hl :=
        match goal with
                | H : exists r, _ |- exists _, _ =>
                        let r := fresh "r" in destruct H as (r & H); exists r
                | _ => idtac
                end;
        setup_keep Hl.

Lemma setup_tick l sg fs0 fl i s s' fs :
        setup_base l s ->
        reg T.PC (setup_pc i) s ->
        setup_pt l sg fs0 fl i s fs ->
        only setup_tk s s' ->
                setup_base l s' /\ reg T.PC (setup_pc i) s' /\ setup_pt l sg fs0 fl i s' fs.
Proof.
        intros Hb Hpc Hp Hl.
        split; [refine (setup_base_only _ _ _ _ _ Hl Hb); reflexivity |].
        split; [eapply reg_only; [exact Hl | exact Hpc | reflexivity] |].
        clear Hb Hpc.
        do 58 (destruct i as [| i]; [cbn [setup_pt] in *; setup_tick_tac Hl |]).
        cbn [setup_pt] in Hp. destruct Hp.
Qed.

Lemma setup_step l sg fs0 fl i s fs :
        G l fs0 fl sg ->
        setup_base l s ->
        reg T.PC (setup_pc i) s ->
        setup_pt l sg fs0 fl i s fs ->
        (i < 55)%nat ->
                setup_ok l sg fs0 fl s fs.
Proof.
        intros HG Hb Hpc Hp Hi.
        destruct i as [| i]; [exact (setup_s0 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s1 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s2 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s3 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s4 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s5 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s6 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s7 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s8 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s9 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s10 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s11 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s12 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s13 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s14 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s15 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s16 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s17 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s18 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s19 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s20 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s21 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s22 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s23 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s24 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s25 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s26 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s27 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s28 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s29 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s30 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s31 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s32 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s33 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s34 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s35 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s36 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s37 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s38 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s39 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s40 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s41 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s42 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s43 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s44 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s45 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s46 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s47 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s48 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s49 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s50 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s51 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s52 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s53 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        destruct i as [| i]; [exact (setup_s54 l sg fs0 fl s fs HG Hb Hpc Hp) |].
        exfalso. lia.
Qed.

(* ========================================================================== *)
(* Where the points are                                                       *)
(* ========================================================================== *)

Lemma setup_pc_range i :
        0 <= setup_pc i < 2 ^ 64.
Proof.
        unfold setup_pc. destruct (Nat.ltb_spec i 55); [lia |]. destruct (i =? 55)%nat; lia.
Qed.

Lemma setup_pc_code i :
        (i < 55)%nat ->
                setup_pc i = 0x11000 + 4 * Z.of_nat i.
Proof.
        intros H. unfold setup_pc. apply Nat.ltb_lt in H. rewrite H. reflexivity.
Qed.

Lemma setup_pc_file i :
        (55 <= i)%nat ->
                setup_pc i = if (i =? 55)%nat then 0x14000 else 0x14100.
Proof.
        intros H. unfold setup_pc. apply Nat.ltb_ge in H. rewrite H. reflexivity.
Qed.

Lemma setup_fop_file i s :
        (55 <= i)%nat ->
        _pc_addr s = setup_pc i ->
                fop_at s = Some (if (i =? 55)%nat then Fsetup else Fpread).
Proof.
        intros Hi H. unfold fop_at. cbv zeta. rewrite H, (setup_pc_file i Hi).
        destruct (i =? 55)%nat; reflexivity.
Qed.

Lemma setup_sizes :
        _section_size (tl_log_setup_sec e_static) = 220
        /\ _section_size (tl_log_append_sec e_static) = 260
        /\ _section_size (tl_log_read_sec e_static) = 96
        /\ _section_size (tl_log_truncate_prefix_sec e_static) = 56
        /\ _section_size (tl_log_flush_sec e_static) = 232
        /\ _section_size (tl_log_stat_sec e_static) = 84.
Proof.
        vm_compute. repeat split.
Qed.

Lemma setup_in_log i :
        (i < 55)%nat ->
                addr_in_log_sec e_static (setup_pc i) = true.
Proof.
        intros H. do 55 (destruct i as [| i]; [vm_compute; reflexivity |]). lia.
Qed.

Lemma setup_in_sec i s :
        (i < 55)%nat ->
        _pc_addr s = setup_pc i ->
                in_sec Osetup s.
Proof.
        intros H E. unfold in_sec. cbn [op_addr sec_of].
        rewrite E, setup_sec_size, (setup_pc_code i H). lia.
Qed.

Lemma setup_not_code s :
        _pc_addr s = 0x14000 \/ _pc_addr s = 0x14100 ->
                ~ in_code s.
Proof.
        intros H (x & Hx). pose proof setup_sizes as (S0 & S1 & S2 & S3 & S4 & S5).
        unfold in_sec in Hx. destruct x; cbn [op_addr sec_of] in Hx; lia.
Qed.

Lemma setup_pc_int i s :
        (0 < i <= 57)%nat ->
        _pc_addr s = setup_pc i ->
                pc_internal e_static s = true.
Proof.
        intros Hi H. unfold pc_internal, at_label. rewrite H.
        destruct i as [| i]; [lia |].
        do 57 (destruct i as [| i]; [vm_compute; reflexivity |]).
        lia.
Qed.

(* The preconditions of the calls of the file. *)
Lemma setup_pre l sg fs0 fl i s fs :
        G l fs0 fl sg ->
        setup_base l s ->
        setup_pt l sg fs0 fl i s fs ->
        (55 <= i)%nat ->
                fpre (if (i =? 55)%nat then Fsetup else Fpread) s fs
                /\ abi_ra s = (if (i =? 55)%nat then 0x11038 else if (i =? 56)%nat then 0x11058 else 0x11084).
Proof.
        intros HG Hb Hp Hi. pose proof (setup_pt_le _ _ _ _ _ _ _ Hp) as Hi'.
        pose proof (setup_precond l s Hb) as Hpre.
        assert (Hc : i = 55%nat \/ i = 56%nat \/ i = 57%nat) by lia.
        destruct Hc as [-> | [-> | ->]]; cbn [setup_pt] in Hp; cbn [Nat.eqb fpre].
        - destruct Hp as (X1 & _). split; [exact Hpre |]. exact (reg_abi T.x1 _ s X1 ltac:(lia)).
        - destruct Hp as (X10 & X11 & X12 & X1 & Hfs & _).
          destruct (setup_args s 0x100004 1 0 X10 ltac:(lia) X11 ltac:(lia) X12 ltac:(lia)) as (A0 & A1 & _).
          split; [split; [exact Hpre | split; [exact Hfs | rewrite A0, A1; lia]] |].
          exact (reg_abi T.x1 _ s X1 ltac:(lia)).
        - destruct Hp as (X10 & X11 & X12 & X1 & Hn1). pose proof Hn1 as (_ & Hfs & E & _).
          pose proof (setup_sel_G l fs0 fl sg HG E) as Hsel.
          destruct (setup_args s 0x100010 8 (fbyte fl 0 * 2 ^ 3 + 8) X10 ltac:(lia) X11 ltac:(lia)
                  X12 ltac:(lia)) as (A0 & A1 & _).
          split; [split; [exact Hpre | split; [exact Hfs | rewrite A0, A1; lia]] |].
          exact (reg_abi T.x1 _ s X1 ltac:(lia)).
Qed.

(* ========================================================================== *)
(* The contract                                                               *)
(* ========================================================================== *)

Definition setup_C (l : state) (sg : L.state) (s : state) (fs : option bool) (fl : FT.log) : Prop :=
        exists fs0 i,
                G l fs0 fl sg
                /\ setup_base l s
                /\ reg T.PC (setup_pc i) s
                /\ setup_pt l sg fs0 fl i s fs.

Definition setup_MC (l : state) (sg : L.state) (s : state) (fs : option bool) (fl : FT.log) : nat :=
        setup_M s.

Lemma setup_c_entry l sg fs fl :
        _pc_addr l = op_addr Osetup ->
        E_precond e_static l ->
        G l fs fl sg ->
        L.st_arg sg = arg_of Osetup (zt l) ->
                setup_C l sg l fs fl.
Proof.
        intros H0 He HG _. exists fs, 0%nat.
        split; [exact HG |].
        split; [split; [exact H0 | split; [exact He |]] |].
        - split; [exact (proj1 (proj2 He)) |].
          split; [exact (abi_stepcond_refl l) |]. intros a _. reflexivity.
        - split; [exact (pc_reg _ _ H0) |].
          split; [exact (only_refl _ _) | reflexivity].
Qed.

Lemma setup_c_in l sg s fs fl :
        setup_C l sg s fs fl ->
                (in_sec Osetup s \/ fop_at s <> None)
                /\ conf_default s
                /\ code_ok s
                /\ (pc_internal e_static s = true \/ _pc_addr s = op_addr Osetup).
Proof.
        intros (fs0 & i & HG & Hb & Hpc & Hp).
        pose proof (setup_pt_le _ _ _ _ _ _ _ Hp) as Hi.
        pose proof (reg_pc _ _ Hpc (setup_pc_range i)) as E.
        pose proof Hb as (_ & He & Hc & _ & Ho).
        split; [| split; [exact Hc | split; [exact (setup_code_ok l s He Ho) |]]].
        - destruct (Nat.ltb_spec i 55) as [H | H].
          + left. exact (setup_in_sec i s H E).
          + right. rewrite (setup_fop_file i s H E). discriminate.
        - destruct i as [| i].
          + right. exact E.
          + left. exact (setup_pc_int (S i) s ltac:(lia) E).
Qed.

Lemma setup_c_lab l sg s fs fl :
        setup_C l sg s fs fl ->
        _pc_addr s = op_addr Osetup ->
                lab_eq l s.
Proof.
        intros (fs0 & i & HG & Hb & Hpc & Hp) H.
        pose proof (reg_pc _ _ Hpc (setup_pc_range i)) as E. rewrite H in E. cbn [op_addr] in E.
        destruct i as [| i].
        - cbn [setup_pt] in Hp. exact (setup_tk_lab l s (proj1 Hp)).
        - exfalso. unfold setup_pc in E. destruct (Nat.ltb_spec (S i) 55); [lia |].
          destruct (S i =? 55)%nat; lia.
Qed.

Lemma setup_c_file l sg s fs fl y :
        setup_C l sg s fs fl ->
        fop_at s = Some y ->
                fpre y s fs /\ abi_ra s <> _pc_addr s.
Proof.
        intros (fs0 & i & HG & Hb & Hpc & Hp) Hy.
        pose proof (reg_pc _ _ Hpc (setup_pc_range i)) as E.
        destruct (Nat.ltb_spec i 55) as [H | H].
        - rewrite (setup_fop_code s (setup_pc i) Hpc ltac:(rewrite (setup_pc_code i H); lia)) in Hy.
          discriminate Hy.
        - rewrite (setup_fop_file i s H E) in Hy. injection Hy as Hy. subst y.
          destruct (setup_pre l sg fs0 fl i s fs HG Hb Hp H) as (Hpre & Hra).
          split; [exact Hpre |]. rewrite Hra, E, (setup_pc_file i H).
          destruct (i =? 55)%nat; [lia |]. destruct (i =? 56)%nat; lia.
Qed.

Lemma setup_c_enabled l sg s fs fl :
        setup_C l sg s fs fl ->
        in_code s ->
                exists s', exec_eval_step_1 s s' /\ s' <> s.
Proof.
        intros (fs0 & i & HG & Hb & Hpc & Hp) Hin.
        pose proof (reg_pc _ _ Hpc (setup_pc_range i)) as E.
        destruct (Nat.ltb_spec i 55) as [H | H].
        - destruct (proj2 (step_tla s (fun s' => setup_next l sg fs0 fl s s' fs)
                  (setup_step l sg fs0 fl i s fs HG Hb Hpc Hp H))) as (s' & H1 & Hs').
          exists s'. split; [exact H1 |]. intros ->.
          destruct Hs' as [(i' & _ & _ & _ & Hlt) | (Hout & _)].
          + lia.
          + rewrite E, (setup_in_log i H) in Hout. discriminate Hout.
        - exfalso. apply (setup_not_code s); [| exact Hin].
          rewrite E, (setup_pc_file i H). destruct (i =? 55)%nat; [left | right]; reflexivity.
Qed.

Lemma setup_c_reset l sg s fs fl :
        setup_C l sg s fs fl ->
                rec_ok fl (if Z.eqb (_pc_addr s) (op_addr Osetup) then sg else hid Osetup sg).
Proof.
        intros (fs0 & i & HG & _).
        destruct (Z.eqb _ _); [exact (G_rec l fs0 fl sg HG) | exact (G_rec_hid Osetup l fs0 fl sg HG)].
Qed.

Lemma setup_c_step l sg s fs fl s' fs' fl' :
        setup_C l sg s fs fl ->
        STEP s fs fl s' fs' fl' ->
        s' <> s ->
                RET Osetup l sg s s' fs' fl'
                \/ (setup_C l sg s' fs' fl'
                     /\ ((setup_MC l sg s' fs' fl' < setup_MC l sg s fs fl)%nat
                         \/ (exec_eval_step_2 s s' /\ setup_MC l sg s' fs' fl' = setup_MC l sg s fs fl))).
Proof.
        intros (fs0 & i & HG & Hb & Hpc & Hp) (Hs1 & Hs2) _.
        pose proof (setup_pt_le _ _ _ _ _ _ _ Hp) as Hi.
        pose proof (reg_pc _ _ Hpc (setup_pc_range i)) as E.
        unfold setup_MC.
        destruct (Nat.ltb_spec i 55) as [H | H].
        - assert (Hin : in_code s) by (exists Osetup; exact (setup_in_sec i s H E)).
          destruct (Hs1 Hin) as ([H1 | H2] & -> & ->).
          + destruct (proj1 (step_tla s (fun s' => setup_next l sg fs0 fl s s' fs)
                    (setup_step l sg fs0 fl i s fs HG Hb Hpc Hp H)) s' H1)
                    as [(i' & Hb' & Hpc' & Hp' & Hlt) | Hret].
            * right. split; [exists fs0, i'; split; [exact HG | split; [exact Hb' | split; [exact Hpc' | exact Hp']]] |].
              left. exact Hlt.
            * left. exact Hret.
          + right. pose proof (tick_tla s s' H2) as Ht.
            destruct (setup_tick l sg fs0 fl i s s' fs Hb Hpc Hp Ht) as (Hb' & Hpc' & Hp').
            split; [exists fs0, i; split; [exact HG | split; [exact Hb' | split; [exact Hpc' | exact Hp']]] |].
            right. split; [exact H2 | exact (setup_M_tick s s' Ht)].
        - right.
          destruct (setup_pre l sg fs0 fl i s fs HG Hb Hp H) as (Hpre & _).
          pose proof (Hs2 _ (setup_fop_file i s H E) Hpre) as Hf.
          assert (Ha : fl' = fl /\ setup_after l sg fs0 fl s s' fs').
          { assert (Hc : i = 55%nat \/ i = 56%nat \/ i = 57%nat) by lia.
            destruct Hc as [-> | [-> | ->]].
            - exact (setup_f55 l sg fs0 fl s s' fs fs' fl' HG Hb Hpc Hp Hf).
            - exact (setup_f56 l sg fs0 fl s s' fs fs' fl' HG Hb Hpc Hp Hf).
            - exact (setup_f57 l sg fs0 fl s s' fs fs' fl' HG Hb Hpc Hp Hf). }
          destruct Ha as (-> & (i' & Hb' & Hpc' & Hp' & Hlt)).
          split; [exists fs0, i'; split; [exact HG | split; [exact Hb' | split; [exact Hpc' | exact Hp']]] |].
          left. exact Hlt.
Qed.

(* An instruction step moves the PC: to the next point or out of tl_log. *)
Lemma setup_c_move l sg s fs fl s' :
        setup_C l sg s fs fl ->
        in_code s ->
        exec_eval_step_1 s s' ->
                _pc_addr s' <> _pc_addr s.
Proof.
        intros (fs0 & i & HG & Hb & Hpc & Hp) Hin H1 Ep.
        pose proof (reg_pc _ _ Hpc (setup_pc_range i)) as E.
        destruct (Nat.ltb_spec i 55) as [H | H].
        - destruct (proj1 (step_tla s (fun s' => setup_next l sg fs0 fl s s' fs)
                  (setup_step l sg fs0 fl i s fs HG Hb Hpc Hp H)) s' H1)
                  as [(i' & _ & _ & _ & Hlt) | (Hout & _)].
          + assert (Hf : fop_at s' = fop_at s) by (unfold fop_at; rewrite Ep; reflexivity).
            assert (Hm : setup_M s' = setup_M s).
            { unfold setup_M. rewrite Hf, (setup_fop_code s (setup_pc i) Hpc
                      ltac:(rewrite (setup_pc_code i H); lia)), Ep. reflexivity. }
            lia.
          + rewrite Ep, E, (setup_in_log i H) in Hout. discriminate Hout.
        - apply (setup_not_code s); [| exact Hin].
          rewrite E, (setup_pc_file i H). destruct (i =? 55)%nat; [left | right]; reflexivity.
Qed.

Lemma setup_c_abi l sg s fs fl :
        setup_C l sg s fs fl ->
                abi_stepcond l s.
Proof.
        intros (fs0 & i & _ & (_ & _ & _ & H & _) & _). exact H.
Qed.

Definition contract_setup : contract Osetup :=
        {| C := setup_C ;
           M := setup_MC ;
           c_entry := setup_c_entry ;
           c_in := setup_c_in ;
           c_lab := setup_c_lab ;
           c_file := setup_c_file ;
           c_enabled := setup_c_enabled ;
           c_reset := setup_c_reset ;
           c_step := setup_c_step ;
           c_move := setup_c_move ;
           c_abi := setup_c_abi |}.
