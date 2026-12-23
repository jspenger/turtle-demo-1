(* SPDX-License-Identifier: NoAssertionLicense *)
(* GENERATED_BY_AI: CLAUDE_FABLE_5_2 OR OPUS_5_5 *)

(* The contract of tl_log_flush. *)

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
Require Import turtle.demo.log.gen.ins_flush_0.
Require Import turtle.demo.log.gen.ins_flush_1.
Require Import turtle.demo.log.gen.ins_flush_2.
Require Import turtle.demo.log.gen.ins_flush_3.
Require Import turtle.demo.log.gen.ins_flush_4.
Require Import turtle.demo.log.gen.ins_flush_5.
Require Import turtle.demo.log.gen.ins_flush_6.
Require Import turtle.demo.log.gen.ins_flush_7.

Module T := rv64d_types.
Module L := turtle.demo.log.tl_log_spec_tla.
Module FT := turtle.demo.log.tl_file_spec_tla.
Module FG := turtle.demo.log.tl_file_spec.

#[local] Open Scope Z_scope.

(* ========================================================================== *)
(* Memory                                                                     *)
(* ========================================================================== *)

(* The memory of `s` is that of `l` outside the data of tl_log. *)
Definition flush_out (l s : state) : Prop :=
        forall a, in_tl (definitions.bv_unsigned a) = false -> st_mem s a = st_mem l a.

(* The bytes 0 to 23 of the data of tl_log are those of `l`. *)
Definition flush_lo24 (l : state) (m : memory) : Prop :=
        forall a, 0x100000 <= a < 0x100018 -> mb m a = mb (st_mem l) a.

(* The saved return address. *)
Definition flush_ra (l : state) (m : memory) : Prop :=
        mw m 0x100018 = abi_ra l mod 2 ^ 32
        /\ mw m 0x10001c = abi_ra l / 2 ^ 32.

Lemma flush_pa_range (a : rv64d_types.Arch.pa) :
        0 <= definitions.bv_unsigned a < 2 ^ 64.
Proof.
        exact (definitions.bv_unsigned_in_range _ a).
Qed.

Lemma flush_write_out m a v x :
        0x100000 <= a ->
        a + 4 <= 0x100030 ->
        in_tl (definitions.bv_unsigned x) = false ->
                _mem_write m (definitions.Z_to_bv 64 a) 4 v x = m x.
Proof.
        intros H1 H2 Hx. unfold in_tl, TL in Hx.
        pose proof (flush_pa_range x) as Hr.
        assert (Ho : definitions.bv_unsigned x < a \/ a + 4 <= definitions.bv_unsigned x).
        { apply andb_false_iff in Hx. destruct Hx as [Hx | Hx];
                  [apply Z.leb_gt in Hx | apply Z.ltb_ge in Hx]; lia. }
        pose proof (mem_write_out m a v (definitions.bv_unsigned x) ltac:(lia) ltac:(lia) Hr Ho) as H.
        unfold mb in H. rewrite definitions.Z_to_bv_bv_unsigned in H.
        apply definitions.bv_eq. exact H.
Qed.

Lemma flush_out_store l s s' a v :
        0x100000 <= a ->
        a + 4 <= 0x100030 ->
        flush_out l s ->
        st_mem s' = _mem_write (st_mem s) (definitions.Z_to_bv 64 a) 4 v ->
                flush_out l s'.
Proof.
        intros H1 H2 Ho Hm x Hx. rewrite Hm, (flush_write_out _ _ _ _ H1 H2 Hx). exact (Ho x Hx).
Qed.

Lemma flush_out_mem l s s' :
        flush_out l s ->
        st_mem s' = st_mem s ->
                flush_out l s'.
Proof.
        intros Ho Hm x Hx. rewrite Hm. exact (Ho x Hx).
Qed.

Lemma flush_lo24_store l m a v :
        0x100018 <= a ->
        a + 4 <= 2 ^ 64 ->
        flush_lo24 l m ->
                flush_lo24 l (_mem_write m (definitions.Z_to_bv 64 a) 4 v).
Proof.
        intros H1 H2 Ho x Hx. rewrite mb_write_other by lia. exact (Ho x Hx).
Qed.


(* The code of tl_log stays where the memory below the data stays. *)
Lemma flush_text_kept stmnts addr s s' :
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
            { intros a Ha. apply Hm. pose proof (flush_pa_range a). lia. }
            pose proof (mem_word_kept TL (2 ^ 64) addr _ s s' Hk H0
                    ltac:(unfold TL in *; lia) ltac:(unfold TL in *; lia) Hw) as Hw'.
            unfold mem_word in Hw'. unfold st_mem_read. rewrite Hw'.
            apply definitions.Z_to_bv_bv_unsigned.
Qed.

Lemma flush_src_kept sec addr s s' :
        (forall a, definitions.bv_unsigned a < TL -> st_mem s' a = st_mem s a) ->
        0 <= addr ->
        addr + _section_size sec <= TL ->
        exec_init_src_1 sec addr s ->
                exec_init_src_1 sec addr s'.
Proof.
        intros Hm H0 H1. destruct sec as [l | l]; cbn [exec_init_src_1 _section_size] in *.
        - apply flush_text_kept; [exact Hm | exact H0 | lia].
        - apply init_s_data_bytes; [lia | unfold TL in H1; lia |].
          intros a Ha. apply Hm. lia.
Qed.

Lemma flush_code_ok l s :
        E_precond e_static l ->
        flush_out l s ->
                code_ok s.
Proof.
        intros He Ho.
        destruct He as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & C0 & C1 & C2 & C3 & C4 & C5).
        assert (Hm : forall a, definitions.bv_unsigned a < TL -> st_mem s a = st_mem l a).
        { intros a Ha. apply Ho. unfold in_tl. apply andb_false_iff. left. apply Z.leb_gt. exact Ha. }
        unfold code_ok.
        split; [| split; [| split; [| split; [| split]]]];
                (apply (flush_src_kept _ _ l s Hm); [lia | vm_compute; congruence | assumption]).
Qed.

(* ========================================================================== *)
(* Regs                                                                       *)
(* ========================================================================== *)

Lemma flush_reg_eqm r v v' s :
        v mod 2 ^ 64 = v' mod 2 ^ 64 ->
        reg r v s ->
                reg r v' s.
Proof.
        unfold reg. intros E H. rewrite H. apply definitions.bv_eq.
        rewrite !definitions.Z_to_bv_unsigned. unfold definitions.bv_wrap, definitions.bv_modulus.
        change (2 ^ Z.of_N 64) with (2 ^ 64). exact E.
Qed.

Lemma flush_signed_reg r v s :
        reg r v s ->
        - 2 ^ 63 <= v < 2 ^ 63 ->
                _state_regs_to_signed_z s r = v.
Proof.
        unfold reg, _state_regs_to_signed_z, st_regs_read, _regs_read. intros H Hv. rewrite H.
        rewrite definitions.Z_to_bv_signed. apply definitions.bv_swrap_small.
        replace (definitions.bv_half_modulus 64) with (2 ^ 63) by reflexivity. lia.
Qed.

Lemma flush_reg_signed r s :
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
Lemma flush_sext (v : Z) :
        0 <= v < 2 ^ 31 ->
                (if v <? 2 ^ 31 then v else v - 2 ^ 32) = v.
Proof.
        intros H. destruct (Z.ltb_spec v (2 ^ 31)); lia.
Qed.

(* A word read by `lw`, then shifted to the high half. *)
Lemma flush_sext_hi (v : Z) :
        0 <= v < 2 ^ 32 ->
                ((if v <? 2 ^ 31 then v else v - 2 ^ 32) mod 2 ^ 64) * 2 ^ 32 mod 2 ^ 64
                        = (v * 2 ^ 32) mod 2 ^ 64.
Proof.
        intros H. rewrite Z.mul_mod_idemp_l by lia.
        destruct (Z.ltb_spec v (2 ^ 31)); [reflexivity |].
        replace ((v - 2 ^ 32) * 2 ^ 32) with (v * 2 ^ 32 + (-1) * 2 ^ 64) by ring.
        apply Z_mod_plus_full.
Qed.

Lemma flush_lor (x y k : Z) :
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

Lemma flush_ra_split (a : Z) :
        0 <= a < 2 ^ 64 ->
                Z.lor (a mod 2 ^ 32) (a / 2 ^ 32 * 2 ^ 32) = a.
Proof.
        intros H. rewrite flush_lor.
        - pose proof (Z.div_mod a (2 ^ 32) ltac:(lia)). lia.
        - lia.
        - apply Z.mod_pos_bound. lia.
        - apply Z.div_pos; lia.
Qed.


(* ========================================================================== *)
(* The step of the conf and the kept regs                                     *)
(* ========================================================================== *)

(* What holds in every state of a call: the label, the conf, the kept
        regs, the memory outside the data of tl_log. *)
Definition flush_base (l s : state) : Prop :=
        _pc_addr l = 0x12000
        /\ E_precond e_static l
        /\ conf_default s
        /\ abi_stepcond l s
        /\ flush_out l s.

Lemma flush_base_only L l s s' :
        only L s s' ->
        flush_base l s ->
        forallb (fun r => negb (reg_in L r)) (abi_keep_regs ++ preserve_conf_regs) = true ->
                flush_base l s'.
Proof.
        intros Ho (H0 & H1 & H2 & H3 & H4) Hf.
        pose proof (abi_stepcond_only L s s' Hf Ho) as Ha.
        split; [exact H0 |]. split; [exact H1 |].
        split; [exact (conf_keep s s' (proj2 Ha) H2) |].
        split; [exact (abi_stepcond_trans _ _ _ H3 Ha) |].
        exact (flush_out_mem l s s' H4 (proj1 Ho)).
Qed.

Lemma flush_base_store L l s s' a v :
        only L (Build_state (st_regs s) (_mem_write (st_mem s) (definitions.Z_to_bv 64 a) 4 v)) s' ->
        flush_base l s ->
        forallb (fun r => negb (reg_in L r)) (abi_keep_regs ++ preserve_conf_regs) = true ->
        0x100000 <= a ->
        a + 4 <= 0x100030 ->
                flush_base l s'.
Proof.
        intros Ho (H0 & H1 & H2 & H3 & H4) Hf Ha1 Ha2.
        pose proof (abi_stepcond_only L _ s' Hf Ho) as Ha.
        split; [exact H0 |]. split; [exact H1 |].
        split; [exact (conf_keep _ s' (proj2 Ha) H2) |].
        split; [exact (abi_stepcond_trans _ _ _ H3 Ha) |].
        exact (flush_out_store l s s' a v Ha1 Ha2 H4 (proj1 Ho)).
Qed.

Lemma flush_base_elp L l s s' :
        only L s s' ->
        T.register_lookup (T.R_bitvector_1 T.elp) (st_regs s') = Values.mword_of_int 0 ->
        flush_base l s ->
        forallb (fun r => negb (reg_in L r)) (abi_keep_regs ++ preserve_conf_regs_elp) = true ->
                flush_base l s'.
Proof.
        intros Ho He (H0 & H1 & H2 & H3 & H4) Hf.
        rewrite forallb_app, andb_true_iff in Hf. destruct Hf as (Hk & Hc).
        assert (Hp : preserve_conf s s').
        { apply (preserve_conf_only_elp L s s' Hc Ho). rewrite He. symmetry.
          destruct H2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E & _). exact E. }
        assert (Ha : abi_stepcond s s').
        { split; [| exact Hp].
          rewrite forallb_forall in Hk.
          assert (Hr : forall r, In r abi_keep_regs ->
                  T.register_lookup r (st_regs s') = T.register_lookup r (st_regs s)).
          { intros r Hin. apply (proj2 Ho). specialize (Hk r Hin).
            destruct (reg_in L r); [discriminate Hk | reflexivity]. }
          unfold abi_stepcond_preserve_regs, _state_regs_to_bv, st_regs_read, _regs_read.
          rewrite !Hr by (cbn; tauto). repeat split. }
        split; [exact H0 |]. split; [exact H1 |].
        split; [exact (conf_keep s s' Hp H2) |].
        split; [exact (abi_stepcond_trans _ _ _ H3 Ha) |].
        exact (flush_out_mem l s s' H4 (proj1 Ho)).
Qed.

Lemma flush_base_ret l s s' :
        abi_stepcond s s' ->
        st_mem s = st_mem s' ->
        flush_base l s ->
                flush_base l s'.
Proof.
        intros Ha Hm (H0 & H1 & H2 & H3 & H4).
        split; [exact H0 |]. split; [exact H1 |].
        split; [exact (conf_keep s s' (proj2 Ha) H2) |].
        split; [exact (abi_stepcond_trans _ _ _ H3 Ha) |].
        exact (flush_out_mem l s s' H4 (eq_sym Hm)).
Qed.

Lemma flush_precond l s :
        flush_base l s ->
                abi_precond s.
Proof.
        intros (_ & (Hp & _) & _ & ((H2 & _) & _) & _).
        unfold abi_precond, abi_sp, _state_regs_to_z in *.
        unfold _state_regs_to_bv in H2. rewrite <- H2. exact Hp.
Qed.

(* The clock. *)
Definition flush_tk : list T.register :=
        T.R_bitvector_64 T.mcycle :: T.R_bitvector_64 T.mtime :: nil.

Lemma flush_tk_trans l s s' :
        only flush_tk l s ->
        only flush_tk s s' ->
                only flush_tk l s'.
Proof.
        intros (H1 & H2) (H3 & H4). split; [congruence |].
        intros r Hr. rewrite (H4 r Hr). exact (H2 r Hr).
Qed.

Lemma flush_tk_lab l s :
        only flush_tk l s ->
                lab_eq l s.
Proof.
        intros H. pose proof (abi_stepcond_only flush_tk l s eq_refl H) as Ha.
        split; [exact Ha |]. split; [exact (abi_stepcond_sym _ _ Ha) |].
        split; [exact (proj1 H) |].
        unfold abi_ra, abi_arg0, abi_arg1, abi_a0, abi_a1, abi_signed_arg2, abi_signed_a2,
                _state_regs_to_z, _state_regs_to_signed_z, st_regs_read, _regs_read.
        rewrite !(proj2 H) by reflexivity. repeat split.
Qed.

(* ========================================================================== *)
(* The file                                                                   *)
(* ========================================================================== *)

Lemma flush_if_true {A : Type} (c : bool) (x y : A) :
        c = true -> (if c then x else y) = x.
Proof.
        intros ->. reflexivity.
Qed.

Lemma flush_if_false {A : Type} (c : bool) (x y : A) :
        c = false -> (if c then x else y) = y.
Proof.
        intros ->. reflexivity.
Qed.

(* The slot `k` of the file: clean, with the marks `lo` and `hi`. *)
Definition flush_slot (fl : FT.log) (k lo hi : Z) : Prop :=
        (forall i, 0 <= i < 8 -> fclean fl (8 + 8 * k + i) /\ 0 <= fbyte fl (8 + 8 * k + i) < 256)
        /\ fword fl (8 + 8 * k) = lo
        /\ fword fl (12 + 8 * k) = hi.

Lemma flush_fmarks_slot fl lo hi :
        fmarks fl lo hi <->
                (fbyte fl 0 = 0 \/ fbyte fl 0 = 1) /\ fclean fl 0 /\ flush_slot fl (fbyte fl 0) lo hi.
Proof.
        unfold fmarks, flush_slot. cbv zeta. tauto.
Qed.

Lemma flush_slot_same fl fl' k lo hi :
        (forall o, 8 + 8 * k <= o < 16 + 8 * k -> FT.log_find fl' o = FT.log_find fl o) ->
        flush_slot fl k lo hi ->
                flush_slot fl' k lo hi.
Proof.
        intros E (Hc & Hlo & Hhi). split; [| split].
        - intros i Hi. unfold fclean, fbyte in *. rewrite E by lia. exact (Hc i Hi).
        - unfold fword, fbyte in *. rewrite !E by lia. exact Hlo.
        - unfold fword, fbyte in *. rewrite !E by lia. exact Hhi.
Qed.

Lemma flush_fring_same fl fl' sg lo hi :
        (forall o, FT.log_find fl' (ring o) = FT.log_find fl (ring o)) ->
        fring fl sg lo hi ->
                fring fl' sg lo hi.
Proof.
        intros E H o Ho. unfold fclean, fbyte. rewrite E. exact (H o Ho).
Qed.

Lemma flush_ring_ge o :
        RING <= ring o.
Proof.
        unfold ring. pose proof (Z.mod_pos_bound o RING ltac:(unfold RING; lia)). lia.
Qed.

(* The first entries that are clean stay. *)
Definition flush_keep (fl fl' : FT.log) : Prop :=
        forall o, fclean fl o -> FT.log_find fl' o = FT.log_find fl o.

Lemma flush_slot_keep fl fl' k lo hi :
        flush_keep fl fl' ->
        flush_slot fl k lo hi ->
                flush_slot fl' k lo hi.
Proof.
        intros Hk H. apply (flush_slot_same fl); [| exact H].
        intros o Ho. apply Hk. destruct H as (Hc & _).
        replace o with (8 + 8 * k + (o - (8 + 8 * k))) by ring. apply Hc. lia.
Qed.

Lemma flush_fmarks_keep fl fl' lo hi :
        flush_keep fl fl' ->
        fmarks fl lo hi ->
                fmarks fl' lo hi.
Proof.
        intros Hk H. apply flush_fmarks_slot in H. destruct H as (Hs & Hc & Hl).
        pose proof (Hk 0 Hc) as E.
        apply flush_fmarks_slot. unfold fclean, fbyte in *. rewrite E.
        split; [exact Hs |]. split; [exact Hc |]. exact (flush_slot_keep fl fl' _ lo hi Hk Hl).
Qed.

Lemma flush_fring_keep fl fl' sg lo hi :
        flush_keep fl fl' ->
        fring fl sg lo hi ->
                fring fl' sg lo hi.
Proof.
        intros Hk H o Ho. destruct (H o Ho) as (Hc & Hb). pose proof (Hk _ Hc) as E.
        unfold fclean, fbyte in *. rewrite E. split; assumption.
Qed.

Lemma flush_fring_sub fl sg lo hi lo' hi' :
        lo <= lo' ->
        hi' <= hi ->
        fring fl sg lo hi ->
                fring fl sg lo' hi'.
Proof.
        intros H1 H2 H o Ho. apply H. lia.
Qed.

Lemma flush_lbyte_log sg sg' o :
        L.st_log sg' = L.st_log sg ->
                lbyte sg' o = lbyte sg o.
Proof.
        intros E. unfold lbyte, L.log_nxt. rewrite E. reflexivity.
Qed.

Lemma flush_fring_log fl sg sg' lo hi :
        L.st_log sg' = L.st_log sg ->
        fring fl sg lo hi ->
                fring fl sg' lo hi.
Proof.
        intros E H o Ho. rewrite (flush_lbyte_log sg sg' o E). exact (H o Ho).
Qed.

Lemma flush_sync_keep fl st :
        flush_keep fl (FT.log_replace_dirty_with_new_status fl st).
Proof.
        intros o Hc. rewrite find_sync. unfold fclean in Hc. rewrite Hc. reflexivity.
Qed.

Lemma flush_reset_keep fl l' :
        FT.fs_op_reset fl l' ->
                flush_keep fl l'.
Proof.
        intros H o Hc. exact (reset_find_clean fl l' o H Hc).
Qed.

(* A sync that succeeds cleans the first entry that is not undef. *)
Lemma flush_sync_clean_find fl o :
        FT.le_status (FT.log_find fl o) <> FT.les_undef ->
                fclean (FT.log_replace_dirty_with_new_status fl FT.les_clean) o
                /\ fbyte (FT.log_replace_dirty_with_new_status fl FT.les_clean) o = fbyte fl o.
Proof.
        intros H. unfold fclean, fbyte. rewrite find_sync.
        destruct (FT.log_find fl o) as [off st b]. cbn [FT.le_status FT.le_byte] in *.
        destruct st; cbn; [split; reflexivity | split; reflexivity | contradiction].
Qed.

Lemma flush_mem_bytes_length s a n :
        0 <= n ->
                Z.of_nat (List.length (FG._mem_bytes s a n)) = n.
Proof.
        intros H. unfold FG._mem_bytes. rewrite length_map, length_seq. lia.
Qed.

Lemma flush_nth_map_lt {A B : Type} (f : A -> B) l i d a :
        (i < List.length l)%nat ->
                nth i (map f l) d = f (nth i l a).
Proof.
        intros H. rewrite (nth_indep _ d (f a)) by (rewrite length_map; exact H). apply map_nth.
Qed.

Lemma flush_mem_bytes_nth s a n i :
        0 <= i < n ->
                nth (Z.to_nat i) (FG._mem_bytes s a n) 0 = mb (st_mem s) (a + i).
Proof.
        intros Hi. unfold FG._mem_bytes. cbv zeta.
        rewrite (flush_nth_map_lt _ _ _ _ 0%nat) by (rewrite length_seq; lia).
        rewrite seq_nth by lia. unfold mb.
        rewrite Nat.add_0_l, Z2Nat.id by lia. reflexivity.
Qed.

Lemma flush_mem_bytes_1 s a :
        FG._mem_bytes s a 1 = mb (st_mem s) a :: nil.
Proof.
        unfold FG._mem_bytes, mb. cbv zeta. change (Z.to_nat 1) with 1%nat.
        cbn [seq map]. change (Z.of_nat 0) with 0. rewrite Z.add_0_r. reflexivity.
Qed.

Ltac flush_bfalse :=
        apply andb_false_iff; rewrite ?Z.leb_gt, ?Z.ltb_ge; lia.

(* A write leaves the first entries outside its bytes. *)
Lemma flush_pw_out fl bytes off r fl' o :
        FT.fs_op_pwrite fl bytes off r fl' ->
        (o < off \/ off + Z.of_nat (List.length bytes) <= o) ->
                FT.log_find fl' o = FT.log_find fl o.
Proof.
        unfold FT.fs_op_pwrite. cbv zeta. intros [(Hr & _ & ->) | (_ & ->)] Ho.
        - rewrite !find_pwrite, length_skipn, length_firstn.
          rewrite flush_if_false, flush_if_false; [reflexivity | flush_bfalse | flush_bfalse].
        - rewrite find_pwrite, flush_if_false; [reflexivity | flush_bfalse].
Qed.

(* A write of all its bytes: dirty entries. *)
Lemma flush_pw_full fl bytes off fl' i :
        FT.fs_op_pwrite fl bytes off (Z.of_nat (List.length bytes)) fl' ->
        0 <= i < Z.of_nat (List.length bytes) ->
                FT.log_find fl' (off + i)
                        = FT.Build_log_entry (off + i) FT.les_dirty (nth (Z.to_nat i) bytes 0).
Proof.
        unfold FT.fs_op_pwrite. cbv zeta. intros [(Hr & _ & ->) | (Hr & _)] Hi; [| lia].
        rewrite Nat2Z.id, skipn_all, firstn_all. cbn [FT._fs_op_pwrite_le_list app].
        rewrite find_pwrite, flush_if_true.
        - replace (off + i - off) with i by ring. reflexivity.
        - apply andb_true_iff. rewrite Z.leb_le, Z.ltb_lt. lia.
Qed.

Lemma flush_find_cons e fl o :
        FT.log_find (e :: fl) o = if o =? FT.le_offset e then e else FT.log_find fl o.
Proof.
        unfold FT.log_find. cbn [find]. destruct (o =? FT.le_offset e); reflexivity.
Qed.

Lemma flush_cands_clean_all fl o le :
        In le (cands fl o) ->
                FT.le_status le = FT.les_clean.
Proof.
        induction fl as [| e t IH]; cbn [cands].
        - intros [<- | []]. reflexivity.
        - destruct (o =? FT.le_offset e).
          + destruct (FT.le_status e) eqn:E; cbn [In]; intros H.
            * destruct H as [<- | []]. exact E.
            * destruct H as [<- | H]; [reflexivity | exact (IH H)].
            * destruct H as [<- | H]; [reflexivity | exact (IH H)].
          + exact IH.
Qed.

Lemma flush_fword_mw fl m o a :
        (forall j, 0 <= j < 4 -> fbyte fl (o + j) = mb m (a + j)) ->
                fword fl o = mw m a.
Proof.
        intros H. pose proof (H 0 ltac:(lia)) as H0. rewrite !Z.add_0_r in H0.
        unfold fword, mw. rewrite H0, (H 1), (H 2), (H 3) by lia. reflexivity.
Qed.

(* ========================================================================== *)
(* The file in the phases of a flush                                          *)
(* ========================================================================== *)

(* The old marks: selector, slot and ring as at the call. *)
Definition flush_f_old (sg : L.state) (fl : FT.log) : Prop :=
        fmarks fl (L.st_dur_lo sg) (L.st_dur_hi sg)
        /\ fring fl sg (L.st_dur_lo sg) (L.st_dur_hi sg).

(* Before the write of the new slot. *)
Definition flush_f_0 (sg : L.state) (sel : Z) (fl : FT.log) : Prop :=
        flush_f_old sg fl
        /\ fbyte fl 0 = sel
        /\ (forall o, L.st_dur_hi sg <= o < L.log_nxt sg ->
                FT.le_status (FT.log_find fl (ring o)) <> FT.les_undef
                /\ fbyte fl (ring o) = lbyte sg o).

(* The new slot written, not synced. *)
Definition flush_f_1 (sg : L.state) (sel : Z) (m : memory) (fl : FT.log) : Prop :=
        flush_f_0 sg sel fl
        /\ (forall i, 0 <= i < 8 ->
                FT.le_status (FT.log_find fl (16 - sel * 2 ^ 3 + i)) <> FT.les_undef
                /\ fbyte fl (16 - sel * 2 ^ 3 + i) = mb m (0x100008 + i)).

(* Synced: both slots and the ring clean, the selector old. *)
Definition flush_f_2 (sg : L.state) (sel : Z) (fl : FT.log) : Prop :=
        fbyte fl 0 = sel
        /\ fclean fl 0
        /\ flush_slot fl sel (L.st_dur_lo sg) (L.st_dur_hi sg)
        /\ flush_slot fl (1 - sel) (L.st_truncate_offset sg) (L.log_nxt sg)
        /\ fring fl sg (L.st_dur_lo sg) (L.log_nxt sg).

(* The selector old or new. *)
Definition flush_f_mix (sg : L.state) (sel : Z) (fl : FT.log) : Prop :=
        (forall le, In le (cands fl 0) -> FT.le_byte le = sel \/ FT.le_byte le = 1 - sel)
        /\ flush_slot fl sel (L.st_dur_lo sg) (L.st_dur_hi sg)
        /\ flush_slot fl (1 - sel) (L.st_truncate_offset sg) (L.log_nxt sg)
        /\ fring fl sg (L.st_dur_lo sg) (L.log_nxt sg).

(* The new selector written, not synced. *)
Definition flush_f_3 (sg : L.state) (sel : Z) (fl : FT.log) : Prop :=
        flush_f_mix sg sel fl
        /\ FT.le_status (FT.log_find fl 0) <> FT.les_undef
        /\ fbyte fl 0 = 1 - sel.

(* The new marks. *)
Definition flush_f_4 (sg : L.state) (sel : Z) (fl : FT.log) : Prop :=
        fmarks fl (L.st_truncate_offset sg) (L.log_nxt sg)
        /\ fring fl sg (L.st_truncate_offset sg) (L.log_nxt sg)
        /\ fbyte fl 0 = 1 - sel.

Lemma flush_f0_same sg sel fl fl' :
        (sel = 0 \/ sel = 1) ->
        (forall o, (o = 0 \/ 8 + 8 * sel <= o < 16 + 8 * sel \/ RING <= o) ->
                FT.log_find fl' o = FT.log_find fl o) ->
        flush_f_0 sg sel fl ->
                flush_f_0 sg sel fl'.
Proof.
        intros Hs E ((Hm & Hf) & H0 & Ht).
        assert (Er : forall o, FT.log_find fl' (ring o) = FT.log_find fl (ring o))
                by (intros o; apply E; right; right; apply flush_ring_ge).
        assert (E0 : FT.log_find fl' 0 = FT.log_find fl 0) by (apply E; left; reflexivity).
        apply flush_fmarks_slot in Hm. destruct Hm as (Hs' & Hc & Hl).
        split; [split |].
        - apply flush_fmarks_slot. unfold fclean, fbyte in *. rewrite E0.
          split; [exact Hs' |]. split; [exact Hc |].
          apply (flush_slot_same fl); [| exact Hl]. intros o Ho. apply E. right; left. rewrite H0 in Ho. lia.
        - exact (flush_fring_same _ _ _ _ _ Er Hf).
        - split; [unfold fbyte; rewrite E0; exact H0 |].
          intros o Ho. unfold fbyte. rewrite Er. exact (Ht o Ho).
Qed.

(* The write of the new slot. *)
Lemma flush_t1 sg sel s fl fl' r :
        (sel = 0 \/ sel = 1) ->
        flush_f_0 sg sel fl ->
        FT.fs_op_pwrite fl (FG._mem_bytes s (0x100000 + 8) 8) (16 - sel * 2 ^ 3) r fl' ->
                (r = 8 /\ flush_f_1 sg sel (st_mem s) fl') \/ (r <> 8 /\ flush_f_old sg fl').
Proof.
        intros Hs H0 Hw.
        assert (Hn : Z.of_nat (List.length (FG._mem_bytes s (0x100000 + 8) 8)) = 8)
                by (apply flush_mem_bytes_length; lia).
        assert (H0' : flush_f_0 sg sel fl').
        { apply (flush_f0_same sg sel fl fl' Hs); [| exact H0].
          intros o Ho. apply (flush_pw_out _ _ _ _ _ o Hw). rewrite Hn.
          unfold RING in Ho. destruct Hs as [-> | ->]; lia. }
        destruct (Z.eq_dec r 8) as [-> | Hr].
        - left. split; [reflexivity |]. split; [exact H0' |].
          assert (Hw' : FT.fs_op_pwrite fl (FG._mem_bytes s (0x100000 + 8) 8) (16 - sel * 2 ^ 3)
                  (Z.of_nat (List.length (FG._mem_bytes s (0x100000 + 8) 8))) fl')
                  by (rewrite Hn; exact Hw).
          intros i Hi. unfold fbyte.
          rewrite (flush_pw_full _ _ _ _ i Hw') by (rewrite Hn; lia). cbn [FT.le_status FT.le_byte].
          split; [discriminate |].
          rewrite flush_mem_bytes_nth by lia. reflexivity.
        - right. split; [exact Hr | exact (proj1 H0')].
Qed.

(* The first sync. *)
Lemma flush_t2 sg sel m fl fl' r :
        (sel = 0 \/ sel = 1) ->
        mw m 0x100008 = L.st_truncate_offset sg ->
        mw m 0x10000c = L.log_nxt sg ->
        flush_f_1 sg sel m fl ->
        FT.fs_op_fdatasync fl r fl' ->
                (r = 0 /\ flush_f_2 sg sel fl') \/ (r <> 0 /\ flush_f_old sg fl').
Proof.
        intros Hs H8 H12 (((Hm & Hf) & H0 & Ht) & H1) [(-> & ->) | (-> & ->)].
        - left. split; [reflexivity |].
          pose proof (flush_sync_keep fl FT.les_clean) as K.
          pose proof (proj1 (flush_fmarks_slot _ _ _) Hm) as (_ & Hc0 & Hl0).
          pose proof (K 0 Hc0) as E0.
          assert (Hb : forall i, 0 <= i < 8 ->
                  fclean (FT.log_replace_dirty_with_new_status fl FT.les_clean) (16 - sel * 2 ^ 3 + i)
                  /\ fbyte (FT.log_replace_dirty_with_new_status fl FT.les_clean) (16 - sel * 2 ^ 3 + i)
                          = mb m (0x100008 + i)).
          { intros i Hi. destruct (H1 i Hi) as (Hu & Hy).
            destruct (flush_sync_clean_find fl _ Hu) as (Hc & Hy').
            rewrite Hy', Hy. split; [exact Hc | reflexivity]. }
          split; [unfold fbyte; rewrite E0; exact H0 |].
          split; [unfold fclean; rewrite E0; exact Hc0 |].
          split; [rewrite H0 in Hl0; exact (flush_slot_keep _ _ _ _ _ K Hl0) |].
          split; [split; [| split] |].
          + intros i Hi. replace (8 + 8 * (1 - sel) + i) with (16 - sel * 2 ^ 3 + i) by lia.
            destruct (Hb i Hi) as (Hc & Hy). split; [exact Hc |]. rewrite Hy. apply mb_range.
          + rewrite <- H8. apply flush_fword_mw. intros j Hj.
            replace (8 + 8 * (1 - sel) + j) with (16 - sel * 2 ^ 3 + j) by lia.
            exact (proj2 (Hb j ltac:(lia))).
          + rewrite <- H12. apply flush_fword_mw. intros j Hj.
            replace (12 + 8 * (1 - sel) + j) with (16 - sel * 2 ^ 3 + (4 + j)) by lia.
            rewrite (proj2 (Hb (4 + j) ltac:(lia))). f_equal. lia.
          + intros o Ho. destruct (Z.lt_ge_cases o (L.st_dur_hi sg)) as [Hlt | Hge].
            * exact (flush_fring_keep _ _ _ _ _ K Hf o ltac:(lia)).
            * destruct (Ht o ltac:(lia)) as (Hu & Hy).
              destruct (flush_sync_clean_find fl _ Hu) as (Hc & Hy').
              split; [exact Hc | rewrite Hy'; exact Hy].
        - right. split; [discriminate |].
          split; [exact (flush_fmarks_keep _ _ _ _ (flush_sync_keep fl _) Hm)
                 | exact (flush_fring_keep _ _ _ _ _ (flush_sync_keep fl _) Hf)].
Qed.

(* The new selector in front of a log of `f_2`. *)
Lemma flush_t3_cons sg sel fl st :
        (sel = 0 \/ sel = 1) ->
        st <> FT.les_clean ->
        flush_f_2 sg sel fl ->
                flush_f_mix sg sel (FT.Build_log_entry 0 st (1 - sel) :: fl)
                /\ FT.log_find (FT.Build_log_entry 0 st (1 - sel) :: fl) 0 = FT.Build_log_entry 0 st (1 - sel).
Proof.
        intros Hs Hst (H0 & Hc0 & Hl0 & Hl1 & Hf).
        assert (E : forall o, o <> 0 ->
                FT.log_find (FT.Build_log_entry 0 st (1 - sel) :: fl) o = FT.log_find fl o).
        { intros o Ho. rewrite flush_find_cons. cbn [FT.le_offset]. rewrite flush_if_false; [reflexivity |].
          apply Z.eqb_neq. exact Ho. }
        split; [split; [| split; [| split]] |].
        - cbn [cands FT.le_offset FT.le_status]. rewrite Z.eqb_refl.
          rewrite (cands_clean fl 0 Hc0).
          intros le Hin. destruct st; [contradiction | |];
                  (destruct Hin as [<- | [<- | []]]; [right; reflexivity | left; exact H0]).
        - apply (flush_slot_same fl); [| exact Hl0]. intros o Ho. apply E. lia.
        - apply (flush_slot_same fl); [| exact Hl1]. intros o Ho. apply E. lia.
        - apply (flush_fring_same fl); [| exact Hf]. intros o. apply E. pose proof (flush_ring_ge o). unfold RING in *. lia.
        - rewrite flush_find_cons. cbn [FT.le_offset]. rewrite Z.eqb_refl. reflexivity.
Qed.

(* The write of the new selector. *)
Lemma flush_t3 sg sel s fl fl' r :
        (sel = 0 \/ sel = 1) ->
        mw (st_mem s) 0x100004 = 1 - sel ->
        flush_f_2 sg sel fl ->
        FT.fs_op_pwrite fl (FG._mem_bytes s (0x100000 + 4) 1) 0 r fl' ->
                (r = 1 /\ flush_f_3 sg sel fl') \/ (r <> 1 /\ flush_f_mix sg sel fl').
Proof.
        intros Hs H4 H2 Hw. rewrite flush_mem_bytes_1 in Hw.
        assert (Hb : mb (st_mem s) (0x100000 + 4) = 1 - sel).
        { change (0x100000 + 4) with 0x100004. unfold mw in H4.
          pose proof (mb_range (st_mem s) 0x100004). pose proof (mb_range (st_mem s) (0x100004 + 1)).
          pose proof (mb_range (st_mem s) (0x100004 + 2)). pose proof (mb_range (st_mem s) (0x100004 + 3)).
          destruct Hs; lia. }
        rewrite Hb in Hw. unfold FT.fs_op_pwrite in Hw. cbv zeta in Hw.
        destruct Hw as [(Hr & _ & Hl) | (Hr & Hl)].
        - cbn [List.length Z.of_nat] in Hr. assert (r = 1) by lia. subst r.
          change (Z.to_nat 1) with 1%nat in Hl. cbn [firstn skipn FT._fs_op_pwrite_le_list app] in Hl.
          subst fl'.
          destruct (flush_t3_cons sg sel fl FT.les_dirty Hs ltac:(discriminate) H2) as (Hm & E).
          left. split; [reflexivity |]. split; [exact Hm |].
          unfold fbyte. rewrite E. split; [discriminate | reflexivity].
        - subst r. cbn [FT._fs_op_pwrite_le_list app] in Hl. subst fl'.
          destruct (flush_t3_cons sg sel fl FT.les_undef Hs ltac:(discriminate) H2) as (Hm & _).
          right. split; [discriminate | exact Hm].
Qed.

(* The second sync. *)
Lemma flush_t4 sg sel fl fl' r :
        (sel = 0 \/ sel = 1) ->
        sbnd sg ->
        flush_f_3 sg sel fl ->
        FT.fs_op_fdatasync fl r fl' ->
                (r = 0 /\ flush_f_4 sg sel fl') \/ (r <> 0 /\ flush_f_mix sg sel fl').
Proof.
        intros Hs Hb ((Hc & Hl0 & Hl1 & Hf) & Hu & H0) [(-> & ->) | (-> & ->)].
        - left. split; [reflexivity |].
          pose proof (flush_sync_keep fl FT.les_clean) as K.
          destruct (flush_sync_clean_find fl 0 Hu) as (Hc0 & Hy0).
          rewrite H0 in Hy0.
          split; [| split].
          + apply (proj2 (flush_fmarks_slot _ _ _)). rewrite Hy0.
            split; [lia |]. split; [exact Hc0 |]. exact (flush_slot_keep _ _ _ _ _ K Hl1).
          + apply (flush_fring_sub _ _ (L.st_dur_lo sg) (L.log_nxt sg)); [unfold sbnd in Hb; lia | lia |].
            exact (flush_fring_keep _ _ _ _ _ K Hf).
          + exact Hy0.
        - right. split; [discriminate |].
          pose proof (flush_sync_keep fl FT.les_undef) as K.
          split; [| split; [| split]].
          + rewrite cands_sync_undef. exact Hc.
          + exact (flush_slot_keep _ _ _ _ _ K Hl0).
          + exact (flush_slot_keep _ _ _ _ _ K Hl1).
          + exact (flush_fring_keep _ _ _ _ _ K Hf).
Qed.

(* ========================================================================== *)
(* What a reset recovers                                                      *)
(* ========================================================================== *)

(* A reset recovers the old marks or the new ones. *)
Definition flush_rec (fl : FT.log) (sg : L.state) : Prop :=
        forall l', FT.fs_op_reset fl l' ->
                exists lo hi,
                fmarks l' lo hi
                /\ fring l' sg lo hi
                /\ ((lo = L.st_dur_lo sg /\ hi = L.st_dur_hi sg)
                    \/ (lo = L.st_truncate_offset sg /\ hi = L.log_nxt sg)).

Lemma flush_rec_old sg fl :
        flush_f_old sg fl ->
                flush_rec fl sg.
Proof.
        intros (Hm & Hf) l' Hr. exists (L.st_dur_lo sg), (L.st_dur_hi sg).
        split; [exact (reset_fmarks _ _ _ _ Hr Hm) |].
        split; [exact (reset_fring _ _ _ _ _ Hr Hf) |].
        left. split; reflexivity.
Qed.

Lemma flush_rec_new sg fl :
        fmarks fl (L.st_truncate_offset sg) (L.log_nxt sg) ->
        fring fl sg (L.st_truncate_offset sg) (L.log_nxt sg) ->
                flush_rec fl sg.
Proof.
        intros Hm Hf l' Hr. exists (L.st_truncate_offset sg), (L.log_nxt sg).
        split; [exact (reset_fmarks _ _ _ _ Hr Hm) |].
        split; [exact (reset_fring _ _ _ _ _ Hr Hf) |].
        right. split; reflexivity.
Qed.

Lemma flush_rec_mix sg sel fl :
        (sel = 0 \/ sel = 1) ->
        sbnd sg ->
        flush_f_mix sg sel fl ->
                flush_rec fl sg.
Proof.
        intros Hs Hd (Hc & Hl0 & Hl1 & Hf) l' Hr.
        unfold sbnd in Hd.
        pose proof (flush_reset_keep fl l' Hr) as K.
        pose proof (reset_cands fl l' 0 Hr) as Hin.
        pose proof (flush_cands_clean_all fl 0 _ Hin) as Hcl.
        pose proof (flush_fring_keep _ _ _ _ _ K Hf) as Hf'.
        destruct (Hc _ Hin) as [Hb | Hb]; change (FT.le_byte (FT.log_find l' 0)) with (fbyte l' 0) in Hb.
        - exists (L.st_dur_lo sg), (L.st_dur_hi sg).
          split; [| split; [| left; split; reflexivity]].
          + apply (proj2 (flush_fmarks_slot _ _ _)). rewrite Hb.
            split; [exact Hs |]. split; [exact Hcl | exact (flush_slot_keep _ _ _ _ _ K Hl0)].
          + apply (flush_fring_sub _ _ (L.st_dur_lo sg) (L.log_nxt sg)); [lia | lia | exact Hf'].
        - exists (L.st_truncate_offset sg), (L.log_nxt sg).
          split; [| split; [| right; split; reflexivity]].
          + apply (proj2 (flush_fmarks_slot _ _ _)). rewrite Hb.
            split; [lia |]. split; [exact Hcl | exact (flush_slot_keep _ _ _ _ _ K Hl1)].
          + apply (flush_fring_sub _ _ (L.st_dur_lo sg) (L.log_nxt sg)); [lia | lia | exact Hf'].
Qed.

Lemma flush_rec_of fl sg sg' :
        flush_rec fl sg ->
        L.st_log sg' = L.st_log sg ->
        L.st_truncate_offset sg' = L.st_truncate_offset sg ->
        L.st_dur_lo sg' = L.st_dur_lo sg ->
        L.st_dur_hi sg' = L.st_dur_hi sg ->
        (L.st_setup sg' = Some false \/ L._st_internal sg' = Some "tl_log_flush"%string) ->
                rec_ok fl sg'.
Proof.
        intros H E1 E2 E3 E4 Hc l' Hr. destruct (H l' Hr) as (lo & hi & Hm & Hf & Ho).
        exists lo, hi. split; [exact Hm |]. split; [exact (flush_fring_log _ _ _ _ _ E1 Hf) |].
        assert (En : L.log_nxt sg' = L.log_nxt sg) by (unfold L.log_nxt; rewrite E1; reflexivity).
        rewrite E2, E3, E4, En.
        destruct Ho as [Ho | Ho]; [left; exact Ho | right; split; [exact Hc | exact Ho]].
Qed.

Lemma flush_rec_hid fl sg :
        flush_rec fl sg ->
                rec_ok fl (hid Oflush sg).
Proof.
        intros H. apply (flush_rec_of fl sg _ H); try reflexivity. right. reflexivity.
Qed.

Lemma flush_rec_ok_eq fl sg sg' :
        rec_ok fl sg ->
        L.st_log sg' = L.st_log sg ->
        L.st_truncate_offset sg' = L.st_truncate_offset sg ->
        L.st_dur_lo sg' = L.st_dur_lo sg ->
        L.st_dur_hi sg' = L.st_dur_hi sg ->
        (L.st_setup sg' = Some false \/ L._st_internal sg' = Some "tl_log_flush"%string) ->
                rec_ok fl sg'.
Proof.
        intros H E1 E2 E3 E4 Hc l' Hr. destruct (H l' Hr) as (lo & hi & Hm & Hf & Ho).
        exists lo, hi. split; [exact Hm |]. split; [exact (flush_fring_log _ _ _ _ _ E1 Hf) |].
        assert (En : L.log_nxt sg' = L.log_nxt sg) by (unfold L.log_nxt; rewrite E1; reflexivity).
        rewrite E2, E3, E4, En.
        destruct Ho as [Ho | (_ & Ho)]; [left; exact Ho | right; split; [exact Hc | exact Ho]].
Qed.

(* ========================================================================== *)
(* The spec states                                                            *)
(* ========================================================================== *)

Lemma flush_hid sg :
        L.st_setup (hid Oflush sg) = L.st_setup sg
        /\ L.st_log (hid Oflush sg) = L.st_log sg
        /\ L.st_truncate_offset (hid Oflush sg) = L.st_truncate_offset sg
        /\ L.st_dur_lo (hid Oflush sg) = L.st_dur_lo sg
        /\ L.st_dur_hi (hid Oflush sg) = L.st_dur_hi sg
        /\ L.log_nxt (hid Oflush sg) = L.log_nxt sg.
Proof.
        repeat split.
Qed.

Lemma flush_ret_abs_err sg :
        L.st_log (ret_abs Oflush sg (-1)) = L.st_log sg
        /\ L.st_truncate_offset (ret_abs Oflush sg (-1)) = L.st_truncate_offset sg
        /\ L.st_dur_lo (ret_abs Oflush sg (-1)) = L.st_dur_lo sg
        /\ L.st_dur_hi (ret_abs Oflush sg (-1)) = L.st_dur_hi sg
        /\ L.log_nxt (ret_abs Oflush sg (-1)) = L.log_nxt sg.
Proof.
        repeat split.
Qed.

Lemma flush_ret_abs_setup sg :
        L.st_setup (ret_abs Oflush sg (-1))
                = match L.st_setup sg with Some true => Some false | o => o end.
Proof.
        reflexivity.
Qed.

Lemma flush_ret_abs_ok sg :
        L.st_setup (ret_abs Oflush sg 0) = Some true
        /\ L.st_log (ret_abs Oflush sg 0) = L.st_log sg
        /\ L.st_truncate_offset (ret_abs Oflush sg 0) = L.st_truncate_offset sg
        /\ L.st_dur_lo (ret_abs Oflush sg 0) = L.st_truncate_offset sg
        /\ L.st_dur_hi (ret_abs Oflush sg 0) = L.log_nxt sg
        /\ L.log_nxt (ret_abs Oflush sg 0) = L.log_nxt sg.
Proof.
        repeat split.
Qed.

(* `G` reads the bytes 0 to 23 of the data of tl_log. *)
Lemma flush_G_mem s s' fs fl sg :
        (forall a, 0x100000 <= a < 0x100018 -> mb (st_mem s') a = mb (st_mem s) a) ->
        G s fs fl sg ->
                G s' fs fl sg.
Proof.
        intros E (Hb & Hg). split; [exact Hb |].
        assert (Ew : forall k, 0 <= k <= 20 ->
                mw (st_mem s') (0x100000 + k) = mw (st_mem s) (0x100000 + k)).
        { intros k Hk. unfold mw. rewrite !E by lia. reflexivity. }
        unfold w, TL in *.
        destruct (L.st_setup sg) as [[|] |].
        - rewrite !Ew by lia. exact Hg.
        - rewrite !Ew by lia. exact Hg.
        - rewrite !Ew, !E by lia. exact Hg.
Qed.

(* `G` reads these fields of the spec state. *)
Lemma flush_G_eq s fs fl a b :
        L.st_setup b = L.st_setup a ->
        L.st_log b = L.st_log a ->
        L.st_truncate_offset b = L.st_truncate_offset a ->
        L.st_dur_lo b = L.st_dur_lo a ->
        L.st_dur_hi b = L.st_dur_hi a ->
        G s fs fl a ->
                G s fs fl b.
Proof.
        intros E0 E1 E2 E3 E4 (Hb & Hg).
        assert (En : L.log_nxt b = L.log_nxt a) by (unfold L.log_nxt; rewrite E1; reflexivity).
        split.
        - unfold sbnd in *. rewrite En, E2, E3, E4. exact Hb.
        - rewrite E0, En, E2, E3, E4. destruct (L.st_setup a) as [[|] |] eqn:Es.
          + destruct Hg as (H0 & H4 & H8 & H12 & H16 & H20 & Hfs & Hm & Hf & Ht).
            do 8 (split; [assumption |]). split; [exact (flush_fring_log _ _ _ _ _ E1 Hf) |].
            intros o Ho. rewrite (flush_lbyte_log a b o E1). exact (Ht o Ho).
          + destruct Hg as (H0 & Hr). split; [exact H0 |].
            apply (flush_rec_ok_eq fl a b Hr E1 E2 E3 E4). left. exact E0.
          + destruct Hg as (H0 & H5 & H6 & H7 & Hfs & Hc & Hm & Hf & Hn & Ht).
            do 7 (split; [assumption |]). split; [exact (flush_fring_log _ _ _ _ _ E1 Hf) |].
            split; assumption.
Qed.

(* The data of tl_log while the new marks are written. *)
Definition flush_dm (l : state) (sg : L.state) (m : memory) (fs : option bool)
                (sel v0 v4 v16 v20 : Z) : Prop :=
        L.st_setup sg = Some true
        /\ sbnd sg
        /\ fs = Some true
        /\ (sel = 0 \/ sel = 1)
        /\ mw m 0x100000 = v0
        /\ mw m 0x100004 = v4
        /\ mw m 0x100008 = L.st_truncate_offset sg
        /\ mw m 0x10000c = L.log_nxt sg
        /\ mw m 0x100010 = v16
        /\ mw m 0x100014 = v20
        /\ flush_ra l m.

Ltac flush_dm_tac :=
        unfold flush_dm, flush_ra in *;
        intros (H1 & H2 & H3 & H4 & E0 & E4 & E8 & E12 & E16 & E20 & R0 & R1) Hv;
        refine (conj H1 (conj H2 (conj H3 (conj H4 _))));
        repeat split;
        first
                [ rewrite mw_write_same by lia; apply Z.mod_small; lia
                | rewrite mw_write_other by lia; assumption ].

Lemma flush_dm_w0 l sg m fs sel v0 v4 v16 v20 v :
        flush_dm l sg m fs sel v0 v4 v16 v20 ->
        0 <= v < 2 ^ 32 ->
                flush_dm l sg (_mem_write m (definitions.Z_to_bv 64 0x100000) 4 (definitions.Z_to_bv 32 v))
                        fs sel v v4 v16 v20.
Proof.
        flush_dm_tac.
Qed.

Lemma flush_dm_w4 l sg m fs sel v0 v4 v16 v20 v :
        flush_dm l sg m fs sel v0 v4 v16 v20 ->
        0 <= v < 2 ^ 32 ->
                flush_dm l sg (_mem_write m (definitions.Z_to_bv 64 0x100004) 4 (definitions.Z_to_bv 32 v))
                        fs sel v0 v v16 v20.
Proof.
        flush_dm_tac.
Qed.

Lemma flush_dm_w16 l sg m fs sel v0 v4 v16 v20 v :
        flush_dm l sg m fs sel v0 v4 v16 v20 ->
        0 <= v < 2 ^ 32 ->
                flush_dm l sg (_mem_write m (definitions.Z_to_bv 64 0x100010) 4 (definitions.Z_to_bv 32 v))
                        fs sel v0 v4 v v20.
Proof.
        flush_dm_tac.
Qed.

Lemma flush_dm_w20 l sg m fs sel v0 v4 v16 v20 v :
        flush_dm l sg m fs sel v0 v4 v16 v20 ->
        0 <= v < 2 ^ 32 ->
                flush_dm l sg (_mem_write m (definitions.Z_to_bv 64 0x100014) 4 (definitions.Z_to_bv 32 v))
                        fs sel v0 v4 v16 v.
Proof.
        flush_dm_tac.
Qed.

Lemma flush_lo24_mw l m a :
        flush_lo24 l m ->
        0x100000 <= a <= 0x100014 ->
                mw m a = mw (st_mem l) a.
Proof.
        intros H Ha. unfold mw. rewrite !H by lia. reflexivity.
Qed.

(* The flag is 1: the call goes on. *)
Lemma flush_open l sg m fs fl :
        G l fs fl sg ->
        flush_lo24 l m ->
        flush_ra l m ->
        L.st_setup sg = Some true ->
                flush_dm l sg m fs (fbyte fl 0) 1 (fbyte fl 0) (L.st_dur_lo sg) (L.st_dur_hi sg)
                /\ flush_f_0 sg (fbyte fl 0) fl.
Proof.
        intros Hg Hlo Hra Hs.
        destruct Hg as (Hb & Hg). rewrite Hs in Hg.
        destruct Hg as (H0 & H4 & H8 & H12 & H16 & H20 & Hfs & Hm & Hf & Htl).
        unfold w, TL in *.
        change (0x100000 + 0) with 0x100000 in H0. change (0x100000 + 4) with 0x100004 in H4.
        change (0x100000 + 8) with 0x100008 in H8. change (0x100000 + 12) with 0x10000c in H12.
        change (0x100000 + 16) with 0x100010 in H16. change (0x100000 + 20) with 0x100014 in H20.
        pose proof Hm as (Hsel & _).
        split.
        - unfold flush_dm. rewrite !(flush_lo24_mw l m _ Hlo) by lia.
          repeat (split; [assumption |]). exact Hra.
        - split; [split; assumption |]. split; [reflexivity |].
          intros o Ho. destruct (Htl o Ho) as (Hy & Hu). split; [exact Hu | exact Hy].
Qed.

(* The return of a call, in the data of tl_log and the file. *)
Definition flush_post (l : state) (sg : L.state) (m : memory) (fs : option bool)
                (fl : FT.log) (r : Z) : Prop :=
        (r = 0 \/ r = -1)
        /\ L.log_op_flush (hid Oflush sg) r (ret_abs Oflush sg r)
        /\ G (Build_state (st_regs l) m) fs fl (ret_abs Oflush sg r)
        /\ rec_ok fl (hid Oflush sg)
        /\ flush_ra l m.

(* The flag is not 1: return -1 at once. *)
Lemma flush_early l sg m fs fl :
        G l fs fl sg ->
        flush_lo24 l m ->
        flush_ra l m ->
        L.st_setup sg <> Some true ->
                flush_post l sg m fs fl (-1).
Proof.
        intros Hg Hlo Hra Hs.
        destruct (flush_hid sg) as (A0 & A1 & A2 & A3 & A4 & A5).
        destruct (flush_ret_abs_err sg) as (B1 & B2 & B3 & B4 & B5).
        assert (B0 : L.st_setup (ret_abs Oflush sg (-1)) = L.st_setup sg).
        { rewrite flush_ret_abs_setup. destruct (L.st_setup sg) as [[|] |]; [contradiction | reflexivity | reflexivity]. }
        split; [right; reflexivity |].
        split; [| split; [| split]].
        - unfold L.log_op_flush. cbv zeta. rewrite A0, A3, A4, B0, B3, B4.
          right. right. repeat split; first [exact Hs | reflexivity].
        - apply (flush_G_eq _ _ _ sg); [exact B0 | exact B1 | exact B2 | exact B3 | exact B4 |].
          apply (flush_G_mem l); [exact Hlo | exact Hg].
        - exact (G_rec_hid Oflush l fs fl sg Hg).
        - exact Hra.
Qed.

(* A step of the file failed: return -1, the flag is 2. *)
Lemma flush_err l sg m fs fl sel v4 v16 v20 :
        flush_dm l sg m fs sel 2 v4 v16 v20 ->
        flush_rec fl sg ->
                flush_post l sg m fs fl (-1).
Proof.
        intros (Hs & Hb & Hfs & Hsel & H0 & _ & _ & _ & _ & _ & Hra) Hr.
        destruct (flush_hid sg) as (A0 & A1 & A2 & A3 & A4 & A5).
        destruct (flush_ret_abs_err sg) as (B1 & B2 & B3 & B4 & B5).
        assert (B0 : L.st_setup (ret_abs Oflush sg (-1)) = Some false) by (rewrite flush_ret_abs_setup, Hs; reflexivity).
        split; [right; reflexivity |].
        split; [| split; [| split]].
        - unfold L.log_op_flush. cbv zeta. rewrite A0, A3, A4, B0, B3, B4.
          right. left. repeat split; first [exact Hs | reflexivity].
        - split.
          + unfold sbnd in *. rewrite B2, B3, B4, B5. exact Hb.
          + rewrite B0. split; [exact H0 |].
            apply (flush_rec_of fl sg _ Hr B1 B2 B3 B4). left. exact B0.
        - exact (flush_rec_hid fl sg Hr).
        - exact Hra.
Qed.

(* The new marks are durable: return 0, the flag is 1. *)
Lemma flush_ok l sg m fs fl sel :
        flush_dm l sg m fs sel 1 (1 - sel) (L.st_truncate_offset sg) (L.log_nxt sg) ->
        flush_f_4 sg sel fl ->
                flush_post l sg m fs fl 0.
Proof.
        intros (Hs & Hb & Hfs & Hsel & H0 & H4 & H8 & H12 & H16 & H20 & Hra) (Hm & Hf & Hy).
        destruct (flush_hid sg) as (A0 & A1 & A2 & A3 & A4 & A5).
        destruct (flush_ret_abs_ok sg) as (B0 & B1 & B2 & B3 & B4 & B5).
        split; [left; reflexivity |].
        split; [| split; [| split]].
        - unfold L.log_op_flush. cbv zeta. rewrite A0, A2, A3, A4, A5, B0, B3, B4.
          left. repeat split; first [exact Hs | reflexivity].
        - unfold sbnd in Hb. split.
          + unfold sbnd. rewrite B2, B3, B4, B5. lia.
          + rewrite B0, B2, B3, B4, B5. unfold w, TL. cbn [st_mem].
            change (0x100000 + 0) with 0x100000. change (0x100000 + 4) with 0x100004.
            change (0x100000 + 8) with 0x100008. change (0x100000 + 12) with 0x10000c.
            change (0x100000 + 16) with 0x100010. change (0x100000 + 20) with 0x100014.
            rewrite Hy. do 7 (split; [assumption |]). split; [exact Hm |].
            split; [exact (flush_fring_log _ _ _ _ _ B1 Hf) |]. intros o Ho. lia.
        - exact (flush_rec_hid fl sg (flush_rec_new sg fl Hm Hf)).
        - exact Hra.
Qed.

(* ========================================================================== *)
(* The code of tl_log_flush                                                   *)
(* ========================================================================== *)

Definition flush_words (s : state) : Prop :=
        mem_word 0x12000 1049271 s
        /\ mem_word 0x12004 164499 s
        /\ mem_word 0x12008 1223715 s
        /\ mem_word 0x1200c 33608467 s
        /\ mem_word 0x12010 6467107 s
        /\ mem_word 0x12014 172803 s
        /\ mem_word 0x12018 1049491 s
        /\ mem_word 0x1201c 175313507 s
        /\ mem_word 0x12020 2097939 s
        /\ mem_word 0x12024 6463523 s
        /\ mem_word 0x12028 4367107 s
        /\ mem_word 0x1202c 3347219 s
        /\ mem_word 0x12030 16778771 s
        /\ mem_word 0x12034 1080428083 s
        /\ mem_word 0x12038 8553747 s
        /\ mem_word 0x1203c 8390035 s
        /\ mem_word 0x12040 82103 s
        /\ mem_word 0x12044 536903911 s
        /\ mem_word 0x12048 8389395 s
        /\ mem_word 0x1204c 107289187 s
        /\ mem_word 0x12050 82103 s
        /\ mem_word 0x12054 805339367 s
        /\ mem_word 0x12058 100996195 s
        /\ mem_word 0x1205c 1049271 s
        /\ mem_word 0x12060 164499 s
        /\ mem_word 0x12064 4367107 s
        /\ mem_word 0x12068 1262355 s
        /\ mem_word 0x1206c 6464035 s
        /\ mem_word 0x12070 4359443 s
        /\ mem_word 0x12074 1050003 s
        /\ mem_word 0x12078 1555 s
        /\ mem_word 0x1207c 82103 s
        /\ mem_word 0x12080 536903911 s
        /\ mem_word 0x12084 1049363 s
        /\ mem_word 0x12088 40180835 s
        /\ mem_word 0x1208c 82103 s
        /\ mem_word 0x12090 805339367 s
        /\ mem_word 0x12094 33887843 s
        /\ mem_word 0x12098 1049271 s
        /\ mem_word 0x1209c 164499 s
        /\ mem_word 0x120a0 8561411 s
        /\ mem_word 0x120a4 6465571 s
        /\ mem_word 0x120a8 12755715 s
        /\ mem_word 0x120ac 6466083 s
        /\ mem_word 0x120b0 1049363 s
        /\ mem_word 0x120b4 6463523 s
        /\ mem_word 0x120b8 1299 s
        /\ mem_word 0x120bc 8388719 s
        /\ mem_word 0x120c0 4293920019 s
        /\ mem_word 0x120c4 1049271 s
        /\ mem_word 0x120c8 164499 s
        /\ mem_word 0x120cc 29532931 s
        /\ mem_word 0x120d0 33755923 s
        /\ mem_word 0x120d4 25337987 s
        /\ mem_word 0x120d8 33591443 s
        /\ mem_word 0x120dc 33607827 s
        /\ mem_word 0x120e0 6348979 s
        /\ mem_word 0x120e4 32871 s.

Lemma flush_code_words s :
        exec_init_src_1 (tl_log_flush_sec e_static) 0x12000 s ->
                flush_words s.
Proof.
        intros H.
        let l := eval vm_compute in (tl_log_flush_sec e_static) in
        change (tl_log_flush_sec e_static) with l in H.
        cbn [exec_init_src_1 _init_s_text] in H.
        destruct H as ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((_ & I57) & I56) & I55) & I54) & I53) & I52) & I51) & I50) & I49) & I48) & I47) & I46) & I45) & I44) & I43) & I42) & I41) & I40) & I39) & I38) & I37) & I36) & I35) & I34) & I33) & I32) & I31) & I30) & I29) & I28) & I27) & I26) & I25) & I24) & I23) & I22) & I21) & I20) & I19) & I18) & I17) & I16) & I15) & I14) & I13) & I12) & I11) & I10) & I9) & I8) & I7) & I6) & I5) & I4) & I3) & I2) & I1) & I0).
        instr_word I0. instr_word I1. instr_word I2. instr_word I3. instr_word I4. instr_word I5. instr_word I6. instr_word I7.
        instr_word I8. instr_word I9. instr_word I10. instr_word I11. instr_word I12. instr_word I13. instr_word I14. instr_word I15.
        instr_word I16. instr_word I17. instr_word I18. instr_word I19. instr_word I20. instr_word I21. instr_word I22. instr_word I23.
        instr_word I24. instr_word I25. instr_word I26. instr_word I27. instr_word I28. instr_word I29. instr_word I30. instr_word I31.
        instr_word I32. instr_word I33. instr_word I34. instr_word I35. instr_word I36. instr_word I37. instr_word I38. instr_word I39.
        instr_word I40. instr_word I41. instr_word I42. instr_word I43. instr_word I44. instr_word I45. instr_word I46. instr_word I47.
        instr_word I48. instr_word I49. instr_word I50. instr_word I51. instr_word I52. instr_word I53. instr_word I54. instr_word I55.
        instr_word I56. instr_word I57.
        unfold flush_words. tauto.
Qed.

(* ========================================================================== *)
(* Closed facts about the addresses                                           *)
(* ========================================================================== *)

Lemma flush_sizes :
        _section_size (tl_log_setup_sec e_static) = 220
        /\ _section_size (tl_log_append_sec e_static) = 260
        /\ _section_size (tl_log_read_sec e_static) = 96
        /\ _section_size (tl_log_truncate_prefix_sec e_static) = 56
        /\ _section_size (tl_log_flush_sec e_static) = 232
        /\ _section_size (tl_log_stat_sec e_static) = 84.
Proof.
        repeat split; vm_compute; reflexivity.
Qed.

(* `pc_internal` at an address. *)
Definition flush_pint (a : Z) : bool :=
        addr_in_log_sec e_static a
        && negb ((a =? e_static "tl_log_setup"%string)
                || (a =? e_static "tl_log_append"%string)
                || (a =? e_static "tl_log_read"%string)
                || (a =? e_static "tl_log_truncate_prefix"%string)
                || (a =? e_static "tl_log_flush"%string)
                || (a =? e_static "tl_log_stat"%string)).

Lemma flush_pint_pc s :
        pc_internal e_static s = flush_pint (_pc_addr s).
Proof.
        reflexivity.
Qed.

Lemma flush_pint_ins k :
        (1 <= k < 58)%nat ->
                flush_pint (0x12000 + 4 * Z.of_nat k) = true.
Proof.
        intros H.
        assert (Ha : forallb (fun k => flush_pint (0x12000 + 4 * Z.of_nat k)) (seq 1 57) = true)
                by (vm_compute; reflexivity).
        rewrite forallb_forall in Ha. apply Ha. apply in_seq. lia.
Qed.

Lemma flush_in_log k :
        (k < 58)%nat ->
                addr_in_log_sec e_static (0x12000 + 4 * Z.of_nat k) = true.
Proof.
        intros H.
        assert (Ha : forallb (fun k => addr_in_log_sec e_static (0x12000 + 4 * Z.of_nat k)) (seq 0 58) = true)
                by (vm_compute; reflexivity).
        rewrite forallb_forall in Ha. apply Ha. apply in_seq. lia.
Qed.

(* ========================================================================== *)
(* The points of a call                                                       *)
(* ========================================================================== *)

(* An instruction of tl_log_flush, or a call of the file. *)
Inductive flush_point : Type :=
        | flush_Ins (k : nat)
        | flush_Fil (j : nat).

Definition flush_fil_pc (j : nat) : Z :=
        match j with
                | 0%nat | 2%nat => 0x14200
                | _ => 0x14300
                end.

Definition flush_fil_ra (j : nat) : Z :=
        match j with
                | 0%nat => 0x12048
                | 1%nat => 0x12058
                | 2%nat => 0x12084
                | _ => 0x12094
                end.

Definition flush_fil_op (j : nat) : fop :=
        match j with
                | 0%nat | 2%nat => Fpwrite
                | _ => Fsync
                end.

Definition flush_pt_pc (p : flush_point) : Z :=
        match p with
                | flush_Ins k => 0x12000 + 4 * Z.of_nat k
                | flush_Fil j => flush_fil_pc j
                end.

Definition flush_pt_ok (p : flush_point) : Prop :=
        match p with
                | flush_Ins k => (k < 58)%nat
                | flush_Fil j => (j < 4)%nat
                end.

Definition flush_sx (v : Z) : Z :=
        if v <? 2 ^ 31 then v else v - 2 ^ 32.

(* The regs at a point. *)
Definition flush_regs (l : state) (sg : L.state) (p : flush_point) (sel r : Z) (s : state) : Prop :=
        match p with
                | flush_Ins 0 => only flush_tk l s
                | flush_Ins (1 | 2 | 3) => reg T.x1 (abi_ra l) s /\ reg T.x5 0x100000 s
                | flush_Ins 4 => reg T.x5 0x100000 s /\ reg T.x6 (abi_ra l / 2 ^ 32) s
                | flush_Ins (5 | 8 | 10 | 24 | 25 | 28 | 39 | 40 | 42 | 44) => reg T.x5 0x100000 s
                | flush_Ins 6 => reg T.x5 0x100000 s /\ reg T.x6 (flush_sx (mw (st_mem l) 0x100000)) s
                | flush_Ins 7 => reg T.x5 0x100000 s /\ reg T.x6 (flush_sx (mw (st_mem l) 0x100000)) s /\ reg T.x7 1 s
                | flush_Ins 9 => reg T.x5 0x100000 s /\ reg T.x6 2 s
                | flush_Ins (11 | 26) => reg T.x5 0x100000 s /\ reg T.x6 sel s
                | flush_Ins 12 => reg T.x5 0x100000 s /\ reg T.x6 (sel * 2 ^ 3) s
                | flush_Ins 13 => reg T.x5 0x100000 s /\ reg T.x6 (sel * 2 ^ 3) s /\ reg T.x12 16 s
                | flush_Ins 14 => reg T.x5 0x100000 s /\ reg T.x12 (16 - sel * 2 ^ 3) s
                | flush_Ins 15 => reg T.x12 (16 - sel * 2 ^ 3) s /\ reg T.x10 (0x100000 + 8) s
                | flush_Ins 16 => reg T.x12 (16 - sel * 2 ^ 3) s /\ reg T.x10 (0x100000 + 8) s /\ reg T.x11 8 s
                | flush_Ins 17 => reg T.x12 (16 - sel * 2 ^ 3) s /\ reg T.x10 (0x100000 + 8) s /\ reg T.x11 8 s
                        /\ reg T.x1 0x14000 s
                | flush_Fil 0 => reg T.x12 (16 - sel * 2 ^ 3) s /\ reg T.x10 (0x100000 + 8) s /\ reg T.x11 8 s
                        /\ reg T.x1 0x12048 s
                | flush_Ins (18 | 22 | 33 | 37) => reg T.x10 r s /\ - 2 ^ 63 <= r < 2 ^ 63
                | flush_Ins 19 => reg T.x10 r s /\ - 2 ^ 63 <= r < 2 ^ 63 /\ reg T.x6 8 s
                | flush_Ins (20 | 23 | 35 | 38) => True
                | flush_Ins 46 => r = 0
                | flush_Ins 48 => r = -1
                | flush_Ins (21 | 36) => reg T.x1 0x14000 s
                | flush_Fil 1 => reg T.x1 0x12058 s
                | flush_Ins 27 => reg T.x5 0x100000 s /\ reg T.x6 (1 - sel) s
                | flush_Ins 29 => reg T.x10 (0x100000 + 4) s
                | flush_Ins 30 => reg T.x10 (0x100000 + 4) s /\ reg T.x11 1 s
                | flush_Ins 31 => reg T.x10 (0x100000 + 4) s /\ reg T.x11 1 s /\ reg T.x12 0 s
                | flush_Ins 32 => reg T.x10 (0x100000 + 4) s /\ reg T.x11 1 s /\ reg T.x12 0 s /\ reg T.x1 0x14000 s
                | flush_Fil 2 => reg T.x10 (0x100000 + 4) s /\ reg T.x11 1 s /\ reg T.x12 0 s /\ reg T.x1 0x12084 s
                | flush_Ins 34 => reg T.x10 r s /\ - 2 ^ 63 <= r < 2 ^ 63 /\ reg T.x6 1 s
                | flush_Fil 3 => reg T.x1 0x12094 s
                | flush_Ins 41 => reg T.x5 0x100000 s /\ reg T.x6 (L.st_truncate_offset sg) s
                | flush_Ins 43 => reg T.x5 0x100000 s /\ reg T.x6 (L.log_nxt sg) s
                | flush_Ins 45 => reg T.x5 0x100000 s /\ reg T.x6 1 s
                | flush_Ins (47 | 49) => reg T.x10 r s
                | flush_Ins (50 | 51) => reg T.x10 r s /\ reg T.x5 0x100000 s
                | flush_Ins 52 => reg T.x10 r s /\ reg T.x5 0x100000 s /\ reg T.x6 (flush_sx (abi_ra l / 2 ^ 32)) s
                | flush_Ins 53 => reg T.x10 r s /\ reg T.x5 0x100000 s /\ reg T.x6 (abi_ra l / 2 ^ 32 * 2 ^ 32) s
                | flush_Ins 54 => reg T.x10 r s /\ reg T.x6 (abi_ra l / 2 ^ 32 * 2 ^ 32) s
                        /\ reg T.x1 (flush_sx (abi_ra l mod 2 ^ 32)) s
                | flush_Ins 55 => reg T.x10 r s /\ reg T.x6 (abi_ra l / 2 ^ 32 * 2 ^ 32) s
                        /\ reg T.x1 (abi_ra l mod 2 ^ 32 * 2 ^ 32) s
                | flush_Ins 56 => reg T.x10 r s /\ reg T.x6 (abi_ra l / 2 ^ 32 * 2 ^ 32) s
                        /\ reg T.x1 (abi_ra l mod 2 ^ 32) s
                | flush_Ins 57 => reg T.x10 r s /\ reg T.x1 (abi_ra l) s
                | _ => False
                end.

(* The phases of a call: what is in the data of tl_log and in the file. *)
Inductive flush_phase : Type :=
        | flush_P_lab
        | flush_P_ra0
        | flush_P_ra
        | flush_P_st
        | flush_P_w1
        | flush_P_r1
        | flush_P_s1
        | flush_P_r2
        | flush_P_c2
        | flush_P_w2
        | flush_P_r3
        | flush_P_s2
        | flush_P_r4
        | flush_P_d0
        | flush_P_d1
        | flush_P_d2
        | flush_P_post
        | flush_P_none.

Definition flush_ph (p : flush_point) : flush_phase :=
        match p with
                | flush_Ins (0 | 1 | 2) => flush_P_lab
                | flush_Ins (3 | 4) => flush_P_ra0
                | flush_Ins (5 | 6 | 7) => flush_P_ra
                | flush_Ins (8 | 9) => flush_P_st
                | flush_Ins (10 | 11 | 12 | 13 | 14 | 15 | 16 | 17) | flush_Fil 0 => flush_P_w1
                | flush_Ins (18 | 19) => flush_P_r1
                | flush_Ins (20 | 21) | flush_Fil 1 => flush_P_s1
                | flush_Ins 22 => flush_P_r2
                | flush_Ins (23 | 24 | 25 | 26 | 27) => flush_P_c2
                | flush_Ins (28 | 29 | 30 | 31 | 32) | flush_Fil 2 => flush_P_w2
                | flush_Ins (33 | 34) => flush_P_r3
                | flush_Ins (35 | 36) | flush_Fil 3 => flush_P_s2
                | flush_Ins 37 => flush_P_r4
                | flush_Ins (38 | 39 | 40 | 41) => flush_P_d0
                | flush_Ins (42 | 43) => flush_P_d1
                | flush_Ins (44 | 45) => flush_P_d2
                | flush_Ins (46 | 47 | 48 | 49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57) => flush_P_post
                | _ => flush_P_none
                end.

(* The data of tl_log (memory `m`) and the file at a point. *)
Definition flush_data (l : state) (sg : L.state) (p : flush_point) (sel r : Z) (m : memory)
                (fs : option bool) (fl : FT.log) : Prop :=
        match flush_ph p with
                | flush_P_lab => G l fs fl sg /\ flush_lo24 l m
                | flush_P_ra0 => G l fs fl sg /\ flush_lo24 l m /\ mw m 0x100018 = abi_ra l mod 2 ^ 32
                | flush_P_ra => G l fs fl sg /\ flush_lo24 l m /\ flush_ra l m
                | flush_P_st => flush_dm l sg m fs sel 1 sel (L.st_dur_lo sg) (L.st_dur_hi sg) /\ flush_f_0 sg sel fl
                | flush_P_w1 => flush_dm l sg m fs sel 2 sel (L.st_dur_lo sg) (L.st_dur_hi sg) /\ flush_f_0 sg sel fl
                | flush_P_r1 => flush_dm l sg m fs sel 2 sel (L.st_dur_lo sg) (L.st_dur_hi sg)
                        /\ ((r = 8 /\ flush_f_1 sg sel m fl) \/ (r <> 8 /\ flush_f_old sg fl))
                | flush_P_s1 => flush_dm l sg m fs sel 2 sel (L.st_dur_lo sg) (L.st_dur_hi sg) /\ flush_f_1 sg sel m fl
                | flush_P_r2 => flush_dm l sg m fs sel 2 sel (L.st_dur_lo sg) (L.st_dur_hi sg)
                        /\ ((r = 0 /\ flush_f_2 sg sel fl) \/ (r <> 0 /\ flush_f_old sg fl))
                | flush_P_c2 => flush_dm l sg m fs sel 2 sel (L.st_dur_lo sg) (L.st_dur_hi sg) /\ flush_f_2 sg sel fl
                | flush_P_w2 => flush_dm l sg m fs sel 2 (1 - sel) (L.st_dur_lo sg) (L.st_dur_hi sg) /\ flush_f_2 sg sel fl
                | flush_P_r3 => flush_dm l sg m fs sel 2 (1 - sel) (L.st_dur_lo sg) (L.st_dur_hi sg)
                        /\ ((r = 1 /\ flush_f_3 sg sel fl) \/ (r <> 1 /\ flush_f_mix sg sel fl))
                | flush_P_s2 => flush_dm l sg m fs sel 2 (1 - sel) (L.st_dur_lo sg) (L.st_dur_hi sg) /\ flush_f_3 sg sel fl
                | flush_P_r4 => flush_dm l sg m fs sel 2 (1 - sel) (L.st_dur_lo sg) (L.st_dur_hi sg)
                        /\ ((r = 0 /\ flush_f_4 sg sel fl) \/ (r <> 0 /\ flush_f_mix sg sel fl))
                | flush_P_d0 => flush_dm l sg m fs sel 2 (1 - sel) (L.st_dur_lo sg) (L.st_dur_hi sg) /\ flush_f_4 sg sel fl
                | flush_P_d1 => flush_dm l sg m fs sel 2 (1 - sel) (L.st_truncate_offset sg) (L.st_dur_hi sg)
                        /\ flush_f_4 sg sel fl
                | flush_P_d2 => flush_dm l sg m fs sel 2 (1 - sel) (L.st_truncate_offset sg) (L.log_nxt sg)
                        /\ flush_f_4 sg sel fl
                | flush_P_post => flush_post l sg m fs fl r
                | flush_P_none => False
                end.

(* A state of a call from `l` at the point `p`. *)
Definition flush_pt (l : state) (sg : L.state) (p : flush_point) (sel r : Z) (s : state)
                (fs : option bool) (fl : FT.log) : Prop :=
        flush_pt_ok p
        /\ flush_base l s
        /\ reg T.PC (flush_pt_pc p) s
        /\ flush_regs l sg p sel r s
        /\ flush_data l sg p sel r (st_mem s) fs fl.

(* Twice the bytes of code left, plus one in a call of the file. *)
Definition flush_m (s : state) : Z :=
        if (0x12000 <=? _pc_addr s) && (_pc_addr s <? 0x120e8)
        then 2 * (0x120e8 - _pc_addr s)
        else 2 * (0x120e8 - abi_ra s) + 1.

Lemma flush_m_ins k s :
        (k < 58)%nat ->
        reg T.PC (0x12000 + 4 * Z.of_nat k) s ->
                flush_m s = 2 * (0xe8 - 4 * Z.of_nat k).
Proof.
        intros Hk Hpc. unfold flush_m. rewrite (reg_pc _ _ Hpc) by lia.
        rewrite flush_if_true; [lia |]. apply andb_true_iff. rewrite Z.leb_le, Z.ltb_lt. lia.
Qed.

Lemma flush_m_fil j s :
        (j < 4)%nat ->
        reg T.PC (flush_fil_pc j) s ->
        reg T.x1 (flush_fil_ra j) s ->
                flush_m s = 2 * (0x120e8 - flush_fil_ra j) + 1.
Proof.
        intros Hj Hpc Hra.
        assert (Hp : 0x14200 <= flush_fil_pc j <= 0x14300) by (destruct j as [| [| [| j]]]; cbn; lia).
        assert (Hr : 0x12048 <= flush_fil_ra j <= 0x12094) by (destruct j as [| [| [| j]]]; cbn; lia).
        unfold flush_m. rewrite (reg_pc _ _ Hpc) by lia. unfold abi_ra. rewrite (reg_abi _ _ _ Hra) by lia.
        rewrite flush_if_false; [reflexivity |]. apply andb_false_iff. right. apply Z.ltb_ge. lia.
Qed.

Lemma flush_fil_x1 l sg j sel r s :
        (j < 4)%nat ->
        flush_regs l sg (flush_Fil j) sel r s ->
                reg T.x1 (flush_fil_ra j) s.
Proof.
        intros Hj H. destruct j as [| [| [| [| j]]]]; cbn [flush_regs flush_fil_ra] in *; [tauto | tauto | tauto | tauto | lia].
Qed.

Lemma flush_m_tk s s' :
        only flush_tk s s' ->
                flush_m s' = flush_m s.
Proof.
        intros (_ & Ho). unfold flush_m, _pc_addr, abi_ra, _state_regs_to_z, st_regs_read, _regs_read.
        rewrite !Ho by reflexivity. reflexivity.
Qed.

(* The next state of an instruction of a call. *)
Definition flush_next (l : state) (sg : L.state) (s s' : state) (fs : option bool) (fl : FT.log) : Prop :=
        (exists p sel r, flush_pt l sg p sel r s' fs fl /\ 0 <= flush_m s' < flush_m s)
        \/ RET Oflush l sg s s' fs fl.

Lemma flush_next_ins l sg s s' fs fl k k' sel r :
        (k < k' < 58)%nat ->
        reg T.PC (0x12000 + 4 * Z.of_nat k) s ->
        flush_base l s' ->
        reg T.PC (0x12000 + 4 * Z.of_nat k') s' ->
        flush_regs l sg (flush_Ins k') sel r s' ->
        flush_data l sg (flush_Ins k') sel r (st_mem s') fs fl ->
                flush_next l sg s s' fs fl.
Proof.
        intros Hk Hpc Hb Hpc' Hr Hd. left. exists (flush_Ins k'), sel, r.
        split; [split; [cbn [flush_pt_ok]; lia |]; split; [exact Hb |]; split; [exact Hpc' |]; split; assumption |].
        rewrite (flush_m_ins k s), (flush_m_ins k' s') by (assumption || lia). lia.
Qed.

Lemma flush_next_fil l sg s s' fs fl k j sel r :
        (k < 58)%nat ->
        (j < 4)%nat ->
        reg T.PC (0x12000 + 4 * Z.of_nat k) s ->
        0x12000 + 4 * Z.of_nat k + 4 = flush_fil_ra j ->
        flush_base l s' ->
        reg T.PC (flush_fil_pc j) s' ->
        flush_regs l sg (flush_Fil j) sel r s' ->
        flush_data l sg (flush_Fil j) sel r (st_mem s') fs fl ->
                flush_next l sg s s' fs fl.
Proof.
        intros Hk Hj Hpc Ha Hb Hpc' Hr Hd. left. exists (flush_Fil j), sel, r.
        split; [split; [cbn [flush_pt_ok]; lia |]; split; [exact Hb |]; split; [exact Hpc' |]; split; assumption |].
        rewrite (flush_m_ins k s) by assumption.
        rewrite (flush_m_fil j s' Hj Hpc' (flush_fil_x1 _ _ _ _ _ _ Hj Hr)). lia.
Qed.

(* ========================================================================== *)
(* Facts for the steps                                                        *)
(* ========================================================================== *)

Lemma flush_div_hi (a : Z) :
        0 <= a < 2 ^ 64 ->
                0 <= a / 2 ^ 32 < 2 ^ 32.
Proof.
        intros H. split.
        - apply Z.div_pos; lia.
        - apply Z.div_lt_upper_bound; [lia |]. change (2 ^ 32 * 2 ^ 32) with (2 ^ 64). lia.
Qed.

Lemma flush_data_ra0 l m :
        flush_lo24 l m ->
                flush_lo24 l (_mem_write m (definitions.Z_to_bv 64 0x100018) 4 (definitions.Z_to_bv 32 (abi_ra l)))
                /\ mw (_mem_write m (definitions.Z_to_bv 64 0x100018) 4 (definitions.Z_to_bv 32 (abi_ra l)))
                        0x100018 = abi_ra l mod 2 ^ 32.
Proof.
        intros H. split; [apply flush_lo24_store; [lia | lia | exact H] | apply mw_write_same; lia].
Qed.

Lemma flush_data_ra l m :
        flush_lo24 l m ->
        mw m 0x100018 = abi_ra l mod 2 ^ 32 ->
                flush_lo24 l (_mem_write m (definitions.Z_to_bv 64 0x10001c) 4
                        (definitions.Z_to_bv 32 (abi_ra l / 2 ^ 32)))
                /\ flush_ra l (_mem_write m (definitions.Z_to_bv 64 0x10001c) 4
                        (definitions.Z_to_bv 32 (abi_ra l / 2 ^ 32))).
Proof.
        intros H H0. pose proof (abi_range T.x1 l) as Hr. unfold abi_ra in *.
        split; [apply flush_lo24_store; [lia | lia | exact H] |]. split.
        - rewrite mw_write_other by lia. exact H0.
        - rewrite mw_write_same by lia. apply Z.mod_small. apply flush_div_hi. exact Hr.
Qed.

(* The flag of tl_log at the label. *)
Lemma flush_flag l fs fl sg :
        G l fs fl sg ->
                (L.st_setup sg = Some true /\ mw (st_mem l) 0x100000 = 1)
                \/ (L.st_setup sg <> Some true
                    /\ (mw (st_mem l) 0x100000 = 0 \/ mw (st_mem l) 0x100000 = 2)).
Proof.
        intros (_ & Hg). unfold w, TL in Hg. change (0x100000 + 0) with 0x100000 in Hg.
        destruct (L.st_setup sg) as [[|] |].
        - left. split; [reflexivity | exact (proj1 Hg)].
        - right. split; [discriminate | right; exact (proj1 Hg)].
        - right. split; [discriminate | left; exact (proj1 Hg)].
Qed.

(* A branch on a signed result. *)
Lemma flush_mod_eq r c :
        - 2 ^ 63 <= r < 2 ^ 63 ->
        0 <= c < 2 ^ 63 ->
                (r mod 2 ^ 64 = c mod 2 ^ 64 <-> r = c).
Proof.
        intros Hr Hc. split; [| intros ->; reflexivity].
        rewrite (Z.mod_small c) by lia. intros E.
        pose proof (Z.div_mod r (2 ^ 64) ltac:(lia)) as D.
        rewrite E in D. remember (r / 2 ^ 64) as q. lia.
Qed.

Lemma flush_lxor (sel : Z) :
        sel = 0 \/ sel = 1 ->
                Z.lxor sel 1 = 1 - sel.
Proof.
        intros [-> | ->]; reflexivity.
Qed.

Lemma flush_sx_mod x v s :
        reg x (flush_sx v) s ->
                reg x (flush_sx v mod 2 ^ 64) s
                /\ 0 <= flush_sx v mod 2 ^ 64 < 2 ^ 64.
Proof.
        intros H. split.
        - apply (flush_reg_eqm _ (flush_sx v)); [rewrite Z.mod_mod by lia; reflexivity | exact H].
        - apply Z.mod_pos_bound. lia.
Qed.

Lemma flush_hi_reg x v s :
        0 <= v < 2 ^ 32 ->
        reg x ((flush_sx v mod 2 ^ 64) * 2 ^ 32) s ->
                reg x (v * 2 ^ 32) s.
Proof.
        intros Hv H. apply (flush_reg_eqm _ ((flush_sx v mod 2 ^ 64) * 2 ^ 32)); [| exact H].
        unfold flush_sx. rewrite flush_sext_hi by lia. reflexivity.
Qed.

(* The return of a call. *)
Lemma flush_ret l sg s s' fs fl r :
        flush_base l s ->
        reg T.x10 r s ->
        flush_post l sg (st_mem s) fs fl r ->
        only (step_regs_elp (T.R_bitvector_64 T.PC)) s s' ->
        T.register_lookup (T.R_bitvector_1 T.elp) (st_regs s') = Values.mword_of_int 0 ->
        reg T.PC (abi_ra l) s' ->
                RET Oflush l sg s s' fs fl.
Proof.
        intros Hb X10 (Hr & Hop & Hg & Hrec & Hra) Hl He Hpc.
        pose proof (flush_base_elp _ l s s' Hl He Hb eq_refl) as (H0 & He' & Hc & Ha & Ho).
        assert (Er : abi_signed_res0 s' = r).
        { apply flush_signed_reg; [exact (reg_only _ _ _ _ _ Hl X10 eq_refl) | lia]. }
        apply ret_intro.
        - exact H0.
        - exact He'.
        - exact Ha.
        - exact Ho.
        - apply (reg_pc _ _ Hpc). apply abi_range.
        - unfold ret_op. cbv zeta.
          change (abi_signed_res0 (zr Oflush l s')) with (abi_signed_res0 s'). rewrite Er.
          unfold ret_state. cbv zeta. rewrite Er. exact Hop.
        - apply (flush_G_eq _ _ _ (ret_abs Oflush sg r));
                  [unfold ret_state; cbv zeta; rewrite Er; reflexivity .. |].
          apply (G_tl (Build_state (st_regs l) (st_mem s))); [exact Hg |].
          apply tl_same_mem. cbn [st_mem]. exact (proj1 Hl).
Qed.

Lemma flush_hi_range (v : Z) :
        0 <= v < 2 ^ 32 ->
                0 <= v * 2 ^ 32 < 2 ^ 64.
Proof.
        intros H. change (2 ^ 32) with 4294967296 in *. change (2 ^ 64) with 18446744073709551616. lia.
Qed.

Lemma flush_lo_range (v : Z) :
        0 <= v < 2 ^ 32 ->
                0 <= v < 2 ^ 64.
Proof.
        intros H. change (2 ^ 32) with 4294967296 in *. change (2 ^ 64) with 18446744073709551616. lia.
Qed.

Lemma flush_ra_lo l :
        0 <= abi_ra l mod 2 ^ 32 < 2 ^ 32.
Proof.
        apply Z.mod_pos_bound. lia.
Qed.

Lemma flush_ra_hi l :
        0 <= abi_ra l / 2 ^ 32 < 2 ^ 32.
Proof.
        apply flush_div_hi. exact (abi_range T.x1 l).
Qed.

Ltac flush_bo Hl Hb := exact (flush_base_only _ _ _ _ Hl Hb eq_refl).
Ltac flush_bs Hl Hb := exact (flush_base_store _ _ _ _ _ _ Hl Hb eq_refl ltac:(lia) ltac:(lia)).
Ltac flush_be Hl He Hb := exact (flush_base_elp _ _ _ _ Hl He Hb eq_refl).
Ltac flush_rg Hl := cbn [flush_regs]; regs_after Hl.
Ltac flush_sd Hl Hd := cbn [flush_data flush_ph] in Hd |- *; rewrite (proj1 Hl); exact Hd.

(* A step of the instruction at a point. *)
Lemma flush_ins_step l sg k sel r s fs fl :
        (k < 58)%nat ->
        flush_base l s ->
        reg T.PC (0x12000 + 4 * Z.of_nat k) s ->
        flush_regs l sg (flush_Ins k) sel r s ->
        flush_data l sg (flush_Ins k) sel r (st_mem s) fs fl ->
                forall n b, exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ flush_next l sg s s' fs fl.
Proof.
        intros Hk Hb Hpc Hx Hd n b.
        pose proof Hb as (_ & He & Hc & _ & Hout).
        destruct (flush_code_words s (proj1 (proj2 (proj2 (proj2 (proj2 (flush_code_ok l s He Hout)))))))
                as (M0 & M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8 & M9 & M10 & M11 & M12 & M13 & M14 & M15
                    & M16 & M17 & M18 & M19 & M20 & M21 & M22 & M23 & M24 & M25 & M26 & M27 & M28 & M29
                    & M30 & M31 & M32 & M33 & M34 & M35 & M36 & M37 & M38 & M39 & M40 & M41 & M42 & M43
                    & M44 & M45 & M46 & M47 & M48 & M49 & M50 & M51 & M52 & M53 & M54 & M55 & M56 & M57).
        do 58 (try (destruct k as [| k]; [cbn [flush_regs] in Hx; cbn [flush_data flush_ph] in Hd |])).
        - (* 0: lui t0 *)
          pose proof (reg_only _ _ _ _ _ Hx (abi_reg T.x1 l) eq_refl) as X1.
          destruct (flush_0 n b s Hc Hpc M0) as (s' & Ho & Hl & Hpc' & X5).
          exists s'. split; [exact Ho |].
          apply (flush_next_ins l sg s s' fs fl 0 1 sel r); [lia | exact Hpc | flush_bo Hl Hb | exact Hpc' | flush_rg Hl | flush_sd Hl Hd].
        - (* 1: addi t0 *)
          destruct Hx as (X1 & X5).
          destruct (flush_1 n b s _ Hc Hpc X5 M1) as (s' & Ho & Hl & Hpc' & X5').
          exists s'. split; [exact Ho |].
          apply (flush_next_ins l sg s s' fs fl 1 2 sel r); [lia | exact Hpc | flush_bo Hl Hb | exact Hpc' | flush_rg Hl | flush_sd Hl Hd].
        - (* 2: sw ra, 24(t0) *)
          destruct Hx as (X1 & X5). destruct Hd as (Hg & Hlo).
          destruct (flush_2 n b s _ Hc Hpc X5 X1 M2) as (s' & Ho & Hl & Hpc').
          exists s'. split; [exact Ho |].
          apply (flush_next_ins l sg s s' fs fl 2 3 sel r); [lia | exact Hpc | flush_bs Hl Hb | exact Hpc' | flush_rg Hl |].
          cbn [flush_data flush_ph]. rewrite (proj1 Hl). cbn [st_mem].
          destruct (flush_data_ra0 l _ Hlo) as (A & B). split; [exact Hg |]. split; [exact A | exact B].
        - (* 3: srli t1, ra, 32 *)
          destruct Hx as (X1 & X5).
          destruct (flush_3 n b s _ Hc Hpc X1 (abi_range T.x1 l) M3) as (s' & Ho & Hl & Hpc' & X6).
          exists s'. split; [exact Ho |].
          apply (flush_next_ins l sg s s' fs fl 3 4 sel r); [lia | exact Hpc | flush_bo Hl Hb | exact Hpc' | flush_rg Hl | flush_sd Hl Hd].
        - (* 4: sw t1, 28(t0) *)
          destruct Hx as (X5 & X6). destruct Hd as (Hg & Hlo & H18).
          destruct (flush_4 n b s _ Hc Hpc X5 X6 M4) as (s' & Ho & Hl & Hpc').
          exists s'. split; [exact Ho |].
          apply (flush_next_ins l sg s s' fs fl 4 5 sel r); [lia | exact Hpc | flush_bs Hl Hb | exact Hpc' | flush_rg Hl |].
          cbn [flush_data flush_ph]. rewrite (proj1 Hl). cbn [st_mem].
          destruct (flush_data_ra l _ Hlo H18) as (A & B). split; [exact Hg |]. split; [exact A | exact B].
        - (* 5: lw t1, 0(t0) *)
          rename Hx into X5. pose proof Hd as (Hg & Hlo & Hra).
          destruct (flush_5 n b s (mw (st_mem l) 0x100000) Hc Hpc X5
                  (mem_read_of_mw _ _ _ (flush_lo24_mw l _ 0x100000 Hlo ltac:(lia))) (mw_range _ _) M5)
                  as (s' & Ho & Hl & Hpc' & X6).
          exists s'. split; [exact Ho |].
          apply (flush_next_ins l sg s s' fs fl 5 6 sel r); [lia | exact Hpc | flush_bo Hl Hb | exact Hpc' | flush_rg Hl | flush_sd Hl Hd].
        - (* 6: addi t2, zero, 1 *)
          destruct Hx as (X5 & X6).
          destruct (flush_6 n b s Hc Hpc M6) as (s' & Ho & Hl & Hpc' & X7).
          exists s'. split; [exact Ho |].
          apply (flush_next_ins l sg s s' fs fl 6 7 sel r); [lia | exact Hpc | flush_bo Hl Hb | exact Hpc' | flush_rg Hl | flush_sd Hl Hd].
        - (* 7: bne t1, t2 *)
          destruct Hx as (X5 & X6 & X7). pose proof Hd as (Hg & Hlo & Hra).
          destruct (flush_flag l fs fl sg Hg) as [(Hs & E1) | (Hs & E02)].
          + assert (Hm : flush_sx (mw (st_mem l) 0x100000) mod 2 ^ 64 = 1 mod 2 ^ 64) by (rewrite E1; reflexivity).
            destruct (flush_7_n n b s _ _ Hc Hpc X6 X7 Hm M7) as (s' & Ho & Hl & Hpc').
            exists s'. split; [exact Ho |].
            destruct (flush_open l sg (st_mem s) fs fl Hg Hlo Hra Hs) as (Hdm & H0).
            apply (flush_next_ins l sg s s' fs fl 7 8 (fbyte fl 0) r);
                    [lia | exact Hpc | flush_bo Hl Hb | exact Hpc' | flush_rg Hl |].
            cbn [flush_data flush_ph]. rewrite (proj1 Hl). split; [exact Hdm | exact H0].
          + assert (Hm : flush_sx (mw (st_mem l) 0x100000) mod 2 ^ 64 <> 1 mod 2 ^ 64)
                    by (destruct E02 as [E | E]; rewrite E; vm_compute; discriminate).
            destruct (flush_7_t n b s _ _ Hc Hpc X6 X7 Hm M7) as (s' & Ho & Hl & Hpc').
            exists s'. split; [exact Ho |].
            apply (flush_next_ins l sg s s' fs fl 7 48 sel (-1)); [lia | exact Hpc | flush_bo Hl Hb | exact Hpc' | flush_rg Hl |].
            cbn [flush_data flush_ph]. rewrite (proj1 Hl). exact (flush_early l sg _ fs fl Hg Hlo Hra Hs).
        - (* 8: addi t1, zero, 2 *)
          rename Hx into X5.
          destruct (flush_8 n b s Hc Hpc M8) as (s' & Ho & Hl & Hpc' & X6).
          exists s'. split; [exact Ho |].
          apply (flush_next_ins l sg s s' fs fl 8 9 sel r); [lia | exact Hpc | flush_bo Hl Hb | exact Hpc' | flush_rg Hl | flush_sd Hl Hd].
        - (* 9: sw t1, 0(t0) *)
          destruct Hx as (X5 & X6). destruct Hd as (Hdm & H0).
          destruct (flush_9 n b s _ Hc Hpc X5 X6 M9) as (s' & Ho & Hl & Hpc').
          exists s'. split; [exact Ho |].
          apply (flush_next_ins l sg s s' fs fl 9 10 sel r); [lia | exact Hpc | flush_bs Hl Hb | exact Hpc' | flush_rg Hl |].
          cbn [flush_data flush_ph]. rewrite (proj1 Hl). cbn [st_mem].
          split; [apply (flush_dm_w0 _ _ _ _ _ _ _ _ _ 2 Hdm); lia | exact H0].
        - (* 10: lw t1, 4(t0) *)
          rename Hx into X5. pose proof Hd as ((_ & _ & _ & Hsel & _ & E4 & _) & _).
          destruct (flush_10 n b s sel Hc Hpc X5 (mem_read_of_mw _ _ _ E4) ltac:(lia) M10)
                  as (s' & Ho & Hl & Hpc' & X6).
          rewrite flush_sext in X6 by lia.
          exists s'. split; [exact Ho |].
          apply (flush_next_ins l sg s s' fs fl 10 11 sel r); [lia | exact Hpc | flush_bo Hl Hb | exact Hpc' | flush_rg Hl | flush_sd Hl Hd].
        - (* 11: slli t1, t1, 3 *)
          destruct Hx as (X5 & X6). pose proof Hd as ((_ & _ & _ & Hsel & _) & _).
          destruct (flush_11 n b s sel Hc Hpc X6 ltac:(lia) M11) as (s' & Ho & Hl & Hpc' & X6').
          exists s'. split; [exact Ho |].
          apply (flush_next_ins l sg s s' fs fl 11 12 sel r); [lia | exact Hpc | flush_bo Hl Hb | exact Hpc' | flush_rg Hl | flush_sd Hl Hd].
        - (* 12: addi a2, zero, 16 *)
          destruct Hx as (X5 & X6).
          destruct (flush_12 n b s Hc Hpc M12) as (s' & Ho & Hl & Hpc' & X12).
          exists s'. split; [exact Ho |].
          apply (flush_next_ins l sg s s' fs fl 12 13 sel r); [lia | exact Hpc | flush_bo Hl Hb | exact Hpc' | flush_rg Hl | flush_sd Hl Hd].
        - (* 13: sub a2, a2, t1 *)
          destruct Hx as (X5 & X6 & X12).
          destruct (flush_13 n b s _ _ Hc Hpc X12 X6 M13) as (s' & Ho & Hl & Hpc' & X12').
          exists s'. split; [exact Ho |].
          apply (flush_next_ins l sg s s' fs fl 13 14 sel r); [lia | exact Hpc | flush_bo Hl Hb | exact Hpc' | flush_rg Hl | flush_sd Hl Hd].
        - (* 14: addi a0, t0, 8 *)
          destruct Hx as (X5 & X12).
          destruct (flush_14 n b s _ Hc Hpc X5 M14) as (s' & Ho & Hl & Hpc' & X10).
          exists s'. split; [exact Ho |].
          apply (flush_next_ins l sg s s' fs fl 14 15 sel r); [lia | exact Hpc | flush_bo Hl Hb | exact Hpc' | flush_rg Hl | flush_sd Hl Hd].
        - (* 15: addi a1, zero, 8 *)
          destruct Hx as (X12 & X10).
          destruct (flush_15 n b s Hc Hpc M15) as (s' & Ho & Hl & Hpc' & X11).
          exists s'. split; [exact Ho |].
          apply (flush_next_ins l sg s s' fs fl 15 16 sel r); [lia | exact Hpc | flush_bo Hl Hb | exact Hpc' | flush_rg Hl | flush_sd Hl Hd].
        - (* 16: lui ra *)
          destruct Hx as (X12 & X10 & X11).
          destruct (flush_16 n b s Hc Hpc M16) as (s' & Ho & Hl & Hpc' & X1).
          exists s'. split; [exact Ho |].
          apply (flush_next_ins l sg s s' fs fl 16 17 sel r); [lia | exact Hpc | flush_bo Hl Hb | exact Hpc' | flush_rg Hl | flush_sd Hl Hd].
        - (* 17: jalr ra: tl_file_pwrite *)
          destruct Hx as (X12 & X10 & X11 & X1).
          destruct (flush_17 n b s Hc Hpc X1 M17) as (s' & Ho & Hl & He' & Hpc' & X1').
          exists s'. split; [exact Ho |].
          apply (flush_next_fil l sg s s' fs fl 17 0 sel r);
                  [lia | lia | exact Hpc | reflexivity | flush_be Hl He' Hb | exact Hpc' | flush_rg Hl | flush_sd Hl Hd].
        - (* 18: addi t1, zero, 8 *)
          destruct Hx as (X10 & Xr).
          destruct (flush_18 n b s Hc Hpc M18) as (s' & Ho & Hl & Hpc' & X6).
          exists s'. split; [exact Ho |].
          apply (flush_next_ins l sg s s' fs fl 18 19 sel r); [lia | exact Hpc | flush_bo Hl Hb | exact Hpc' | flush_rg Hl | flush_sd Hl Hd].
        - (* 19: bne a0, t1 *)
          destruct Hx as (X10 & Xr & X6). destruct Hd as (Hdm & Hor).
          destruct (Z.eq_dec r 8) as [E | E].
          + assert (Hm : r mod 2 ^ 64 = 8 mod 2 ^ 64) by (rewrite E; reflexivity).
            destruct (flush_19_n n b s _ _ Hc Hpc X10 X6 Hm M19) as (s' & Ho & Hl & Hpc').
            exists s'. split; [exact Ho |].
            destruct Hor as [(_ & H1) | (Hne & _)]; [| contradiction].
            apply (flush_next_ins l sg s s' fs fl 19 20 sel r); [lia | exact Hpc | flush_bo Hl Hb | exact Hpc' | flush_rg Hl |].
            cbn [flush_data flush_ph]. rewrite (proj1 Hl). split; [exact Hdm | exact H1].
          + assert (Hm : r mod 2 ^ 64 <> 8 mod 2 ^ 64)
                    by (intros Em; apply E; exact (proj1 (flush_mod_eq r 8 Xr ltac:(lia)) Em)).
            destruct (flush_19_t n b s _ _ Hc Hpc X10 X6 Hm M19) as (s' & Ho & Hl & Hpc').
            exists s'. split; [exact Ho |].
            destruct Hor as [(Heq & _) | (_ & Hold)]; [contradiction |].
            apply (flush_next_ins l sg s s' fs fl 19 48 sel (-1)); [lia | exact Hpc | flush_bo Hl Hb | exact Hpc' | flush_rg Hl |].
            cbn [flush_data flush_ph]. rewrite (proj1 Hl).
            exact (flush_err _ _ _ _ _ _ _ _ _ Hdm (flush_rec_old sg fl Hold)).
        - (* 20: lui ra *)
          destruct (flush_20 n b s Hc Hpc M20) as (s' & Ho & Hl & Hpc' & X1).
          exists s'. split; [exact Ho |].
          apply (flush_next_ins l sg s s' fs fl 20 21 sel r); [lia | exact Hpc | flush_bo Hl Hb | exact Hpc' | flush_rg Hl | flush_sd Hl Hd].
        - (* 21: jalr ra: tl_file_fdatasync *)
          rename Hx into X1.
          destruct (flush_21 n b s Hc Hpc X1 M21) as (s' & Ho & Hl & He' & Hpc' & X1').
          exists s'. split; [exact Ho |].
          apply (flush_next_fil l sg s s' fs fl 21 1 sel r);
                  [lia | lia | exact Hpc | reflexivity | flush_be Hl He' Hb | exact Hpc' | flush_rg Hl | flush_sd Hl Hd].
        - (* 22: bne a0, zero *)
          destruct Hx as (X10 & Xr). destruct Hd as (Hdm & Hor).
          destruct (Z.eq_dec r 0) as [E | E].
          + assert (Hm : r mod 2 ^ 64 = 0 mod 2 ^ 64) by (rewrite E; reflexivity).
            destruct (flush_22_n n b s _ Hc Hpc X10 Hm M22) as (s' & Ho & Hl & Hpc').
            exists s'. split; [exact Ho |].
            destruct Hor as [(_ & H2) | (Hne & _)]; [| contradiction].
            apply (flush_next_ins l sg s s' fs fl 22 23 sel r); [lia | exact Hpc | flush_bo Hl Hb | exact Hpc' | flush_rg Hl |].
            cbn [flush_data flush_ph]. rewrite (proj1 Hl). split; [exact Hdm | exact H2].
          + assert (Hm : r mod 2 ^ 64 <> 0 mod 2 ^ 64)
                    by (intros Em; apply E; exact (proj1 (flush_mod_eq r 0 Xr ltac:(lia)) Em)).
            destruct (flush_22_t n b s _ Hc Hpc X10 Hm M22) as (s' & Ho & Hl & Hpc').
            exists s'. split; [exact Ho |].
            destruct Hor as [(Heq & _) | (_ & Hold)]; [contradiction |].
            apply (flush_next_ins l sg s s' fs fl 22 48 sel (-1)); [lia | exact Hpc | flush_bo Hl Hb | exact Hpc' | flush_rg Hl |].
            cbn [flush_data flush_ph]. rewrite (proj1 Hl).
            exact (flush_err _ _ _ _ _ _ _ _ _ Hdm (flush_rec_old sg fl Hold)).
        - (* 23: lui t0 *)
          destruct (flush_23 n b s Hc Hpc M23) as (s' & Ho & Hl & Hpc' & X5).
          exists s'. split; [exact Ho |].
          apply (flush_next_ins l sg s s' fs fl 23 24 sel r); [lia | exact Hpc | flush_bo Hl Hb | exact Hpc' | flush_rg Hl | flush_sd Hl Hd].
        - (* 24: addi t0 *)
          rename Hx into X5.
          destruct (flush_24 n b s _ Hc Hpc X5 M24) as (s' & Ho & Hl & Hpc' & X5').
          exists s'. split; [exact Ho |].
          apply (flush_next_ins l sg s s' fs fl 24 25 sel r); [lia | exact Hpc | flush_bo Hl Hb | exact Hpc' | flush_rg Hl | flush_sd Hl Hd].
        - (* 25: lw t1, 4(t0) *)
          rename Hx into X5. pose proof Hd as ((_ & _ & _ & Hsel & _ & E4 & _) & _).
          destruct (flush_25 n b s sel Hc Hpc X5 (mem_read_of_mw _ _ _ E4) ltac:(lia) M25)
                  as (s' & Ho & Hl & Hpc' & X6).
          rewrite flush_sext in X6 by lia.
          exists s'. split; [exact Ho |].
          apply (flush_next_ins l sg s s' fs fl 25 26 sel r); [lia | exact Hpc | flush_bo Hl Hb | exact Hpc' | flush_rg Hl | flush_sd Hl Hd].
        - (* 26: xori t1, t1, 1 *)
          destruct Hx as (X5 & X6). pose proof Hd as ((_ & _ & _ & Hsel & _) & _).
          destruct (flush_26 n b s sel Hc Hpc X6 ltac:(lia) M26) as (s' & Ho & Hl & Hpc' & X6').
          rewrite (flush_lxor sel Hsel) in X6'.
          exists s'. split; [exact Ho |].
          apply (flush_next_ins l sg s s' fs fl 26 27 sel r); [lia | exact Hpc | flush_bo Hl Hb | exact Hpc' | flush_rg Hl | flush_sd Hl Hd].
        - (* 27: sw t1, 4(t0) *)
          destruct Hx as (X5 & X6). destruct Hd as (Hdm & H2). pose proof Hdm as (_ & _ & _ & Hsel & _).
          destruct (flush_27 n b s _ Hc Hpc X5 X6 M27) as (s' & Ho & Hl & Hpc').
          exists s'. split; [exact Ho |].
          apply (flush_next_ins l sg s s' fs fl 27 28 sel r); [lia | exact Hpc | flush_bs Hl Hb | exact Hpc' | flush_rg Hl |].
          cbn [flush_data flush_ph]. rewrite (proj1 Hl). cbn [st_mem].
          split; [apply (flush_dm_w4 _ _ _ _ _ _ _ _ _ (1 - sel) Hdm); lia | exact H2].
        - (* 28: addi a0, t0, 4 *)
          rename Hx into X5.
          destruct (flush_28 n b s _ Hc Hpc X5 M28) as (s' & Ho & Hl & Hpc' & X10).
          exists s'. split; [exact Ho |].
          apply (flush_next_ins l sg s s' fs fl 28 29 sel r); [lia | exact Hpc | flush_bo Hl Hb | exact Hpc' | flush_rg Hl | flush_sd Hl Hd].
        - (* 29: addi a1, zero, 1 *)
          rename Hx into X10.
          destruct (flush_29 n b s Hc Hpc M29) as (s' & Ho & Hl & Hpc' & X11).
          exists s'. split; [exact Ho |].
          apply (flush_next_ins l sg s s' fs fl 29 30 sel r); [lia | exact Hpc | flush_bo Hl Hb | exact Hpc' | flush_rg Hl | flush_sd Hl Hd].
        - (* 30: addi a2, zero, 0 *)
          destruct Hx as (X10 & X11).
          destruct (flush_30 n b s Hc Hpc M30) as (s' & Ho & Hl & Hpc' & X12).
          exists s'. split; [exact Ho |].
          apply (flush_next_ins l sg s s' fs fl 30 31 sel r); [lia | exact Hpc | flush_bo Hl Hb | exact Hpc' | flush_rg Hl | flush_sd Hl Hd].
        - (* 31: lui ra *)
          destruct Hx as (X10 & X11 & X12).
          destruct (flush_31 n b s Hc Hpc M31) as (s' & Ho & Hl & Hpc' & X1).
          exists s'. split; [exact Ho |].
          apply (flush_next_ins l sg s s' fs fl 31 32 sel r); [lia | exact Hpc | flush_bo Hl Hb | exact Hpc' | flush_rg Hl | flush_sd Hl Hd].
        - (* 32: jalr ra: tl_file_pwrite *)
          destruct Hx as (X10 & X11 & X12 & X1).
          destruct (flush_32 n b s Hc Hpc X1 M32) as (s' & Ho & Hl & He' & Hpc' & X1').
          exists s'. split; [exact Ho |].
          apply (flush_next_fil l sg s s' fs fl 32 2 sel r);
                  [lia | lia | exact Hpc | reflexivity | flush_be Hl He' Hb | exact Hpc' | flush_rg Hl | flush_sd Hl Hd].
        - (* 33: addi t1, zero, 1 *)
          destruct Hx as (X10 & Xr).
          destruct (flush_33 n b s Hc Hpc M33) as (s' & Ho & Hl & Hpc' & X6).
          exists s'. split; [exact Ho |].
          apply (flush_next_ins l sg s s' fs fl 33 34 sel r); [lia | exact Hpc | flush_bo Hl Hb | exact Hpc' | flush_rg Hl | flush_sd Hl Hd].
        - (* 34: bne a0, t1 *)
          destruct Hx as (X10 & Xr & X6). destruct Hd as (Hdm & Hor).
          destruct (Z.eq_dec r 1) as [E | E].
          + assert (Hm : r mod 2 ^ 64 = 1 mod 2 ^ 64) by (rewrite E; reflexivity).
            destruct (flush_34_n n b s _ _ Hc Hpc X10 X6 Hm M34) as (s' & Ho & Hl & Hpc').
            exists s'. split; [exact Ho |].
            destruct Hor as [(_ & H3) | (Hne & _)]; [| contradiction].
            apply (flush_next_ins l sg s s' fs fl 34 35 sel r); [lia | exact Hpc | flush_bo Hl Hb | exact Hpc' | flush_rg Hl |].
            cbn [flush_data flush_ph]. rewrite (proj1 Hl). split; [exact Hdm | exact H3].
          + assert (Hm : r mod 2 ^ 64 <> 1 mod 2 ^ 64)
                    by (intros Em; apply E; exact (proj1 (flush_mod_eq r 1 Xr ltac:(lia)) Em)).
            destruct (flush_34_t n b s _ _ Hc Hpc X10 X6 Hm M34) as (s' & Ho & Hl & Hpc').
            exists s'. split; [exact Ho |].
            destruct Hor as [(Heq & _) | (_ & Hmix)]; [contradiction |].
            pose proof Hdm as (_ & Hbd & _ & Hsel & _).
            apply (flush_next_ins l sg s s' fs fl 34 48 sel (-1)); [lia | exact Hpc | flush_bo Hl Hb | exact Hpc' | flush_rg Hl |].
            cbn [flush_data flush_ph]. rewrite (proj1 Hl).
            exact (flush_err _ _ _ _ _ _ _ _ _ Hdm (flush_rec_mix sg sel fl Hsel Hbd Hmix)).
        - (* 35: lui ra *)
          destruct (flush_35 n b s Hc Hpc M35) as (s' & Ho & Hl & Hpc' & X1).
          exists s'. split; [exact Ho |].
          apply (flush_next_ins l sg s s' fs fl 35 36 sel r); [lia | exact Hpc | flush_bo Hl Hb | exact Hpc' | flush_rg Hl | flush_sd Hl Hd].
        - (* 36: jalr ra: tl_file_fdatasync *)
          rename Hx into X1.
          destruct (flush_36 n b s Hc Hpc X1 M36) as (s' & Ho & Hl & He' & Hpc' & X1').
          exists s'. split; [exact Ho |].
          apply (flush_next_fil l sg s s' fs fl 36 3 sel r);
                  [lia | lia | exact Hpc | reflexivity | flush_be Hl He' Hb | exact Hpc' | flush_rg Hl | flush_sd Hl Hd].
        - (* 37: bne a0, zero *)
          destruct Hx as (X10 & Xr). destruct Hd as (Hdm & Hor).
          destruct (Z.eq_dec r 0) as [E | E].
          + assert (Hm : r mod 2 ^ 64 = 0 mod 2 ^ 64) by (rewrite E; reflexivity).
            destruct (flush_37_n n b s _ Hc Hpc X10 Hm M37) as (s' & Ho & Hl & Hpc').
            exists s'. split; [exact Ho |].
            destruct Hor as [(_ & H4) | (Hne & _)]; [| contradiction].
            apply (flush_next_ins l sg s s' fs fl 37 38 sel r); [lia | exact Hpc | flush_bo Hl Hb | exact Hpc' | flush_rg Hl |].
            cbn [flush_data flush_ph]. rewrite (proj1 Hl). split; [exact Hdm | exact H4].
          + assert (Hm : r mod 2 ^ 64 <> 0 mod 2 ^ 64)
                    by (intros Em; apply E; exact (proj1 (flush_mod_eq r 0 Xr ltac:(lia)) Em)).
            destruct (flush_37_t n b s _ Hc Hpc X10 Hm M37) as (s' & Ho & Hl & Hpc').
            exists s'. split; [exact Ho |].
            destruct Hor as [(Heq & _) | (_ & Hmix)]; [contradiction |].
            pose proof Hdm as (_ & Hbd & _ & Hsel & _).
            apply (flush_next_ins l sg s s' fs fl 37 48 sel (-1)); [lia | exact Hpc | flush_bo Hl Hb | exact Hpc' | flush_rg Hl |].
            cbn [flush_data flush_ph]. rewrite (proj1 Hl).
            exact (flush_err _ _ _ _ _ _ _ _ _ Hdm (flush_rec_mix sg sel fl Hsel Hbd Hmix)).
        - (* 38: lui t0 *)
          destruct (flush_38 n b s Hc Hpc M38) as (s' & Ho & Hl & Hpc' & X5).
          exists s'. split; [exact Ho |].
          apply (flush_next_ins l sg s s' fs fl 38 39 sel r); [lia | exact Hpc | flush_bo Hl Hb | exact Hpc' | flush_rg Hl | flush_sd Hl Hd].
        - (* 39: addi t0 *)
          rename Hx into X5.
          destruct (flush_39 n b s _ Hc Hpc X5 M39) as (s' & Ho & Hl & Hpc' & X5').
          exists s'. split; [exact Ho |].
          apply (flush_next_ins l sg s s' fs fl 39 40 sel r); [lia | exact Hpc | flush_bo Hl Hb | exact Hpc' | flush_rg Hl | flush_sd Hl Hd].
        - (* 40: lw t1, 8(t0) *)
          rename Hx into X5. pose proof Hd as ((_ & Hbd & _ & _ & _ & _ & E8 & _) & _). unfold sbnd in Hbd.
          destruct (flush_40 n b s _ Hc Hpc X5 (mem_read_of_mw _ _ _ E8) ltac:(lia) M40)
                  as (s' & Ho & Hl & Hpc' & X6).
          rewrite flush_sext in X6 by lia.
          exists s'. split; [exact Ho |].
          apply (flush_next_ins l sg s s' fs fl 40 41 sel r); [lia | exact Hpc | flush_bo Hl Hb | exact Hpc' | flush_rg Hl | flush_sd Hl Hd].
        - (* 41: sw t1, 16(t0) *)
          destruct Hx as (X5 & X6). destruct Hd as (Hdm & H4). pose proof Hdm as (_ & Hbd & _). unfold sbnd in Hbd.
          destruct (flush_41 n b s _ Hc Hpc X5 X6 M41) as (s' & Ho & Hl & Hpc').
          exists s'. split; [exact Ho |].
          apply (flush_next_ins l sg s s' fs fl 41 42 sel r); [lia | exact Hpc | flush_bs Hl Hb | exact Hpc' | flush_rg Hl |].
          cbn [flush_data flush_ph]. rewrite (proj1 Hl). cbn [st_mem].
          split; [apply (flush_dm_w16 _ _ _ _ _ _ _ _ _ _ Hdm); lia | exact H4].
        - (* 42: lw t1, 12(t0) *)
          rename Hx into X5. pose proof Hd as ((_ & Hbd & _ & _ & _ & _ & _ & E12 & _) & _). unfold sbnd in Hbd.
          destruct (flush_42 n b s _ Hc Hpc X5 (mem_read_of_mw _ _ _ E12) ltac:(lia) M42)
                  as (s' & Ho & Hl & Hpc' & X6).
          rewrite flush_sext in X6 by lia.
          exists s'. split; [exact Ho |].
          apply (flush_next_ins l sg s s' fs fl 42 43 sel r); [lia | exact Hpc | flush_bo Hl Hb | exact Hpc' | flush_rg Hl | flush_sd Hl Hd].
        - (* 43: sw t1, 20(t0) *)
          destruct Hx as (X5 & X6). destruct Hd as (Hdm & H4). pose proof Hdm as (_ & Hbd & _). unfold sbnd in Hbd.
          destruct (flush_43 n b s _ Hc Hpc X5 X6 M43) as (s' & Ho & Hl & Hpc').
          exists s'. split; [exact Ho |].
          apply (flush_next_ins l sg s s' fs fl 43 44 sel r); [lia | exact Hpc | flush_bs Hl Hb | exact Hpc' | flush_rg Hl |].
          cbn [flush_data flush_ph]. rewrite (proj1 Hl). cbn [st_mem].
          split; [apply (flush_dm_w20 _ _ _ _ _ _ _ _ _ _ Hdm); lia | exact H4].
        - (* 44: addi t1, zero, 1 *)
          rename Hx into X5.
          destruct (flush_44 n b s Hc Hpc M44) as (s' & Ho & Hl & Hpc' & X6).
          exists s'. split; [exact Ho |].
          apply (flush_next_ins l sg s s' fs fl 44 45 sel r); [lia | exact Hpc | flush_bo Hl Hb | exact Hpc' | flush_rg Hl | flush_sd Hl Hd].
        - (* 45: sw t1, 0(t0) *)
          destruct Hx as (X5 & X6). destruct Hd as (Hdm & H4).
          destruct (flush_45 n b s _ Hc Hpc X5 X6 M45) as (s' & Ho & Hl & Hpc').
          exists s'. split; [exact Ho |].
          apply (flush_next_ins l sg s s' fs fl 45 46 sel 0); [lia | exact Hpc | flush_bs Hl Hb | exact Hpc' | flush_rg Hl |].
          cbn [flush_data flush_ph]. rewrite (proj1 Hl). cbn [st_mem].
          apply (flush_ok _ _ _ _ _ sel); [apply (flush_dm_w0 _ _ _ _ _ _ _ _ _ 1 Hdm); lia | exact H4].
        - (* 46: addi a0, zero, 0 *)
          subst r.
          destruct (flush_46 n b s Hc Hpc M46) as (s' & Ho & Hl & Hpc' & X10).
          exists s'. split; [exact Ho |].
          apply (flush_next_ins l sg s s' fs fl 46 47 sel 0); [lia | exact Hpc | flush_bo Hl Hb | exact Hpc' | flush_rg Hl | flush_sd Hl Hd].
        - (* 47: jal *)
          rename Hx into X10.
          destruct (flush_47 n b s Hc Hpc M47) as (s' & Ho & Hl & Hpc').
          exists s'. split; [exact Ho |].
          apply (flush_next_ins l sg s s' fs fl 47 49 sel r); [lia | exact Hpc | flush_bo Hl Hb | exact Hpc' | flush_rg Hl | flush_sd Hl Hd].
        - (* 48: addi a0, zero, -1 *)
          subst r.
          destruct (flush_48 n b s Hc Hpc M48) as (s' & Ho & Hl & Hpc' & X10).
          exists s'. split; [exact Ho |].
          apply (flush_next_ins l sg s s' fs fl 48 49 sel (-1)); [lia | exact Hpc | flush_bo Hl Hb | exact Hpc' | flush_rg Hl | flush_sd Hl Hd].
        - (* 49: lui t0 *)
          rename Hx into X10.
          destruct (flush_49 n b s Hc Hpc M49) as (s' & Ho & Hl & Hpc' & X5).
          exists s'. split; [exact Ho |].
          apply (flush_next_ins l sg s s' fs fl 49 50 sel r); [lia | exact Hpc | flush_bo Hl Hb | exact Hpc' | flush_rg Hl | flush_sd Hl Hd].
        - (* 50: addi t0 *)
          destruct Hx as (X10 & X5).
          destruct (flush_50 n b s _ Hc Hpc X5 M50) as (s' & Ho & Hl & Hpc' & X5').
          exists s'. split; [exact Ho |].
          apply (flush_next_ins l sg s s' fs fl 50 51 sel r); [lia | exact Hpc | flush_bo Hl Hb | exact Hpc' | flush_rg Hl | flush_sd Hl Hd].
        - (* 51: lw t1, 28(t0) *)
          destruct Hx as (X10 & X5). pose proof Hd as (_ & _ & _ & _ & R0 & R1).
          destruct (flush_51 n b s _ Hc Hpc X5 (mem_read_of_mw _ _ _ R1) (flush_ra_hi l) M51)
                  as (s' & Ho & Hl & Hpc' & X6).
          exists s'. split; [exact Ho |].
          apply (flush_next_ins l sg s s' fs fl 51 52 sel r); [lia | exact Hpc | flush_bo Hl Hb | exact Hpc' | flush_rg Hl | flush_sd Hl Hd].
        - (* 52: slli t1, t1, 32 *)
          destruct Hx as (X10 & X5 & X6).
          destruct (flush_sx_mod _ _ _ X6) as (X6m & Hr6).
          destruct (flush_52 n b s _ Hc Hpc X6m Hr6 M52) as (s' & Ho & Hl & Hpc' & X6').
          apply (flush_hi_reg _ (abi_ra l / 2 ^ 32) _ (flush_ra_hi l)) in X6'.
          exists s'. split; [exact Ho |].
          apply (flush_next_ins l sg s s' fs fl 52 53 sel r); [lia | exact Hpc | flush_bo Hl Hb | exact Hpc' | flush_rg Hl | flush_sd Hl Hd].
        - (* 53: lw ra, 24(t0) *)
          destruct Hx as (X10 & X5 & X6). pose proof Hd as (_ & _ & _ & _ & R0 & R1).
          destruct (flush_53 n b s _ Hc Hpc X5 (mem_read_of_mw _ _ _ R0) (flush_ra_lo l) M53)
                  as (s' & Ho & Hl & Hpc' & X1).
          exists s'. split; [exact Ho |].
          apply (flush_next_ins l sg s s' fs fl 53 54 sel r); [lia | exact Hpc | flush_bo Hl Hb | exact Hpc' | flush_rg Hl | flush_sd Hl Hd].
        - (* 54: slli ra, ra, 32 *)
          destruct Hx as (X10 & X6 & X1).
          destruct (flush_sx_mod _ _ _ X1) as (X1m & Hr1).
          destruct (flush_54 n b s _ Hc Hpc X1m Hr1 M54) as (s' & Ho & Hl & Hpc' & X1').
          apply (flush_hi_reg _ (abi_ra l mod 2 ^ 32) _ (flush_ra_lo l)) in X1'.
          exists s'. split; [exact Ho |].
          apply (flush_next_ins l sg s s' fs fl 54 55 sel r); [lia | exact Hpc | flush_bo Hl Hb | exact Hpc' | flush_rg Hl | flush_sd Hl Hd].
        - (* 55: srli ra, ra, 32 *)
          destruct Hx as (X10 & X6 & X1).
          destruct (flush_55 n b s _ Hc Hpc X1 (flush_hi_range _ (flush_ra_lo l)) M55)
                  as (s' & Ho & Hl & Hpc' & X1').
          rewrite Z.div_mul in X1' by discriminate.
          exists s'. split; [exact Ho |].
          apply (flush_next_ins l sg s s' fs fl 55 56 sel r); [lia | exact Hpc | flush_bo Hl Hb | exact Hpc' | flush_rg Hl | flush_sd Hl Hd].
        - (* 56: or ra, ra, t1 *)
          destruct Hx as (X10 & X6 & X1).
          destruct (flush_56 n b s _ _ Hc Hpc X1 (flush_lo_range _ (flush_ra_lo l)) X6
                  (flush_hi_range _ (flush_ra_hi l)) M56) as (s' & Ho & Hl & Hpc' & X1').
          rewrite (flush_ra_split (abi_ra l) (abi_range T.x1 l)) in X1'.
          exists s'. split; [exact Ho |].
          apply (flush_next_ins l sg s s' fs fl 56 57 sel r); [lia | exact Hpc | flush_bo Hl Hb | exact Hpc' | flush_rg Hl | flush_sd Hl Hd].
        - (* 57: jalr zero, ra *)
          destruct Hx as (X10 & X1). pose proof He as (_ & _ & Hev & _).
          destruct (flush_57 n b s _ Hc Hpc X1 Hev M57) as (s' & Ho & Hl & He' & Hpc').
          exists s'. split; [exact Ho |]. right.
          exact (flush_ret l sg s s' fs fl r Hb X10 Hd Hl He' Hpc').
        - lia.
Qed.

(* ========================================================================== *)
(* The other steps and facts of a point                                       *)
(* ========================================================================== *)

(* A tick keeps the point. *)
Lemma flush_tick l sg p sel r s s' fs fl :
        only flush_tk s s' ->
        flush_pt l sg p sel r s fs fl ->
                flush_pt l sg p sel r s' fs fl /\ flush_m s' = flush_m s.
Proof.
        intros Hl (Hk & Hb & Hpc & Hx & Hd).
        split; [| exact (flush_m_tk s s' Hl)].
        split; [exact Hk |].
        split; [exact (flush_base_only _ _ _ _ Hl Hb eq_refl) |].
        split; [exact (reg_only _ _ _ _ _ Hl Hpc eq_refl) |].
        split; [| rewrite (proj1 Hl); exact Hd].
        destruct p as [k | j]; cbn [flush_pt_ok] in Hk.
        - do 58 (destruct k as [| k];
                  [cbn [flush_regs] in Hx |- *;
                   first
                          [ exact (flush_tk_trans _ _ _ Hx Hl)
                          | repeat match goal with H : _ /\ _ |- _ => destruct H end; regs_after Hl ] |]).
          lia.
        - do 4 (destruct j as [| j];
                  [cbn [flush_regs] in Hx |- *;
                   repeat match goal with H : _ /\ _ |- _ => destruct H end; regs_after Hl |]).
          lia.
Qed.

Lemma flush_in_sec_ins k s :
        (k < 58)%nat ->
        reg T.PC (0x12000 + 4 * Z.of_nat k) s ->
                in_sec Oflush s.
Proof.
        intros Hk Hpc. unfold in_sec. cbn [op_addr sec_of].
        destruct flush_sizes as (_ & _ & _ & _ & S4 & _). rewrite S4.
        rewrite (reg_pc _ _ Hpc) by lia. lia.
Qed.

Lemma flush_fil_pc_range j :
        0x14200 <= flush_fil_pc j <= 0x14300.
Proof.
        destruct j as [| [| [| j]]]; cbn [flush_fil_pc]; lia.
Qed.

Lemma flush_not_code j s :
        reg T.PC (flush_fil_pc j) s ->
                ~ in_code s.
Proof.
        intros Hpc (x & Hx). unfold in_sec in Hx. pose proof (flush_fil_pc_range j) as Hp.
        rewrite (reg_pc _ _ Hpc) in Hx by lia.
        destruct flush_sizes as (S0 & S1 & S2 & S3 & S4 & S5).
        destruct x; cbn [op_addr sec_of] in Hx; rewrite ?S0, ?S1, ?S2, ?S3, ?S4, ?S5 in Hx; lia.
Qed.

Lemma flush_fop_ins k s :
        (k < 58)%nat ->
        reg T.PC (0x12000 + 4 * Z.of_nat k) s ->
                fop_at s = None.
Proof.
        intros Hk Hpc. unfold fop_at. cbv zeta. rewrite (reg_pc _ _ Hpc) by lia.
        repeat match goal with
                | |- context [?a =? ?b] => destruct (Z.eqb_spec a b); [lia |]
                end.
        reflexivity.
Qed.

Lemma flush_fop_fil j s :
        (j < 4)%nat ->
        reg T.PC (flush_fil_pc j) s ->
                fop_at s = Some (flush_fil_op j).
Proof.
        intros Hj Hpc. pose proof (flush_fil_pc_range j) as Hp. unfold fop_at. cbv zeta.
        rewrite (reg_pc _ _ Hpc) by lia.
        destruct j as [| [| [| [| j]]]]; [reflexivity | reflexivity | reflexivity | reflexivity | lia].
Qed.

(* The precondition of a call of the file. *)
Lemma flush_fil_pre l sg j sel r s fs fl :
        flush_pt l sg (flush_Fil j) sel r s fs fl ->
                fop_at s = Some (flush_fil_op j)
                /\ fpre (flush_fil_op j) s fs
                /\ abi_ra s <> _pc_addr s.
Proof.
        intros (Hj & Hb & Hpc & Hx & Hd). cbn [flush_pt_ok flush_pt_pc] in Hj, Hpc.
        pose proof (flush_precond l s Hb) as Hp.
        pose proof (flush_fil_pc_range j) as Hr.
        split; [exact (flush_fop_fil j s Hj Hpc) |].
        assert (Ea : abi_ra s = flush_fil_ra j).
        { exact (reg_abi _ _ _ (flush_fil_x1 _ _ _ _ _ _ Hj Hx)
                  ltac:(destruct j as [| [| [| j]]]; cbn [flush_fil_ra]; lia)). }
        assert (Ep : _pc_addr s = flush_fil_pc j) by exact (reg_pc _ _ Hpc ltac:(lia)).
        rewrite Ea, Ep.
        destruct j as [| [| [| [| j]]]]; [| | | | lia]; cbn [flush_fil_op fpre flush_fil_pc flush_fil_ra flush_regs] in *;
                cbn [flush_data flush_ph] in Hd.
        - destruct Hx as (X12 & X10 & X11 & X1). destruct Hd as ((_ & _ & Hfs & _) & _).
          assert (E0 : abi_arg0 s = 0x100000 + 8) by exact (reg_abi _ _ _ X10 ltac:(lia)).
          assert (E1 : abi_arg1 s = 8) by exact (reg_abi _ _ _ X11 ltac:(lia)).
          rewrite E0, E1. split; [split; [exact Hp | split; [exact Hfs | lia]] | lia].
        - destruct Hd as ((_ & _ & Hfs & _) & _).
          split; [split; [exact Hp | exact Hfs] | lia].
        - destruct Hx as (X10 & X11 & X12 & X1). destruct Hd as ((_ & _ & Hfs & _) & _).
          assert (E0 : abi_arg0 s = 0x100000 + 4) by exact (reg_abi _ _ _ X10 ltac:(lia)).
          assert (E1 : abi_arg1 s = 1) by exact (reg_abi _ _ _ X11 ltac:(lia)).
          rewrite E0, E1. split; [split; [exact Hp | split; [exact Hfs | lia]] | lia].
        - destruct Hd as ((_ & _ & Hfs & _) & _).
          split; [split; [exact Hp | exact Hfs] | lia].
Qed.

Lemma flush_fil_next l sg s s' fs fl j k sel r :
        (k < 58)%nat ->
        0x12000 + 4 * Z.of_nat k = flush_fil_ra j ->
        flush_m s = 2 * (0x120e8 - flush_fil_ra j) + 1 ->
        _pc_addr s' = flush_fil_ra j ->
        flush_base l s' ->
        flush_regs l sg (flush_Ins k) sel r s' ->
        flush_data l sg (flush_Ins k) sel r (st_mem s') fs fl ->
                exists p sel' r', flush_pt l sg p sel' r' s' fs fl /\ 0 <= flush_m s' < flush_m s.
Proof.
        intros Hk Ek Hm Hpc Hb Hr Hd. exists (flush_Ins k), sel, r.
        assert (Hpc' : reg T.PC (0x12000 + 4 * Z.of_nat k) s') by (apply pc_reg; rewrite Hpc; exact (eq_sym Ek)).
        split; [split; [exact Hk |]; split; [exact Hb |]; split; [exact Hpc' |]; split; assumption |].
        rewrite Hm, (flush_m_ins k s' Hk Hpc'). lia.
Qed.

(* The return of a call of the file. *)
Lemma flush_fil_step l sg j sel r s s' fs fl fs' fl' :
        flush_pt l sg (flush_Fil j) sel r s fs fl ->
        fret (flush_fil_op j) s fs fl s' fs' fl' ->
                exists p sel' r', flush_pt l sg p sel' r' s' fs' fl' /\ 0 <= flush_m s' < flush_m s.
Proof.
        intros (Hj & Hb & Hpc & Hx & Hd) Hf. cbn [flush_pt_ok flush_pt_pc] in Hj, Hpc.
        pose proof (flush_fil_x1 _ _ _ _ _ _ Hj Hx) as Hra.
        pose proof (flush_m_fil j s Hj Hpc Hra) as Hm.
        assert (Ea : abi_ra s = flush_fil_ra j).
        { exact (reg_abi _ _ _ Hra ltac:(destruct j as [| [| [| j]]]; cbn [flush_fil_ra]; lia)). }
        assert (Hc : FG.stepcond s s' /\ fs' = fs).
        { destruct j as [| [| [| [| j]]]]; cbn [flush_fil_op fret] in Hf; [tauto | tauto | tauto | tauto | lia]. }
        destruct Hc as ((Ha & Hmem & Hret) & ->).
        unfold abi_opt_stepcond_preserve_mem in Hmem. unfold abi_opt_stepcond_return in Hret.
        rewrite Ea in Hret.
        pose proof (flush_base_ret l s s' Ha Hmem Hb) as Hb'.
        destruct (flush_reg_signed T.x10 s') as (X10 & Xr).
        destruct j as [| [| [| [| j]]]]; [| | | | lia]; cbn [flush_fil_op fret flush_regs] in Hf, Hx;
                cbn [flush_data flush_ph] in Hd.
        - (* tl_file_pwrite of the new slot *)
          destruct Hf as (_ & Hw & _). destruct Hx as (X12 & X10' & X11 & X1). destruct Hd as (Hdm & H0).
          pose proof Hdm as (_ & _ & _ & Hsel & _).
          assert (E0 : abi_arg0 s = 0x100000 + 8) by exact (reg_abi _ _ _ X10' ltac:(lia)).
          assert (E1 : abi_arg1 s = 8) by exact (reg_abi _ _ _ X11 ltac:(lia)).
          assert (E2 : abi_signed_arg2 s = 16 - sel * 2 ^ 3)
                  by exact (flush_signed_reg _ _ _ X12 ltac:(lia)).
          rewrite E0, E1, E2 in Hw.
          apply (flush_fil_next l sg s s' fs fl' 0 18 sel (abi_signed_res0 s'));
                  [lia | reflexivity | exact Hm | exact Hret | exact Hb' | |].
          + cbn [flush_regs]. split; [exact X10 | exact Xr].
          + cbn [flush_data flush_ph]. rewrite <- Hmem. split; [exact Hdm |].
            exact (flush_t1 sg sel s fl fl' _ Hsel H0 Hw).
        - (* tl_file_fdatasync *)
          destruct Hf as (_ & Hs & _). destruct Hd as (Hdm & H1).
          pose proof Hdm as (_ & _ & _ & Hsel & _ & _ & E8 & E12 & _).
          apply (flush_fil_next l sg s s' fs fl' 1 22 sel (abi_signed_res0 s'));
                  [lia | reflexivity | exact Hm | exact Hret | exact Hb' | |].
          + cbn [flush_regs]. split; [exact X10 | exact Xr].
          + cbn [flush_data flush_ph]. rewrite <- Hmem. split; [exact Hdm |].
            exact (flush_t2 sg sel (st_mem s) fl fl' _ Hsel E8 E12 H1 Hs).
        - (* tl_file_pwrite of the selector *)
          destruct Hf as (_ & Hw & _). destruct Hx as (X10' & X11 & X12 & X1). destruct Hd as (Hdm & H2).
          pose proof Hdm as (_ & _ & _ & Hsel & _ & E4 & _).
          assert (E0 : abi_arg0 s = 0x100000 + 4) by exact (reg_abi _ _ _ X10' ltac:(lia)).
          assert (E1 : abi_arg1 s = 1) by exact (reg_abi _ _ _ X11 ltac:(lia)).
          assert (E2 : abi_signed_arg2 s = 0) by exact (flush_signed_reg _ _ _ X12 ltac:(lia)).
          rewrite E0, E1, E2 in Hw.
          apply (flush_fil_next l sg s s' fs fl' 2 33 sel (abi_signed_res0 s'));
                  [lia | reflexivity | exact Hm | exact Hret | exact Hb' | |].
          + cbn [flush_regs]. split; [exact X10 | exact Xr].
          + cbn [flush_data flush_ph]. rewrite <- Hmem. split; [exact Hdm |].
            exact (flush_t3 sg sel s fl fl' _ Hsel E4 H2 Hw).
        - (* tl_file_fdatasync *)
          destruct Hf as (_ & Hs & _). destruct Hd as (Hdm & H3).
          pose proof Hdm as (_ & Hbd & _ & Hsel & _).
          apply (flush_fil_next l sg s s' fs fl' 3 37 sel (abi_signed_res0 s'));
                  [lia | reflexivity | exact Hm | exact Hret | exact Hb' | |].
          + cbn [flush_regs]. split; [exact X10 | exact Xr].
          + cbn [flush_data flush_ph]. rewrite <- Hmem. split; [exact Hdm |].
            exact (flush_t4 sg sel fl fl' _ Hsel Hbd H3 Hs).
Qed.

(* ========================================================================== *)
(* The reset                                                                  *)
(* ========================================================================== *)

Lemma flush_f2_mix sg sel fl :
        flush_f_2 sg sel fl ->
                flush_f_mix sg sel fl.
Proof.
        intros (H0 & Hc & Hl0 & Hl1 & Hf). split; [| split; [exact Hl0 | split; [exact Hl1 | exact Hf]]].
        rewrite (cands_clean fl 0 Hc). intros le [<- | []]. left. exact H0.
Qed.

Lemma flush_data_rec l sg p sel r m fs fl :
        flush_data l sg p sel r m fs fl ->
                rec_ok fl (hid Oflush sg).
Proof.
        unfold flush_data. destruct (flush_ph p).
        - intros (Hg & _). exact (G_rec_hid Oflush l fs fl sg Hg).
        - intros (Hg & _). exact (G_rec_hid Oflush l fs fl sg Hg).
        - intros (Hg & _). exact (G_rec_hid Oflush l fs fl sg Hg).
        - intros (_ & Hold & _). exact (flush_rec_hid fl sg (flush_rec_old sg fl Hold)).
        - intros (_ & Hold & _). exact (flush_rec_hid fl sg (flush_rec_old sg fl Hold)).
        - intros (_ & [(_ & (Hold & _) & _) | (_ & Hold)]); exact (flush_rec_hid fl sg (flush_rec_old sg fl Hold)).
        - intros (_ & (Hold & _) & _). exact (flush_rec_hid fl sg (flush_rec_old sg fl Hold)).
        - intros ((_ & Hbd & _ & Hsel & _) & [(_ & H2) | (_ & Hold)]).
          + exact (flush_rec_hid fl sg (flush_rec_mix sg sel fl Hsel Hbd (flush_f2_mix sg sel fl H2))).
          + exact (flush_rec_hid fl sg (flush_rec_old sg fl Hold)).
        - intros ((_ & Hbd & _ & Hsel & _) & H2).
          exact (flush_rec_hid fl sg (flush_rec_mix sg sel fl Hsel Hbd (flush_f2_mix sg sel fl H2))).
        - intros ((_ & Hbd & _ & Hsel & _) & H2).
          exact (flush_rec_hid fl sg (flush_rec_mix sg sel fl Hsel Hbd (flush_f2_mix sg sel fl H2))).
        - intros ((_ & Hbd & _ & Hsel & _) & [(_ & Hmix & _) | (_ & Hmix)]);
                  exact (flush_rec_hid fl sg (flush_rec_mix sg sel fl Hsel Hbd Hmix)).
        - intros ((_ & Hbd & _ & Hsel & _) & (Hmix & _)).
          exact (flush_rec_hid fl sg (flush_rec_mix sg sel fl Hsel Hbd Hmix)).
        - intros ((_ & Hbd & _ & Hsel & _) & [(_ & Hm & Hf & _) | (_ & Hmix)]).
          + exact (flush_rec_hid fl sg (flush_rec_new sg fl Hm Hf)).
          + exact (flush_rec_hid fl sg (flush_rec_mix sg sel fl Hsel Hbd Hmix)).
        - intros (_ & Hm & Hf & _). exact (flush_rec_hid fl sg (flush_rec_new sg fl Hm Hf)).
        - intros (_ & Hm & Hf & _). exact (flush_rec_hid fl sg (flush_rec_new sg fl Hm Hf)).
        - intros (_ & Hm & Hf & _). exact (flush_rec_hid fl sg (flush_rec_new sg fl Hm Hf)).
        - intros (_ & _ & _ & Hr & _). exact Hr.
        - intros [].
Qed.

(* The label is the first point. *)
Lemma flush_lab_pt l sg p sel r s fs fl :
        flush_pt l sg p sel r s fs fl ->
        _pc_addr s = 0x12000 ->
                p = flush_Ins 0.
Proof.
        intros (Hk & _ & Hpc & _) E. destruct p as [k | j]; cbn [flush_pt_ok flush_pt_pc] in Hk, Hpc.
        - rewrite (reg_pc _ _ Hpc) in E by lia. f_equal. lia.
        - pose proof (flush_fil_pc_range j). rewrite (reg_pc _ _ Hpc) in E by lia. lia.
Qed.

(* ========================================================================== *)
(* The contract                                                               *)
(* ========================================================================== *)

Definition flush_C (l : state) (sg : L.state) (s : state) (fs : option bool) (fl : FT.log) : Prop :=
        exists p sel r, flush_pt l sg p sel r s fs fl.

Definition flush_M (l : state) (sg : L.state) (s : state) (fs : option bool) (fl : FT.log) : nat :=
        Z.to_nat (flush_m s).

Lemma flush_c_entry l sg fs fl :
        _pc_addr l = op_addr Oflush ->
        E_precond e_static l ->
        G l fs fl sg ->
        L.st_arg sg = arg_of Oflush (zt l) ->
                flush_C l sg l fs fl.
Proof.
        intros H0 He Hg _. exists (flush_Ins 0), 0, 0.
        split; [cbn [flush_pt_ok]; lia |].
        split; [split; [exact H0 |]; split; [exact He |]; split; [exact (proj1 (proj2 He)) |];
                split; [apply abi_stepcond_refl | intros a _; reflexivity] |].
        split; [apply pc_reg; exact H0 |].
        split; [apply only_refl |].
        cbn [flush_data flush_ph]. split; [exact Hg | intros a _; reflexivity].
Qed.

Lemma flush_c_in l sg s fs fl :
        flush_C l sg s fs fl ->
                (in_sec Oflush s \/ fop_at s <> None)
                /\ conf_default s
                /\ code_ok s
                /\ (pc_internal e_static s = true \/ _pc_addr s = op_addr Oflush).
Proof.
        intros (p & sel & r & Hp). pose proof Hp as (Hk & Hb & Hpc & Hx & Hd).
        pose proof Hb as (_ & He & Hc & _ & Ho).
        split; [| split; [exact Hc | split; [exact (flush_code_ok l s He Ho) |]]].
        - destruct p as [k | j]; cbn [flush_pt_ok flush_pt_pc] in Hk, Hpc.
          + left. exact (flush_in_sec_ins k s Hk Hpc).
          + right. rewrite (flush_fop_fil j s Hk Hpc). discriminate.
        - rewrite flush_pint_pc. destruct p as [k | j]; cbn [flush_pt_ok flush_pt_pc] in Hk, Hpc.
          + destruct k as [| k].
            * right. rewrite (reg_pc _ _ Hpc) by lia. reflexivity.
            * left. rewrite (reg_pc _ _ Hpc) by lia. apply flush_pint_ins. lia.
          + left. pose proof (flush_fil_pc_range j). rewrite (reg_pc _ _ Hpc) by lia.
            destruct j as [| [| [| [| j]]]]; [| | | | lia]; vm_compute; reflexivity.
Qed.

Lemma flush_c_lab l sg s fs fl :
        flush_C l sg s fs fl ->
        _pc_addr s = op_addr Oflush ->
                lab_eq l s.
Proof.
        intros (p & sel & r & Hp) E.
        pose proof (flush_lab_pt l sg p sel r s fs fl Hp E) as ->.
        destruct Hp as (_ & _ & _ & Hx & _). exact (flush_tk_lab l s Hx).
Qed.

Lemma flush_c_file l sg s fs fl y :
        flush_C l sg s fs fl ->
        fop_at s = Some y ->
                fpre y s fs /\ abi_ra s <> _pc_addr s.
Proof.
        intros (p & sel & r & Hp) Hy. destruct p as [k | j].
        - pose proof Hp as (Hk & _ & Hpc & _). cbn [flush_pt_ok flush_pt_pc] in Hk, Hpc.
          rewrite (flush_fop_ins k s Hk Hpc) in Hy. discriminate.
        - destruct (flush_fil_pre l sg j sel r s fs fl Hp) as (Hf & Hpre & Hne).
          rewrite Hf in Hy. injection Hy as <-. split; assumption.
Qed.

Lemma flush_c_enabled l sg s fs fl :
        flush_C l sg s fs fl ->
        in_code s ->
                exists s', exec_eval_step_1 s s' /\ s' <> s.
Proof.
        intros (p & sel & r & (Hk & Hb & Hpc & Hx & Hd)) Hin.
        destruct p as [k | j]; cbn [flush_pt_ok flush_pt_pc] in Hk, Hpc.
        - destruct (proj2 (step_tla s (fun s' => flush_next l sg s s' fs fl)
                  (flush_ins_step l sg k sel r s fs fl Hk Hb Hpc Hx Hd))) as (s' & Hs & Hn).
          exists s'. split; [exact Hs |]. intros ->.
          destruct Hn as [(p' & sel' & r' & _ & Hm) | (Ha & _)]; [lia |].
          rewrite (reg_pc _ _ Hpc) in Ha by lia. rewrite (flush_in_log k Hk) in Ha. discriminate.
        - exfalso. exact (flush_not_code j s Hpc Hin).
Qed.

Lemma flush_c_reset l sg s fs fl :
        flush_C l sg s fs fl ->
                rec_ok fl (if Z.eqb (_pc_addr s) (op_addr Oflush) then sg else hid Oflush sg).
Proof.
        intros (p & sel & r & Hp).
        destruct (Z.eqb_spec (_pc_addr s) (op_addr Oflush)) as [E | E].
        - pose proof (flush_lab_pt l sg p sel r s fs fl Hp E) as ->.
          destruct Hp as (_ & _ & _ & _ & Hd). cbn [flush_data flush_ph] in Hd. destruct Hd as (Hg & _).
          exact (G_rec l fs fl sg Hg).
        - destruct Hp as (_ & _ & _ & _ & Hd). exact (flush_data_rec _ _ _ _ _ _ _ _ Hd).
Qed.

Lemma flush_c_step l sg s fs fl s' fs' fl' :
        flush_C l sg s fs fl ->
        STEP s fs fl s' fs' fl' ->
        s' <> s ->
                RET Oflush l sg s s' fs' fl'
                \/ (flush_C l sg s' fs' fl'
                    /\ ((flush_M l sg s' fs' fl' < flush_M l sg s fs fl)%nat
                        \/ (exec_eval_step_2 s s' /\ flush_M l sg s' fs' fl' = flush_M l sg s fs fl))).
Proof.
        intros (p & sel & r & Hp) (Hcode & Hfile) _.
        pose proof Hp as (Hk & Hb & Hpc & Hx & Hd).
        unfold flush_M.
        destruct p as [k | j]; cbn [flush_pt_ok flush_pt_pc] in Hk, Hpc.
        - destruct (Hcode (ex_intro _ Oflush (flush_in_sec_ins k s Hk Hpc))) as ([Hs | Hs] & -> & ->).
          + destruct (proj1 (step_tla s (fun s' => flush_next l sg s s' fs fl)
                    (flush_ins_step l sg k sel r s fs fl Hk Hb Hpc Hx Hd)) s' Hs)
                    as [(p' & sel' & r' & Hp' & Hm) | Hret].
            * right. split; [exists p', sel', r'; exact Hp' |]. left. apply Z2Nat.inj_lt; lia.
            * left. exact Hret.
          + destruct (flush_tick l sg _ sel r s s' fs fl (tick_tla s s' Hs) Hp) as (Hp' & Hm).
            right. split; [exists (flush_Ins k), sel, r; exact Hp' |]. right. split; [exact Hs |]. rewrite Hm. reflexivity.
        - destruct (flush_fil_pre l sg j sel r s fs fl Hp) as (Hf & Hpre & _).
          destruct (flush_fil_step l sg j sel r s s' fs fl fs' fl' Hp (Hfile _ Hf Hpre)) as (p' & sel' & r' & Hp' & Hm).
          right. split; [exists p', sel', r'; exact Hp' |]. left. apply Z2Nat.inj_lt; lia.
Qed.

Lemma flush_c_move l sg s fs fl s' :
        flush_C l sg s fs fl ->
        in_code s ->
        exec_eval_step_1 s s' ->
                _pc_addr s' <> _pc_addr s.
Proof.
        intros (p & sel & r & (Hk & Hb & Hpc & Hx & Hd)) Hin Hs E.
        destruct p as [k | j]; cbn [flush_pt_ok flush_pt_pc] in Hk, Hpc.
        - destruct (proj1 (step_tla s (fun s' => flush_next l sg s s' fs fl)
                  (flush_ins_step l sg k sel r s fs fl Hk Hb Hpc Hx Hd)) s' Hs)
                  as [(p' & sel' & r' & _ & Hm) | (Ha & _)].
          + assert (Hpc' : reg T.PC (0x12000 + 4 * Z.of_nat k) s')
                    by (apply pc_reg; rewrite E; exact (reg_pc _ _ Hpc ltac:(lia))).
            rewrite (flush_m_ins k s Hk Hpc), (flush_m_ins k s' Hk Hpc') in Hm. lia.
          + rewrite E, (reg_pc _ _ Hpc) in Ha by lia. rewrite (flush_in_log k Hk) in Ha. discriminate.
        - exact (flush_not_code j s Hpc Hin).
Qed.

Lemma flush_c_abi l sg s fs fl :
        flush_C l sg s fs fl ->
                abi_stepcond l s.
Proof.
        intros (p & sel & r & _ & (_ & _ & _ & H & _) & _). exact H.
Qed.

Definition contract_flush : contract Oflush :=
        {| C := flush_C ;
           M := flush_M ;
           c_entry := flush_c_entry ;
           c_in := flush_c_in ;
           c_lab := flush_c_lab ;
           c_file := flush_c_file ;
           c_enabled := flush_c_enabled ;
           c_reset := flush_c_reset ;
           c_step := flush_c_step ;
           c_move := flush_c_move ;
           c_abi := flush_c_abi |}.
