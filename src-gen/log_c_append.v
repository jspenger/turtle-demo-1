(* SPDX-License-Identifier: NoAssertionLicense *)
(* GENERATED_BY_AI: CLAUDE_FABLE_5_2 OR OPUS_5_5 *)

(* The contract of tl_log_append. *)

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
Require Import turtle.demo.log.gen.ins_append_0.
Require Import turtle.demo.log.gen.ins_append_1.
Require Import turtle.demo.log.gen.ins_append_2.
Require Import turtle.demo.log.gen.ins_append_3.
Require Import turtle.demo.log.gen.ins_append_4.
Require Import turtle.demo.log.gen.ins_append_5.
Require Import turtle.demo.log.gen.ins_append_6.
Require Import turtle.demo.log.gen.ins_append_7.
Require Import turtle.demo.log.gen.ins_append_8.

Module T := rv64d_types.
Module L := turtle.demo.log.tl_log_spec_tla.
Module FT := turtle.demo.log.tl_file_spec_tla.
Module FG := turtle.demo.log.tl_file_spec.

#[local] Open Scope Z_scope.

(* ========================================================================== *)
(* Arithmetic                                                                 *)
(* ========================================================================== *)

(* The value of `lw`: the word, sign extended. *)
Definition append_sx (v : Z) : Z :=
        if v <? 2 ^ 31 then v else v - 2 ^ 32.

Lemma append_sx_small v :
        0 <= v < 2 ^ 31 ->
                append_sx v = v.
Proof.
        intros H. unfold append_sx. destruct (Z.ltb_spec v (2 ^ 31)); lia.
Qed.

Lemma append_reg_mod rr v v' s :
        reg rr v s ->
        v mod 2 ^ 64 = v' mod 2 ^ 64 ->
                reg rr v' s.
Proof.
        unfold reg. intros H E. rewrite H. apply definitions.bv_eq.
        rewrite !definitions.Z_to_bv_unsigned. unfold definitions.bv_wrap, definitions.bv_modulus.
        change (2 ^ Z.of_N 64) with (2 ^ 64). exact E.
Qed.

Lemma append_reg_in rr v s :
        reg rr v s ->
                reg rr (v mod 2 ^ 64) s.
Proof.
        intros H. apply (append_reg_mod rr v); [exact H |]. rewrite Z.mod_mod by lia. reflexivity.
Qed.

Lemma append_sx_shl v :
        0 <= v < 2 ^ 32 ->
                (append_sx v mod 2 ^ 64 * 2 ^ 32) mod 2 ^ 64 = (v * 2 ^ 32) mod 2 ^ 64.
Proof.
        intros H. rewrite Z.mul_mod_idemp_l by lia. unfold append_sx.
        destruct (Z.ltb_spec v (2 ^ 31)); [reflexivity |].
        replace ((v - 2 ^ 32) * 2 ^ 32) with (v * 2 ^ 32 + (-1) * 2 ^ 64) by lia.
        rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma append_lor a :
        Z.lor (a mod 2 ^ 32) (a / 2 ^ 32 * 2 ^ 32) = a.
Proof.
        apply Z.bits_inj'. intros i Hi. rewrite Z.lor_spec.
        rewrite <- Z.shiftl_mul_pow2 by lia.
        destruct (Z.lt_ge_cases i 32).
        - rewrite Z.mod_pow2_bits_low by lia. rewrite Z.shiftl_spec_low by lia. apply orb_false_r.
        - rewrite Z.mod_pow2_bits_high by lia. rewrite Z.shiftl_spec by lia.
          rewrite Z.div_pow2_bits by lia. replace (i - 32 + 32) with i by lia. reflexivity.
Qed.

Lemma append_land a :
        Z.land a (RING - 1) = a mod RING.
Proof.
        change (RING - 1) with (Z.ones 19). rewrite Z.land_ones by lia. reflexivity.
Qed.

Lemma append_hi a :
        0 <= a < 2 ^ 64 ->
                0 <= a / 2 ^ 32 < 2 ^ 32.
Proof.
        intros H. split; [apply Z.div_pos; lia |]. apply Z.div_lt_upper_bound; lia.
Qed.

Lemma append_mod_add a t of :
        of = a mod RING ->
        0 <= t ->
        of + t < RING ->
                (a + t) mod RING = of + t.
Proof.
        intros -> H1 H2. unfold RING in *.
        pose proof (Z.mod_pos_bound a 524288 ltac:(lia)).
        rewrite Z.add_mod by lia. rewrite (Z.mod_small t) by lia.
        apply Z.mod_small. lia.
Qed.

(* Two offsets less than `RING` apart are at different places of the ring. *)
Lemma append_noalias a o c of :
        of = a mod RING ->
        of + c <= RING ->
        a + c - RING <= o < a ->
                ring o < RING + of \/ RING + of + c <= ring o.
Proof.
        intros -> H1 H2. unfold ring, RING in *.
        pose proof (Z.div_mod a 524288 ltac:(lia)).
        pose proof (Z.mod_pos_bound a 524288 ltac:(lia)).
        pose proof (Z.div_mod o 524288 ltac:(lia)).
        pose proof (Z.mod_pos_bound o 524288 ltac:(lia)).
        lia.
Qed.

(* ========================================================================== *)
(* Memory                                                                     *)
(* ========================================================================== *)

Definition append_wm (m : memory) (off : Z) : Z :=
        mw m (TL + off).

Lemma append_rd m off v :
        append_wm m off = v ->
                _mem_read m (definitions.Z_to_bv 64 (TL + off)) 4 = definitions.Z_to_bv 32 v.
Proof.
        exact (mem_read_of_mw m (TL + off) v).
Qed.

Lemma append_wm_range m off :
        0 <= append_wm m off < 2 ^ 32.
Proof.
        apply mw_range.
Qed.

Lemma append_in_tl_false x :
        ~ (TL <= x < TL + 48) ->
                in_tl x = false.
Proof.
        intros H. unfold in_tl.
        destruct (Z.leb_spec TL x); destruct (Z.ltb_spec x (TL + 48)); cbn; [lia | reflexivity ..].
Qed.

Lemma append_in_tl_iff x :
        in_tl x = false ->
                ~ (TL <= x < TL + 48).
Proof.
        unfold in_tl. intros H.
        destruct (Z.leb_spec TL x); destruct (Z.ltb_spec x (TL + 48)); cbn in H; [discriminate H | lia ..].
Qed.

(* A word written into the data of tl_log. *)
Lemma append_store m a off v :
        a = TL + off ->
        0 <= off <= 44 ->
                append_wm (_mem_write m (definitions.Z_to_bv 64 a) 4 (definitions.Z_to_bv 32 v)) off = v mod 2 ^ 32
                /\ (forall o, 0 <= o <= 44 -> (o + 4 <= off \/ off + 4 <= o) ->
                        append_wm (_mem_write m (definitions.Z_to_bv 64 a) 4 (definitions.Z_to_bv 32 v)) o = append_wm m o)
                /\ (forall x, TL <= x < TL + off ->
                        mb (_mem_write m (definitions.Z_to_bv 64 a) 4 (definitions.Z_to_bv 32 v)) x = mb m x)
                /\ (forall b, in_tl (definitions.bv_unsigned b) = false ->
                        _mem_write m (definitions.Z_to_bv 64 a) 4 (definitions.Z_to_bv 32 v) b = m b).
Proof.
        intros -> Ho. unfold append_wm. split; [| split; [| split]].
        - apply mw_write_same; unfold TL; lia.
        - intros o Ho' Hd. apply mw_write_other; unfold TL in *; lia.
        - intros x Hx. apply mb_write_other; unfold TL in *; lia.
        - intros b Hb.
          assert (Hx : ~ (TL <= definitions.bv_unsigned (n := 64) b < TL + 48))
                  by (apply append_in_tl_iff; exact Hb).
          assert (Hr : 0 <= definitions.bv_unsigned (n := 64) b < 2 ^ 64)
                  by exact (definitions.bv_unsigned_in_range _ b).
          assert (E : mb (_mem_write m (definitions.Z_to_bv 64 (TL + off)) 4 (definitions.Z_to_bv 32 v))
                        (definitions.bv_unsigned (n := 64) b) = mb m (definitions.bv_unsigned (n := 64) b)).
          { apply mb_write_other; unfold TL in *; lia. }
          unfold mb in E. rewrite !definitions.Z_to_bv_bv_unsigned in E.
          apply definitions.bv_eq. exact E.
Qed.

(* A byte outside the data of tl_log, as at the label. *)
Lemma append_mb_out l s x :
        (forall a, in_tl (definitions.bv_unsigned a) = false -> st_mem s a = st_mem l a) ->
        0 <= x < 2 ^ 64 ->
        in_tl x = false ->
                mb (st_mem s) x = mb (st_mem l) x.
Proof.
        intros Hm Hx Ht. unfold mb. rewrite Hm; [reflexivity |].
        rewrite definitions.Z_to_bv_unsigned. unfold definitions.bv_wrap, definitions.bv_modulus.
        change (2 ^ Z.of_N 64) with (2 ^ 64). rewrite Z.mod_small by lia. exact Ht.
Qed.

Lemma append_nth_map (f : nat -> Z) n i :
        (i < n)%nat ->
                nth i (map f (seq 0 n)) 0 = f i.
Proof.
        intros H. rewrite (nth_indep _ 0 (f 0%nat)) by (rewrite length_map, length_seq; exact H).
        rewrite map_nth, seq_nth by exact H. reflexivity.
Qed.

Lemma append_bytes_nth s a n j :
        0 <= j < n ->
                nth (Z.to_nat j) (_mem_bytes s a n) 0 = mb (st_mem s) (a + j).
Proof.
        intros H. unfold _mem_bytes. rewrite append_nth_map by lia.
        unfold mb. rewrite Z2Nat.id by lia. reflexivity.
Qed.

Lemma append_bytes_len s a n :
        List.length (_mem_bytes s a n) = Z.to_nat n.
Proof.
        unfold _mem_bytes. rewrite length_map, length_seq. reflexivity.
Qed.

Lemma append_fg_nth s a n j :
        0 <= j < n ->
                nth (Z.to_nat j) (FG._mem_bytes s a n) 0 = mb (st_mem s) (a + j).
Proof.
        intros H. unfold FG._mem_bytes. rewrite append_nth_map by lia.
        unfold mb. rewrite Z2Nat.id by lia. reflexivity.
Qed.

Lemma append_fg_len s a n :
        List.length (FG._mem_bytes s a n) = Z.to_nat n.
Proof.
        unfold FG._mem_bytes. rewrite length_map, length_seq. reflexivity.
Qed.

(* ========================================================================== *)
(* Regs                                                                       *)
(* ========================================================================== *)

Lemma append_reg_signed rr v s :
        reg rr v s ->
        - 2 ^ 63 <= v < 2 ^ 63 ->
                _state_regs_to_signed_z s rr = v.
Proof.
        unfold reg, _state_regs_to_signed_z, st_regs_read, _regs_read. intros H Hv. rewrite H.
        rewrite definitions.Z_to_bv_signed. apply definitions.bv_swrap_small.
        change (definitions.bv_half_modulus 64) with (2 ^ 63). lia.
Qed.

Lemma append_signed_reg s rr :
        reg rr (_state_regs_to_signed_z s rr) s
        /\ - 2 ^ 63 <= _state_regs_to_signed_z s rr < 2 ^ 63.
Proof.
        pose proof (definitions.bv_signed_in_range 64
                (T.register_lookup (T.R_bitvector_64 rr) (st_regs s)) ltac:(discriminate)) as H.
        change (definitions.bv_half_modulus 64) with (2 ^ 63) in H.
        split; [| exact H].
        unfold reg, _state_regs_to_signed_z, st_regs_read, _regs_read.
        apply definitions.bv_eq_signed. rewrite definitions.Z_to_bv_signed.
        rewrite definitions.bv_swrap_small; [reflexivity |].
        change (definitions.bv_half_modulus 64) with (2 ^ 63). exact H.
Qed.

Lemma append_reg_signed_eq rr l s :
        reg rr (_state_regs_to_z l rr) s ->
                _state_regs_to_signed_z s rr = _state_regs_to_signed_z l rr.
Proof.
        unfold reg, _state_regs_to_signed_z, _state_regs_to_z, st_regs_read, _regs_read.
        intros H. rewrite H. rewrite definitions.Z_to_bv_bv_unsigned. reflexivity.
Qed.

(* A change of other regs, and of the landing pad to none expected,
        keeps `conf_default`. *)
Lemma append_conf_elp l s s' :
        (forallb (fun r => negb (reg_in l r)) preserve_conf_regs_elp = true ->
        only l s s' ->
        T.register_lookup (T.R_bitvector_1 T.elp) (st_regs s') = Values.mword_of_int 0 ->
        conf_default s ->
                conf_default s')%Z.
Proof.
        intros Hl Ho He Hi. apply (conf_keep s s'); [| exact Hi].
        apply (preserve_conf_only_elp l s s' Hl Ho). rewrite He. symmetry.
        destruct Hi as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hi & _). exact Hi.
Qed.

(* ========================================================================== *)
(* The facts of tl_log at the label                                           *)
(* ========================================================================== *)

Definition append_GM (l : state) (m : memory) (fs : option bool) (fl : FT.log) (sg : L.state) : Prop :=
        G (Build_state (st_regs l) m) fs fl sg.

Lemma append_G_mem s s' fs fl sg :
        st_mem s' = st_mem s ->
        G s fs fl sg ->
                G s' fs fl sg.
Proof.
        intros H HG. exact (G_tl s s' fs fl sg HG (tl_same_mem s s' H)).
Qed.

Lemma append_GM_of l s fs fl sg :
        G s fs fl sg ->
                append_GM l (st_mem s) fs fl sg.
Proof.
        apply append_G_mem. reflexivity.
Qed.

Lemma append_G_of l s fs fl sg :
        append_GM l (st_mem s) fs fl sg ->
                G s fs fl sg.
Proof.
        apply append_G_mem. reflexivity.
Qed.

(* `G` reads the words 0 to 20 of tl_log. *)
Lemma append_G_lo l m m' fs fl sg :
        (forall x, TL <= x < TL + 24 -> mb m' x = mb m x) ->
        append_GM l m fs fl sg ->
                append_GM l m' fs fl sg.
Proof.
        intros Hb. unfold append_GM, G, w. cbn [st_mem].
        assert (W : forall o, 0 <= o <= 20 -> mw m' (TL + o) = mw m (TL + o)).
        { intros o Ho. unfold mw. rewrite !Hb by (unfold TL; lia). reflexivity. }
        rewrite (W 0), (W 4), (W 8), (W 12), (W 16), (W 20) by lia.
        rewrite (Hb (TL + 5)), (Hb (TL + 6)), (Hb (TL + 7)) by (unfold TL; lia).
        exact (fun H => H).
Qed.

Definition append_stv (sg : L.state) : Z :=
        match L.st_setup sg with
                | None => 0
                | Some true => 1
                | Some false => 2
                end.

Lemma append_G_w0 l m fs fl sg :
        append_GM l m fs fl sg ->
                append_wm m 0 = append_stv sg.
Proof.
        unfold append_GM, G, append_stv. destruct (L.st_setup sg) as [[|] |]; intros (_ & H).
        - exact (proj1 H).
        - exact (proj1 H).
        - exact (proj1 H).
Qed.

Lemma append_GT l m fs fl sg :
        append_GM l m fs fl sg ->
        L.st_setup sg = Some true ->
                append_wm m 0 = 1
                /\ append_wm m 4 = fbyte fl 0
                /\ append_wm m 8 = L.st_truncate_offset sg
                /\ append_wm m 12 = L.log_nxt sg
                /\ append_wm m 16 = L.st_dur_lo sg
                /\ append_wm m 20 = L.st_dur_hi sg
                /\ fs = Some true
                /\ fmarks fl (L.st_dur_lo sg) (L.st_dur_hi sg)
                /\ fring fl sg (L.st_dur_lo sg) (L.st_dur_hi sg)
                /\ (forall o, L.st_dur_hi sg <= o < L.log_nxt sg ->
                        fbyte fl (ring o) = lbyte sg o
                        /\ FT.le_status (FT.log_find fl (ring o)) <> FT.les_undef).
Proof.
        unfold append_GM, G. intros (_ & H) E. rewrite E in H. exact H.
Qed.

Lemma append_GT_intro l m fs fl sg :
        sbnd sg ->
        L.st_setup sg = Some true ->
        append_wm m 0 = 1 ->
        append_wm m 4 = fbyte fl 0 ->
        append_wm m 8 = L.st_truncate_offset sg ->
        append_wm m 12 = L.log_nxt sg ->
        append_wm m 16 = L.st_dur_lo sg ->
        append_wm m 20 = L.st_dur_hi sg ->
        fs = Some true ->
        fmarks fl (L.st_dur_lo sg) (L.st_dur_hi sg) ->
        fring fl sg (L.st_dur_lo sg) (L.st_dur_hi sg) ->
        (forall o, L.st_dur_hi sg <= o < L.log_nxt sg ->
                fbyte fl (ring o) = lbyte sg o
                /\ FT.le_status (FT.log_find fl (ring o)) <> FT.les_undef) ->
                append_GM l m fs fl sg.
Proof.
        intros Hb E H0 H4 H8 H12 H16 H20 Hfs Hm Hf Hx. unfold append_GM, G. rewrite E.
        split; [exact Hb |]. exact (conj H0 (conj H4 (conj H8 (conj H12 (conj H16 (conj H20
                (conj Hfs (conj Hm (conj Hf Hx))))))))).
Qed.

(* `G` reads the fields of the spec, not its operation. *)
Lemma append_G_fields s fs fl sg sg' :
        G s fs fl sg ->
        L.st_setup sg' = L.st_setup sg ->
        L.st_log sg' = L.st_log sg ->
        L.st_truncate_offset sg' = L.st_truncate_offset sg ->
        L.st_dur_lo sg' = L.st_dur_lo sg ->
        L.st_dur_hi sg' = L.st_dur_hi sg ->
                G s fs fl sg'.
Proof.
        intros HG E1 E2 E3 E4 E5.
        assert (EN : L.log_nxt sg' = L.log_nxt sg) by (unfold L.log_nxt; rewrite E2; reflexivity).
        assert (EB : forall o, lbyte sg' o = lbyte sg o) by (intros o; unfold lbyte; rewrite EN, E2; reflexivity).
        assert (ER : forall f lo hi, fring f sg lo hi -> fring f sg' lo hi).
        { unfold fring. intros f lo hi H o Ho. rewrite EB. exact (H o Ho). }
        unfold G in *. destruct HG as (Hb & H). split.
        - unfold sbnd in *. rewrite EN, E3, E4, E5. exact Hb.
        - rewrite E1, E3, E4, E5, EN. destruct (L.st_setup sg) as [[|] |] eqn:ES.
          + destruct H as (H0 & H4 & H8 & H12 & H16 & H20 & Hfs & Hm & Hf & Hx).
            refine (conj H0 (conj H4 (conj H8 (conj H12 (conj H16 (conj H20
                    (conj Hfs (conj Hm (conj (ER _ _ _ Hf) _))))))))).
            intros o Ho. rewrite EB. exact (Hx o Ho).
          + destruct H as (H0 & Hr). split; [exact H0 |].
            intros l' Hl'. destruct (Hr l' Hl') as (lo & hi & Hm & Hf & Hc).
            exists lo, hi. split; [exact Hm |]. split; [exact (ER _ _ _ Hf) |].
            rewrite E3, E4, E5, EN.
            destruct Hc as [Hc | (_ & Hc)]; [left; exact Hc |].
            right. split; [left; exact E1 | exact Hc].
          + destruct H as (H0 & H5 & H6 & H7 & Hfs & Ha & Hm & Hf & Hn & Ht).
            exact (conj H0 (conj H5 (conj H6 (conj H7 (conj Hfs (conj Ha (conj Hm
                    (conj (ER _ _ _ Hf) (conj Hn Ht))))))))).
Qed.

(* `G` with a file that is the same at the marks and the ring of the log. *)
Lemma append_G_file l m fs fl fl' sg :
        append_GM l m fs fl sg ->
        L.st_setup sg = Some true ->
        (forall p, 0 <= p < 24 -> FT.log_find fl' p = FT.log_find fl p) ->
        (forall o, L.st_dur_lo sg <= o < L.log_nxt sg -> FT.log_find fl' (ring o) = FT.log_find fl (ring o)) ->
                append_GM l m fs fl' sg.
Proof.
        intros HG E Hlo Hr. pose proof HG as (Hb & _).
        pose proof (append_GT l m fs fl sg HG E) as (H0 & H4 & H8 & H12 & H16 & H20 & Hfs & Hm & Hf & Hx).
        pose proof Hb as (B0 & B1 & B2 & B3 & B4 & B5).
        assert (FB : forall p, 0 <= p < 24 -> fbyte fl' p = fbyte fl p)
                by (intros p Hp; unfold fbyte; rewrite Hlo by lia; reflexivity).
        assert (FC : forall p, 0 <= p < 24 -> fclean fl' p = fclean fl p)
                by (intros p Hp; unfold fclean; rewrite Hlo by lia; reflexivity).
        assert (F0 : fbyte fl' 0 = fbyte fl 0) by (apply FB; lia).
        apply append_GT_intro; try assumption.
        - rewrite F0. exact H4.
        - unfold fmarks in *. rewrite F0. destruct Hm as (Hs & Hc0 & Hi & Hw1 & Hw2).
          split; [exact Hs |]. split; [rewrite FC by lia; exact Hc0 |].
          split; [| split].
          + intros i Hi'. rewrite FC, FB by lia. exact (Hi i Hi').
          + unfold fword in *. rewrite !FB by lia. exact Hw1.
          + unfold fword in *. rewrite !FB by lia. exact Hw2.
        - intros o Ho. unfold fclean, fbyte. rewrite Hr by lia. exact (Hf o Ho).
        - intros o Ho. unfold fbyte. rewrite Hr by lia. exact (Hx o Ho).
Qed.

(* ========================================================================== *)
(* The file                                                                   *)
(* ========================================================================== *)

Ltac append_bool :=
        repeat match goal with
                | |- context [Z.leb ?a ?b] => destruct (Z.leb_spec a b)
                | |- context [Z.ltb ?a ?b] => destruct (Z.ltb_spec a b)
                end;
        cbn [andb].

Lemma append_pw_out fl bytes off r fl' p :
        FT.fs_op_pwrite fl bytes off r fl' ->
        (p < off \/ off + Z.of_nat (List.length bytes) <= p) ->
                FT.log_find fl' p = FT.log_find fl p.
Proof.
        intros [(Hr & _ & ->) | (_ & ->)] Hp.
        - rewrite find_pwrite, length_skipn. append_bool; try lia;
                rewrite find_pwrite, length_firstn; append_bool; first [reflexivity | lia].
        - rewrite find_pwrite. append_bool; first [reflexivity | lia].
Qed.

Lemma append_pw_in fl bytes off r fl' p :
        FT.fs_op_pwrite fl bytes off r fl' ->
        0 < r ->
        off <= p < off + r ->
                fbyte fl' p = nth (Z.to_nat (p - off)) bytes 0.
Proof.
        intros [(Hr & _ & ->) | (Hr & _)] H0 Hp; [| lia].
        unfold fbyte. rewrite find_pwrite, length_skipn. append_bool; try lia;
                rewrite find_pwrite, length_firstn; append_bool; try lia;
                cbn [FT.le_byte]; rewrite nth_firstn;
                destruct (Nat.ltb_spec (Z.to_nat (p - off)) (Z.to_nat r)); [reflexivity | lia].
Qed.

Lemma append_pw_in_st fl bytes off r fl' p :
        FT.fs_op_pwrite fl bytes off r fl' ->
        0 < r ->
        off <= p < off + r ->
                FT.le_status (FT.log_find fl' p) = FT.les_dirty.
Proof.
        intros [(Hr & _ & ->) | (Hr & _)] H0 Hp; [| lia].
        rewrite find_pwrite, length_skipn. append_bool; try lia;
                rewrite find_pwrite, length_firstn; append_bool; try lia; reflexivity.
Qed.

Lemma append_pw_r fl bytes off r fl' :
        FT.fs_op_pwrite fl bytes off r fl' ->
                r = -1 \/ 0 < r <= Z.of_nat (List.length bytes).
Proof.
        intros [(Hr & _) | (Hr & _)]; [right; exact Hr | left; exact Hr].
Qed.

(* ========================================================================== *)
(* The code                                                                   *)
(* ========================================================================== *)

Definition append_mrel (s s' : state) : Prop :=
        forall a, in_tl (definitions.bv_unsigned a) = false -> st_mem s' a = st_mem s a.

Lemma append_text_kept stmnts addr s s' :
        0 <= addr ->
        addr + Z.of_nat (List.length stmnts) * 4 <= TL ->
        append_mrel s s' ->
        _init_s_text stmnts addr s ->
                _init_s_text stmnts addr s'.
Proof.
        revert addr. induction stmnts as [| [ins] t IH]; intros addr H0 H1 Hm H; [exact I |].
        cbn [List.length] in H1. destruct H as (Ht & Hw). split.
        - apply IH; [lia | lia | exact Hm | exact Ht].
        - apply instr_mem_word in Hw.
          assert (Hk : mem_kept TL (TL + 48) s s').
          { intros a Ha. apply Hm. apply append_in_tl_false. exact Ha. }
          apply (mem_word_kept TL (TL + 48) addr _ s s' Hk) in Hw; [| lia | unfold TL in *; lia | lia].
          unfold mem_word in Hw. unfold st_mem_read. rewrite Hw.
          apply definitions.Z_to_bv_bv_unsigned.
Qed.

Lemma append_src_kept sec addr s s' :
        0 <= addr ->
        addr + _section_size sec <= TL ->
        append_mrel s s' ->
        exec_init_src_1 sec addr s ->
                exec_init_src_1 sec addr s'.
Proof.
        destruct sec as [l | l]; cbn [_section_size exec_init_src_1]; intros H0 H1 Hm.
        - exact (append_text_kept l addr s s' H0 H1 Hm).
        - apply init_s_data_bytes; [lia | unfold TL in *; lia |].
          intros a Ha. apply Hm. apply append_in_tl_false. lia.
Qed.

Lemma append_code_kept s s' :
        code_ok s ->
        append_mrel s s' ->
                code_ok s'.
Proof.
        intros (H1 & H2 & H3 & H4 & H5 & H6) Hm.
        split; [| split; [| split; [| split; [| split]]]];
                (eapply append_src_kept; [lia | apply Z.leb_le; vm_compute; reflexivity | exact Hm | eassumption]).
Qed.

Lemma append_code_mem s s' :
        st_mem s' = st_mem s ->
        code_ok s ->
                code_ok s'.
Proof.
        intros Hm (H1 & H2 & H3 & H4 & H5 & H6).
        split; [| split; [| split; [| split; [| split]]]];
                (eapply exec_init_src_1_mem; [exact Hm | eassumption]).
Qed.

Definition append_words : list Z :=
        1049271 :: 164499 :: 1223715 :: 33608467 :: 6467107 :: 172803 :: 1049491 :: 208867427 ::
        12755715 :: 16950147 :: 1081279411 :: 527927 :: 1082000307 :: 179561571 :: 11731891 ::
        1073745463 :: 163839587 :: 44212259 :: 33903507 :: 41067043 :: 45261859 :: 33728035 ::
        46313091 :: 42116483 :: 1104512435 :: 101024867 :: 12755715 :: 30606131 :: 527927 ::
        4294837139 :: 7566131 :: 1080951731 :: 11793507 :: 230803 :: 7210547 :: 33727747 ::
        33887507 :: 33903891 :: 37921667 :: 33788819 :: 7693619 :: 30737715 :: 82103 ::
        536903911 :: 44062307 :: 1049271 :: 164499 :: 46313091 :: 11439795 :: 64136739 ::
        4179619951 :: 12756227 :: 30737715 :: 10659363 :: 8388719 :: 4293920019 :: 1049271 ::
        164499 :: 29532931 :: 33755923 :: 25337987 :: 33591443 :: 33607827 :: 6348979 ::
        32871 :: nil.

(* The PC of a point of a call: an instruction, or the file. *)
Definition append_pc (k : nat) : Z :=
        if Nat.eqb k 65 then 0x14200 else 0x11400 + 4 * Z.of_nat k.

Lemma append_code_word s k :
        code_ok s ->
        (k < 65)%nat ->
                mem_word (append_pc k) (nth k append_words 0) s.
Proof.
        intros (_ & H & _) Hk.
        let l := eval vm_compute in (tl_log_append_sec e_static) in
        change (tl_log_append_sec e_static) with l in H.
        cbn [exec_init_src_1 _init_s_text] in H.
        repeat match goal with H : _ /\ _ |- _ => destruct H end.
        repeat match goal with H : st_mem_read _ _ 4 = _instr_to_bv _ |- _ => instr_word H end.
        do 65 (destruct k as [| k];
                [ match goal with |- mem_word ?a ?v _ =>
                        let a' := eval vm_compute in a in
                        let v' := eval vm_compute in v in
                        change (mem_word a' v' s); assumption
                  end | ]).
        lia.
Qed.

Lemma append_pc_range k :
        (k <= 65)%nat ->
                0 <= append_pc k < 2 ^ 64.
Proof.
        intros H. unfold append_pc. destruct (Nat.eqb k 65); lia.
Qed.

(* ========================================================================== *)
(* The facts of a call                                                        *)
(* ========================================================================== *)

(* The label and the spec. *)
Definition append_CL (l : state) (sg : L.state) : Prop :=
        _pc_addr l = 0x11400
        /\ E_precond e_static l
        /\ L.st_arg sg = arg_of Oappend (zt l)
        /\ sbnd sg.

(* The state: the conf, the code, the kept regs, the memory outside
        tl_log. *)
Definition append_CS (l s : state) : Prop :=
        conf_default s
        /\ code_ok s
        /\ abi_stepcond l s
        /\ append_mrel l s.

Lemma append_CL_rng l sg :
        append_CL l sg ->
                0 <= abi_ra l < 2 ^ 64
                /\ 0 <= abi_arg0 l < 2 ^ 64
                /\ 0 <= abi_arg1 l < 2 ^ 64
                /\ 0 <= L.st_dur_lo sg <= L.log_nxt sg
                /\ L.log_nxt sg - L.st_dur_lo sg <= RING
                /\ L.log_nxt sg < 2 ^ 30.
Proof.
        intros (_ & _ & _ & (S0 & S1 & S2 & S3 & S4 & S5)).
        split; [exact (abi_range T.x1 l) |]. split; [exact (abi_range T.x10 l) |].
        split; [exact (abi_range T.x11 l) |]. lia.
Qed.

Lemma append_CL_buf l sg :
        append_CL l sg ->
                abi_arg0 l + abi_arg1 l <= 2 ^ 64
                /\ addr_not_in_tl_log e_static (abi_arg0 l) (abi_arg1 l).
Proof.
        intros (Hpc & HE & _ & _).
        assert (Ha : append_at_label e_static l) by (unfold append_at_label; rewrite Hpc; reflexivity).
        destruct HE as (_ & _ & _ & _ & H1 & _ & _ & H2 & _).
        exact (conj (H2 Ha) (H1 Ha)).
Qed.

Lemma append_not_tl l j :
        addr_not_in_tl_log e_static (abi_arg0 l) (abi_arg1 l) ->
        0 <= j < abi_arg1 l ->
                in_tl (abi_arg0 l + j) = false.
Proof.
        intros Hna Hj. destruct (in_tl (abi_arg0 l + j)) eqn:Et; [| reflexivity].
        exfalso. apply (Hna (abi_arg0 l + j)); [lia |]. apply data_sec_in_tl. exact Et.
Qed.

Lemma append_CS_only L0 l s s' :
        forallb (fun r => negb (reg_in L0 r)) (abi_keep_regs ++ preserve_conf_regs) = true ->
        only L0 s s' ->
        append_CS l s ->
                append_CS l s'.
Proof.
        intros HL Ho (Hc & Hk & Ha & Hm).
        assert (HL' : forallb (fun r => negb (reg_in L0 r)) preserve_conf_regs = true).
        { rewrite forallb_app in HL. apply andb_prop in HL. exact (proj2 HL). }
        split; [exact (conf_default_only L0 s s' HL' Ho Hc) |].
        split; [exact (append_code_mem s s' (proj1 Ho) Hk) |].
        split; [exact (abi_stepcond_trans l s s' Ha (abi_stepcond_only L0 s s' HL Ho)) |].
        intros a Ha'. rewrite (proj1 Ho). exact (Hm a Ha').
Qed.

Lemma append_CS_store l s a off v :
        a = TL + off ->
        0 <= off <= 44 ->
        append_CS l s ->
                append_CS l (Build_state (st_regs s)
                        (_mem_write (st_mem s) (definitions.Z_to_bv 64 a) 4 (definitions.Z_to_bv 32 v))).
Proof.
        intros Ha Ho (Hc & Hk & Hs & Hm).
        pose proof (append_store (st_mem s) a off v Ha Ho) as (_ & _ & _ & H4).
        split; [exact Hc |]. split; [| split; [exact Hs |]].
        - apply (append_code_kept s); [exact Hk |]. intros b Hb. exact (H4 b Hb).
        - intros b Hb. cbn [st_mem]. rewrite H4 by exact Hb. exact (Hm b Hb).
Qed.

(* A jump: the landing pad written, to none expected. *)
Lemma append_CS_elp X l s s' :
        X = T.R_bitvector_64 T.x1 \/ X = T.R_bitvector_64 T.PC ->
        only (step_regs_elp X) s s' ->
        T.register_lookup (T.R_bitvector_1 T.elp) (st_regs s') = Values.mword_of_int 0 ->
        append_CS l s ->
                append_CS l s'.
Proof.
        intros HX Ho He (Hc & Hk & Ha & Hm).
        assert (Hc' : conf_default s').
        { destruct HX as [-> | ->]; refine (append_conf_elp _ s s' _ Ho He Hc); reflexivity. }
        assert (Hs : abi_stepcond s s').
        { split; [| exact (conf_same s s' Hc Hc')].
          pose proof Ho as (_ & Hr).
          unfold abi_stepcond_preserve_regs, _state_regs_to_bv, st_regs_read, _regs_read.
          destruct HX as [-> | ->]; repeat split; symmetry;
                  match goal with |- T.register_lookup ?r _ = _ => exact (Hr r eq_refl) end. }
        split; [exact Hc' |]. split; [exact (append_code_mem s s' (proj1 Ho) Hk) |].
        split; [exact (abi_stepcond_trans l s s' Ha Hs) |].
        intros a Ha'. rewrite (proj1 Ho). exact (Hm a Ha').
Qed.

(* ========================================================================== *)
(* The points of a call                                                       *)
(* ========================================================================== *)

Fixpoint append_regs (rl : list (T.register_bitvector_64 * Z)) (s : state) : Prop :=
        match rl with
                | nil => True
                | (x, v) :: t => reg x v s /\ append_regs t s
                end.

Definition append_pre (l : state) (sg : L.state) : Prop :=
        L.st_setup sg = Some true
        /\ L.log_nxt sg + abi_arg1 l - L.st_dur_lo sg <= RING
        /\ L.log_nxt sg + abi_arg1 l < 2 ^ 30.

(* The return address, saved. *)
Definition append_sv (l : state) (m : memory) : Prop :=
        append_wm m 24 = abi_ra l mod 2 ^ 32
        /\ append_wm m 28 = abi_ra l / 2 ^ 32.

(* The bytes `0` to `e` of the buffer, in the file, not undef. *)
Definition append_bok (l : state) (sg : L.state) (fl : FT.log) (e : Z) : Prop :=
        forall j, 0 <= j < e ->
                fbyte fl (ring (L.log_nxt sg + j)) = mb (st_mem l) (abi_arg0 l + j)
                /\ FT.le_status (FT.log_find fl (ring (L.log_nxt sg + j))) <> FT.les_undef.

(* The loop: `d` bytes done in memory, `e` in the file. *)
Definition append_lf (l : state) (sg : L.state) (d e : Z) (m : memory) (fs : option bool) (fl : FT.log) : Prop :=
        append_pre l sg
        /\ 0 <= d <= e
        /\ e <= abi_arg1 l
        /\ append_sv l m
        /\ append_wm m 32 = abi_arg0 l mod 2 ^ 32
        /\ append_wm m 36 = abi_arg0 l / 2 ^ 32
        /\ append_wm m 40 = abi_arg1 l
        /\ append_wm m 44 = d
        /\ append_bok l sg fl e
        /\ append_GM l m fs fl sg.

(* The result `r`. *)
Definition append_ex (l : state) (sg : L.state) (r : Z) (m : memory) (fs : option bool) (fl : FT.log) : Prop :=
        append_sv l m
        /\ append_GM l m fs fl (ret_abs Oappend sg r)
        /\ (r = -1 \/ (append_pre l sg /\ r = L.log_nxt sg + abi_arg1 l)).

(* The regs at the point `k` (65: the file). *)
Definition append_rl (l : state) (sg : L.state) (k : nat) (d e r : Z) : list (T.register_bitvector_64 * Z) :=
        let ra := abi_ra l in
        let buf := abi_arg0 l in
        let cnt := abi_arg1 l in
        let nxt := L.log_nxt sg in
        let dlo := L.st_dur_lo sg in
        let of := (nxt + d) mod RING in
        let ch := Z.min (cnt - d) (RING - of) in
        match k with
                | 0%nat => (T.x1, ra) :: (T.x10, buf) :: (T.x11, cnt) :: (T.x12, abi_arg2 l) :: nil
                | 1%nat | 2%nat | 3%nat => (T.x5, 0x100000) :: (T.x1, ra) :: (T.x10, buf) :: (T.x11, cnt) :: nil
                | 4%nat => (T.x5, 0x100000) :: (T.x6, ra / 2 ^ 32) :: (T.x10, buf) :: (T.x11, cnt) :: nil
                | 5%nat | 8%nat | 17%nat | 18%nat => (T.x5, 0x100000) :: (T.x10, buf) :: (T.x11, cnt) :: nil
                | 6%nat => (T.x5, 0x100000) :: (T.x10, buf) :: (T.x11, cnt) :: (T.x6, append_stv sg) :: nil
                | 7%nat => (T.x5, 0x100000) :: (T.x10, buf) :: (T.x11, cnt) :: (T.x6, append_stv sg)
                        :: (T.x7, 1) :: nil
                | 9%nat | 14%nat => (T.x5, 0x100000) :: (T.x10, buf) :: (T.x11, cnt) :: (T.x6, nxt) :: nil
                | 10%nat => (T.x5, 0x100000) :: (T.x10, buf) :: (T.x11, cnt) :: (T.x6, nxt) :: (T.x7, dlo) :: nil
                | 11%nat => (T.x5, 0x100000) :: (T.x10, buf) :: (T.x11, cnt) :: (T.x6, nxt)
                        :: (T.x7, nxt - dlo) :: nil
                | 12%nat => (T.x5, 0x100000) :: (T.x10, buf) :: (T.x11, cnt) :: (T.x6, nxt)
                        :: (T.x7, nxt - dlo) :: (T.x28, RING) :: nil
                | 13%nat => (T.x5, 0x100000) :: (T.x10, buf) :: (T.x11, cnt) :: (T.x6, nxt)
                        :: (T.x28, RING) :: (T.x7, RING - (nxt - dlo)) :: nil
                | 15%nat => (T.x5, 0x100000) :: (T.x10, buf) :: (T.x11, cnt) :: (T.x7, nxt + cnt) :: nil
                | 16%nat => (T.x5, 0x100000) :: (T.x10, buf) :: (T.x11, cnt) :: (T.x7, nxt + cnt)
                        :: (T.x28, 2 ^ 30) :: nil
                | 19%nat => (T.x5, 0x100000) :: (T.x11, cnt) :: (T.x7, buf / 2 ^ 32) :: nil
                | 20%nat => (T.x5, 0x100000) :: (T.x11, cnt) :: nil
                | 21%nat | 22%nat | 50%nat => (T.x5, 0x100000) :: nil
                | 23%nat | 51%nat => (T.x5, 0x100000) :: (T.x29, d) :: nil
                | 24%nat => (T.x5, 0x100000) :: (T.x29, d) :: (T.x11, cnt) :: nil
                | 25%nat | 26%nat => (T.x5, 0x100000) :: (T.x29, d) :: (T.x11, cnt - d) :: nil
                | 27%nat => (T.x5, 0x100000) :: (T.x29, d) :: (T.x11, cnt - d) :: (T.x6, nxt) :: nil
                | 28%nat => (T.x5, 0x100000) :: (T.x29, d) :: (T.x11, cnt - d) :: (T.x6, nxt + d) :: nil
                | 29%nat => (T.x5, 0x100000) :: (T.x29, d) :: (T.x11, cnt - d) :: (T.x6, nxt + d)
                        :: (T.x28, RING) :: nil
                | 30%nat => (T.x5, 0x100000) :: (T.x29, d) :: (T.x11, cnt - d) :: (T.x6, nxt + d)
                        :: (T.x28, RING) :: (T.x7, RING - 1) :: nil
                | 31%nat => (T.x5, 0x100000) :: (T.x29, d) :: (T.x11, cnt - d) :: (T.x28, RING) :: (T.x6, of) :: nil
                | 32%nat | 33%nat => (T.x5, 0x100000) :: (T.x29, d) :: (T.x11, cnt - d) :: (T.x28, RING) :: (T.x6, of)
                        :: (T.x7, RING - of) :: nil
                | 34%nat => (T.x5, 0x100000) :: (T.x29, d) :: (T.x28, RING) :: (T.x6, of) :: (T.x11, ch) :: nil
                | 35%nat => (T.x5, 0x100000) :: (T.x29, d) :: (T.x11, ch) :: (T.x12, RING + of) :: nil
                | 36%nat => (T.x5, 0x100000) :: (T.x29, d) :: (T.x11, ch) :: (T.x12, RING + of)
                        :: (T.x10, append_sx (buf mod 2 ^ 32)) :: nil
                | 37%nat => (T.x5, 0x100000) :: (T.x29, d) :: (T.x11, ch) :: (T.x12, RING + of)
                        :: (T.x10, buf mod 2 ^ 32 * 2 ^ 32) :: nil
                | 38%nat => (T.x5, 0x100000) :: (T.x29, d) :: (T.x11, ch) :: (T.x12, RING + of)
                        :: (T.x10, buf mod 2 ^ 32) :: nil
                | 39%nat => (T.x5, 0x100000) :: (T.x29, d) :: (T.x11, ch) :: (T.x12, RING + of)
                        :: (T.x10, buf mod 2 ^ 32) :: (T.x7, append_sx (buf / 2 ^ 32)) :: nil
                | 40%nat => (T.x5, 0x100000) :: (T.x29, d) :: (T.x11, ch) :: (T.x12, RING + of)
                        :: (T.x10, buf mod 2 ^ 32) :: (T.x7, buf / 2 ^ 32 * 2 ^ 32) :: nil
                | 41%nat => (T.x5, 0x100000) :: (T.x29, d) :: (T.x11, ch) :: (T.x12, RING + of)
                        :: (T.x10, buf) :: nil
                | 42%nat => (T.x11, ch) :: (T.x12, RING + of) :: (T.x10, buf + d) :: nil
                | 43%nat => (T.x11, ch) :: (T.x12, RING + of) :: (T.x10, buf + d) :: (T.x1, 0x14000) :: nil
                | 65%nat => (T.x10, buf + d) :: (T.x11, ch) :: (T.x12, RING + of) :: (T.x1, 0x114b0) :: nil
                | 44%nat | 45%nat | 54%nat | 56%nat => (T.x10, r) :: nil
                | 46%nat | 47%nat | 57%nat | 58%nat => (T.x5, 0x100000) :: (T.x10, r) :: nil
                | 48%nat => (T.x5, 0x100000) :: (T.x10, r) :: (T.x29, d) :: nil
                | 49%nat => (T.x5, 0x100000) :: (T.x29, e) :: nil
                | 52%nat => (T.x5, 0x100000) :: (T.x29, d) :: (T.x10, nxt) :: nil
                | 53%nat => (T.x5, 0x100000) :: (T.x10, nxt + d) :: nil
                | 59%nat => (T.x5, 0x100000) :: (T.x10, r) :: (T.x6, append_sx (ra / 2 ^ 32)) :: nil
                | 60%nat => (T.x5, 0x100000) :: (T.x10, r) :: (T.x6, ra / 2 ^ 32 * 2 ^ 32) :: nil
                | 61%nat => (T.x10, r) :: (T.x6, ra / 2 ^ 32 * 2 ^ 32) :: (T.x1, append_sx (ra mod 2 ^ 32)) :: nil
                | 62%nat => (T.x10, r) :: (T.x6, ra / 2 ^ 32 * 2 ^ 32) :: (T.x1, ra mod 2 ^ 32 * 2 ^ 32) :: nil
                | 63%nat => (T.x10, r) :: (T.x6, ra / 2 ^ 32 * 2 ^ 32) :: (T.x1, ra mod 2 ^ 32) :: nil
                | 64%nat => (T.x10, r) :: (T.x1, ra) :: nil
                | _ => nil
                end.

(* The memory and the file at the point `k`. *)
Definition append_m (l : state) (sg : L.state) (k : nat) (d e r : Z) (m : memory) (fs : option bool) (fl : FT.log) : Prop :=
        let buf := abi_arg0 l in
        let cnt := abi_arg1 l in
        let nxt := L.log_nxt sg in
        match k with
                | 0%nat => m = st_mem l /\ append_GM l m fs fl sg
                | 1%nat | 2%nat => append_GM l m fs fl sg
                | 3%nat | 4%nat => append_wm m 24 = abi_ra l mod 2 ^ 32 /\ append_GM l m fs fl sg
                | 5%nat | 6%nat | 7%nat | 55%nat => append_sv l m /\ append_GM l m fs fl sg
                | 8%nat | 9%nat | 10%nat | 11%nat | 12%nat | 13%nat =>
                        append_sv l m /\ append_GM l m fs fl sg /\ L.st_setup sg = Some true
                | 14%nat | 15%nat | 16%nat =>
                        append_sv l m /\ append_GM l m fs fl sg /\ L.st_setup sg = Some true
                        /\ nxt + cnt - L.st_dur_lo sg <= RING
                | 17%nat => append_sv l m /\ append_GM l m fs fl sg /\ append_pre l sg
                | 18%nat | 19%nat =>
                        append_sv l m /\ append_GM l m fs fl sg /\ append_pre l sg
                        /\ append_wm m 32 = buf mod 2 ^ 32
                | 20%nat =>
                        append_sv l m /\ append_GM l m fs fl sg /\ append_pre l sg
                        /\ append_wm m 32 = buf mod 2 ^ 32 /\ append_wm m 36 = buf / 2 ^ 32
                | 21%nat =>
                        append_sv l m /\ append_GM l m fs fl sg /\ append_pre l sg
                        /\ append_wm m 32 = buf mod 2 ^ 32 /\ append_wm m 36 = buf / 2 ^ 32
                        /\ append_wm m 40 = cnt
                | 22%nat | 23%nat | 24%nat | 25%nat | 50%nat => append_lf l sg d d m fs fl
                | 33%nat => append_lf l sg d d m fs fl /\ d < cnt /\ RING - (nxt + d) mod RING < cnt - d
                | 26%nat | 27%nat | 28%nat | 29%nat | 30%nat | 31%nat | 32%nat | 34%nat | 35%nat | 36%nat | 37%nat | 38%nat | 39%nat | 40%nat | 41%nat | 42%nat | 43%nat | 65%nat =>
                        append_lf l sg d d m fs fl /\ d < cnt
                | 44%nat =>
                        append_lf l sg d e m fs fl /\ - 2 ^ 63 <= r < 2 ^ 63
                        /\ (r <= 0 -> e = d) /\ (0 < r -> e = d + r)
                | 45%nat | 46%nat | 47%nat | 48%nat => append_lf l sg d e m fs fl /\ 0 < r /\ e = d + r
                | 49%nat => append_lf l sg d e m fs fl /\ d < e
                | 51%nat | 52%nat | 53%nat => append_lf l sg d d m fs fl /\ d = cnt
                | 54%nat | 56%nat | 57%nat | 58%nat | 59%nat | 60%nat | 61%nat | 62%nat | 63%nat | 64%nat => append_ex l sg r m fs fl
                | _ => False
                end.

Definition append_pt (l : state) (sg : L.state) (k : nat) (d e r : Z) (s : state) (fs : option bool) (fl : FT.log) : Prop :=
        reg T.PC (append_pc k) s
        /\ append_regs (append_rl l sg k d e r) s
        /\ append_m l sg k d e r (st_mem s) fs fl.

Lemma append_pt_k l sg k d e r s fs fl :
        append_pt l sg k d e r s fs fl ->
                (k <= 65)%nat.
Proof.
        intros (_ & _ & Hm). destruct (Nat.le_gt_cases k 65) as [H | H]; [exact H |].
        exfalso. do 66 (destruct k as [| k]; [lia |]). exact Hm.
Qed.

Lemma append_pt_pc l sg k d e r s fs fl :
        append_pt l sg k d e r s fs fl ->
                _pc_addr s = append_pc k.
Proof.
        intros Hp. pose proof (append_pt_k _ _ _ _ _ _ _ _ _ Hp) as Hk.
        destruct Hp as (Hpc & _). exact (reg_pc _ _ Hpc (append_pc_range k Hk)).
Qed.

(* ========================================================================== *)
(* The measure: instructions left, and 256 for each byte to write             *)
(* ========================================================================== *)

Definition append_mk (k : nat) (N d : Z) : Z :=
        if Nat.eqb k 65 then 256 * (N - d) + 117
        else if Nat.ltb k 22 then 256 * N + 400 - Z.of_nat k
        else if Nat.ltb k 50 then 256 * (N - d) + 160 - 2 * (Z.of_nat k - 22)
        else if Nat.eqb k 50 then 256 * (N - d) + 161
        else 70 - Z.of_nat k.

Definition append_mz (p N d : Z) : Z :=
        if p =? 0x14200 then append_mk 65 N d
        else append_mk (Z.to_nat ((p - 0x11400) / 4)) N d.

Definition append_Mz (l s : state) : Z :=
        append_mz (_pc_addr s) (abi_arg1 l) (append_wm (st_mem s) 44).

Lemma append_Mz_pt l k s :
        reg T.PC (append_pc k) s ->
        (k <= 65)%nat ->
                append_Mz l s = append_mk k (abi_arg1 l) (append_wm (st_mem s) 44).
Proof.
        intros Hpc Hk. unfold append_Mz. rewrite (reg_pc _ _ Hpc (append_pc_range k Hk)).
        unfold append_mz, append_pc. destruct (Nat.eqb_spec k 65) as [-> | Hn]; [reflexivity |].
        destruct (Z.eqb_spec (0x11400 + 4 * Z.of_nat k) 0x14200); [lia |].
        replace ((0x11400 + 4 * Z.of_nat k - 0x11400) / 4) with (Z.of_nat k)
                by (replace (0x11400 + 4 * Z.of_nat k - 0x11400) with (Z.of_nat k * 4) by lia;
                    rewrite Z.div_mul by lia; reflexivity).
        rewrite Nat2Z.id. reflexivity.
Qed.

Ltac append_mk_tac :=
        cbv [append_mk Nat.eqb Nat.ltb Nat.leb Z.of_nat Pos.of_succ_nat Pos.succ].

(* ========================================================================== *)
(* A tick                                                                     *)
(* ========================================================================== *)

Lemma append_regs_only L0 rl s s' :
        forallb (fun p => negb (reg_in L0 (T.R_bitvector_64 (fst p)))) rl = true ->
        only L0 s s' ->
        append_regs rl s ->
                append_regs rl s'.
Proof.
        intros Hf Ho. induction rl as [| [x v] t IH]; [intros _; exact I |].
        cbn [forallb fst] in Hf. apply andb_prop in Hf. destruct Hf as (Hx & Ht).
        intros (Hv & Hr). split; [| exact (IH Ht Hr)].
        apply (reg_only _ _ _ _ _ Ho Hv). destruct (reg_in L0 (T.R_bitvector_64 x)); [discriminate Hx | reflexivity].
Qed.

Lemma append_rl_tick l sg k d e r :
        forallb (fun p => negb (reg_in (T.R_bitvector_64 T.mcycle :: T.R_bitvector_64 T.mtime :: nil)
                (T.R_bitvector_64 (fst p)))) (append_rl l sg k d e r) = true.
Proof.
        do 66 (destruct k as [| k]; [reflexivity |]). reflexivity.
Qed.

Lemma append_pt_tick l sg k d e r s s' fs fl :
        only (T.R_bitvector_64 T.mcycle :: T.R_bitvector_64 T.mtime :: nil) s s' ->
        append_pt l sg k d e r s fs fl ->
                append_pt l sg k d e r s' fs fl.
Proof.
        intros Ho (Hpc & Hr & Hm). split; [exact (reg_only _ _ _ _ _ Ho Hpc eq_refl) |].
        split; [exact (append_regs_only _ _ _ _ (append_rl_tick l sg k d e r) Ho Hr) |].
        rewrite (proj1 Ho). exact Hm.
Qed.

Lemma append_Mz_tick l s s' :
        only (T.R_bitvector_64 T.mcycle :: T.R_bitvector_64 T.mtime :: nil) s s' ->
                append_Mz l s' = append_Mz l s.
Proof.
        intros Ho. unfold append_Mz, _pc_addr, st_regs_read, _regs_read.
        rewrite (proj2 Ho (T.R_bitvector_64 T.PC) eq_refl), (proj1 Ho). reflexivity.
Qed.

(* ========================================================================== *)
(* Values                                                                     *)
(* ========================================================================== *)

Lemma append_reg_sx rr v s :
        reg rr (if v <? 2 ^ 31 then v else v - 2 ^ 32) s ->
        0 <= v < 2 ^ 31 ->
                reg rr v s.
Proof.
        intros H Hv. destruct (Z.ltb_spec v (2 ^ 31)); [exact H | lia].
Qed.

Lemma append_shl rr v s :
        0 <= v < 2 ^ 32 ->
        reg rr (append_sx v mod 2 ^ 64 * 2 ^ 32) s ->
                reg rr (v * 2 ^ 32) s.
Proof.
        intros Hv H. apply (append_reg_mod _ _ _ _ H). apply append_sx_shl. exact Hv.
Qed.

Lemma append_split a :
        0 <= a < 2 ^ 64 ->
                0 <= a mod 2 ^ 32 < 2 ^ 32
                /\ 0 <= a / 2 ^ 32 < 2 ^ 32
                /\ 0 <= a mod 2 ^ 32 * 2 ^ 32 < 2 ^ 64
                /\ 0 <= a / 2 ^ 32 * 2 ^ 32 < 2 ^ 64.
Proof.
        intros H. pose proof (Z.mod_pos_bound a (2 ^ 32) ltac:(lia)) as H1.
        pose proof (append_hi a H) as H2. lia.
Qed.

Lemma append_stv_range sg :
        0 <= append_stv sg <= 2.
Proof.
        unfold append_stv. destruct (L.st_setup sg) as [[|] |]; lia.
Qed.

Lemma append_stv_1 sg :
        append_stv sg = 1 ->
                L.st_setup sg = Some true.
Proof.
        unfold append_stv. destruct (L.st_setup sg) as [[|] |]; intros H; [reflexivity | discriminate H ..].
Qed.

Lemma append_lf_cnt l sg d e m fs fl :
        sbnd sg ->
        append_lf l sg d e m fs fl ->
                abi_arg1 l <= RING.
Proof.
        intros (S0 & S1 & S2 & S3 & S4 & S5) ((_ & H & _) & _). lia.
Qed.

(* ========================================================================== *)
(* The return                                                                 *)
(* ========================================================================== *)

Lemma append_ret_log sg bytes r :
        L.st_arg sg = L.arg_append bytes ->
                L.st_log (ret_abs Oappend sg r)
                        = (if Z.eqb r (-1) then L.st_log sg else (rev bytes ++ L.st_log sg)%list)
                /\ L.st_setup (ret_abs Oappend sg r) = L.st_setup sg
                /\ L.st_truncate_offset (ret_abs Oappend sg r) = L.st_truncate_offset sg
                /\ L.st_dur_lo (ret_abs Oappend sg r) = L.st_dur_lo sg
                /\ L.st_dur_hi (ret_abs Oappend sg r) = L.st_dur_hi sg.
Proof.
        intros H. unfold ret_abs. rewrite H. repeat split.
Qed.

Lemma append_ret_fail l m fs fl sg :
        append_GM l m fs fl sg ->
                append_GM l m fs fl (ret_abs Oappend sg (-1)).
Proof.
        unfold append_GM. intros HG. apply (append_G_fields _ _ _ sg); [exact HG | ..];
                unfold ret_abs; destruct (L.st_arg sg); reflexivity.
Qed.

(* The success: the new bytes in the file, `nxt` stored. *)
Lemma append_G_ok l sg m fs fl :
        L.st_arg sg = arg_of Oappend (zt l) ->
        sbnd sg ->
        0 <= abi_arg0 l ->
        0 <= abi_arg1 l ->
        abi_arg0 l + abi_arg1 l <= 2 ^ 64 ->
        addr_not_in_tl_log e_static (abi_arg0 l) (abi_arg1 l) ->
        append_lf l sg (abi_arg1 l) (abi_arg1 l) m fs fl ->
                append_GM l (_mem_write m (definitions.Z_to_bv 64 0x10000c) 4
                        (definitions.Z_to_bv 32 (L.log_nxt sg + abi_arg1 l))) fs fl
                        (ret_abs Oappend sg (L.log_nxt sg + abi_arg1 l)).
Proof.
        intros Harg Hsb Hb0 Hc0 Hbn Hna Hlf.
        destruct Hlf as (Hpre & _ & _ & _ & _ & _ & _ & _ & Hbok & HG).
        destruct Hpre as (ES & Hcap & Hlt).
        pose proof Hsb as (S0 & S1 & S2 & S3 & S4 & S5).
        set (bytes := _mem_bytes (zt l) (abi_arg0 l) (abi_arg1 l)).
        assert (Harg' : L.st_arg sg = L.arg_append bytes) by exact Harg.
        assert (Hby : bytes = _mem_bytes l (abi_arg0 l) (abi_arg1 l)) by (apply mem_bytes_zt; assumption).
        assert (Hlen : Z.of_nat (List.length bytes) = abi_arg1 l) by (rewrite Hby, append_bytes_len; lia).
        pose proof (append_ret_log sg bytes (L.log_nxt sg + abi_arg1 l) Harg') as (El & Es & Et & Elo & Ehi).
        assert (Ef : (L.log_nxt sg + abi_arg1 l =? -1) = false) by (apply Z.eqb_neq; lia).
        rewrite Ef in El.
        set (sg' := ret_abs Oappend sg (L.log_nxt sg + abi_arg1 l)) in *.
        assert (En : L.log_nxt sg' = L.log_nxt sg + abi_arg1 l) by (rewrite (nxt_append sg sg' bytes El); lia).
        assert (Eb : forall o, 0 <= o -> o < L.log_nxt sg + abi_arg1 l -> lbyte sg' o
                        = if o <? L.log_nxt sg then lbyte sg o else nth (Z.to_nat (o - L.log_nxt sg)) bytes 0)
                by (intros o Ho Hn; apply (lbyte_append_lt sg sg' bytes o El Ho); lia).
        pose proof (append_GT _ _ _ _ _ HG ES) as (H0 & H4 & H8 & H12 & H16 & H20 & Hfs & Hm & Hf & Hx).
        pose proof (append_store m 0x10000c 12 (L.log_nxt sg + abi_arg1 l) eq_refl ltac:(lia)) as (W1 & W2 & _ & _).
        apply append_GT_intro.
        - unfold sbnd. rewrite En, Et, Elo, Ehi. lia.
        - rewrite Es. exact ES.
        - rewrite W2 by lia. exact H0.
        - rewrite W2 by lia. exact H4.
        - rewrite W2 by lia. rewrite Et. exact H8.
        - rewrite W1, En. apply Z.mod_small. lia.
        - rewrite W2 by lia. rewrite Elo. exact H16.
        - rewrite W2 by lia. rewrite Ehi. exact H20.
        - exact Hfs.
        - rewrite Elo, Ehi. exact Hm.
        - rewrite Elo, Ehi. intros o Ho. rewrite Eb by lia.
          destruct (Z.ltb_spec o (L.log_nxt sg)); [exact (Hf o Ho) | lia].
        - rewrite Ehi, En. intros o Ho. rewrite Eb by lia.
          destruct (Z.ltb_spec o (L.log_nxt sg)) as [Ho' | Ho'].
          + exact (Hx o ltac:(lia)).
          + rewrite Hby, append_bytes_nth by lia.
            pose proof (Hbok (o - L.log_nxt sg) ltac:(lia)) as Hj.
            replace (L.log_nxt sg + (o - L.log_nxt sg)) with o in Hj by lia. exact Hj.
Qed.

(* ========================================================================== *)
(* The file                                                                   *)
(* ========================================================================== *)

Lemma append_file_bok l sg fl fl' d s rr of ch :
        of = (L.log_nxt sg + d) mod RING ->
        ch = Z.min (abi_arg1 l - d) (RING - of) ->
        sbnd sg ->
        append_pre l sg ->
        0 <= d < abi_arg1 l ->
        0 <= abi_arg0 l ->
        abi_arg0 l + abi_arg1 l <= 2 ^ 64 ->
        addr_not_in_tl_log e_static (abi_arg0 l) (abi_arg1 l) ->
        append_mrel l s ->
        append_bok l sg fl d ->
        FT.fs_op_pwrite fl (FG._mem_bytes s (abi_arg0 l + d) ch) (RING + of) rr fl' ->
                append_bok l sg fl' (if 0 <? rr then d + rr else d)
                /\ (forall p, 0 <= p < 24 -> FT.log_find fl' p = FT.log_find fl p)
                /\ (forall o, L.st_dur_lo sg <= o < L.log_nxt sg ->
                        FT.log_find fl' (ring o) = FT.log_find fl (ring o))
                /\ (0 < rr -> rr <= ch).
Proof.
        intros Hof Hch Hsb Hpre Hd Hb0 Hbn Hna Hmr Hbok Hpw.
        destruct Hsb as (S0 & S1 & S2 & S3 & S4 & S5). destruct Hpre as (P0 & P1 & P2).
        assert (Rof : 0 <= of < RING) by (rewrite Hof; apply Z.mod_pos_bound; unfold RING; lia).
        assert (Rch : 0 < ch <= abi_arg1 l - d /\ ch <= RING - of) by lia.
        assert (Hlen : Z.of_nat (List.length (FG._mem_bytes s (abi_arg0 l + d) ch)) = ch)
                by (rewrite append_fg_len; lia).
        assert (Hout : forall p, (p < RING + of \/ RING + of + ch <= p) -> FT.log_find fl' p = FT.log_find fl p).
        { intros p Hp. apply (append_pw_out _ _ _ _ _ _ Hpw). rewrite Hlen. exact Hp. }
        assert (Hr : rr = -1 \/ 0 < rr <= ch).
        { destruct (append_pw_r _ _ _ _ _ Hpw) as [H | H]; [left; exact H | right; rewrite Hlen in H; exact H]. }
        split; [| split; [| split]].
        - intros j Hj. destruct (Z.lt_ge_cases j d) as [Hjd | Hjd].
          + unfold fbyte. rewrite Hout; [exact (Hbok j ltac:(lia)) |].
            apply (append_noalias (L.log_nxt sg + d) (L.log_nxt sg + j) ch of Hof); unfold RING in *; lia.
          + destruct (Z.ltb_spec 0 rr) as [Hr0 | Hr0]; [| lia].
            assert (Hring : ring (L.log_nxt sg + j) = RING + of + (j - d)).
            { unfold ring. replace (L.log_nxt sg + j) with (L.log_nxt sg + d + (j - d)) by lia.
              rewrite (append_mod_add (L.log_nxt sg + d) (j - d) of Hof) by lia. lia. }
            rewrite Hring. split.
            * rewrite (append_pw_in _ _ _ _ _ _ Hpw) by lia.
              replace (RING + of + (j - d) - (RING + of)) with (j - d) by lia.
              rewrite append_fg_nth by lia.
              replace (abi_arg0 l + d + (j - d)) with (abi_arg0 l + j) by lia.
              apply (append_mb_out l s); [exact Hmr | lia |].
              apply append_not_tl; [exact Hna | lia].
            * rewrite (append_pw_in_st _ _ _ _ _ _ Hpw) by lia. discriminate.
        - intros p Hp. apply Hout. unfold RING in *. lia.
        - intros o Ho. apply Hout.
          apply (append_noalias (L.log_nxt sg + d) o ch of Hof); unfold RING in *; lia.
        - intros H0. destruct Hr; lia.
Qed.

(* ========================================================================== *)
(* A step of an instruction                                                   *)
(* ========================================================================== *)

Lemma append_pc_ne k k' s s' :
        reg T.PC (append_pc k) s ->
        reg T.PC (append_pc k') s' ->
        (k <= 65)%nat ->
        (k' <= 65)%nat ->
        k' <> k ->
                _pc_addr s' <> _pc_addr s.
Proof.
        intros H H' Hk Hk' Hn.
        rewrite (reg_pc _ _ H (append_pc_range k Hk)), (reg_pc _ _ H' (append_pc_range k' Hk')).
        unfold append_pc. destruct (Nat.eqb_spec k 65); destruct (Nat.eqb_spec k' 65); lia.
Qed.

(* The PC moves: from the point of `s` to the point `k'`. *)
Ltac append_ne Hpc' k' :=
        match goal with
                | |- _pc_addr _ <> _pc_addr ?s =>
                        match goal with
                                | H : reg T.PC (append_pc _) s |- _ =>
                                        exact (append_pc_ne _ k' _ _ H Hpc' ltac:(lia) ltac:(lia) ltac:(discriminate))
                                end
                end.

(* After a step that wrote regs only: the facts of the state and the
        point `k'`, but its memory and the measure. *)
Ltac append_reg_step Hl Hpc' k' d' e' r' :=
        split; [refine (append_CS_only _ _ _ _ _ Hl _); [reflexivity | eassumption] |];
        split; [exists k', d', e', r'; split; [exact Hpc' |];
                split; [cbn [append_rl append_regs]; regs_after Hl | cbn [append_m]; rewrite (proj1 Hl)]
               | split; [| append_ne Hpc' k']].

(* The same after a store at `off`. *)
Ltac append_st_step Hl Hpc' off k' d' e' r' :=
        split; [refine (append_CS_only _ _ _ _ _ Hl _);
                [reflexivity | apply (append_CS_store _ _ _ off); [reflexivity | lia | eassumption]] |];
        split; [exists k', d', e', r'; split; [exact Hpc' |];
                split; [cbn [append_rl append_regs]; regs_after Hl
                       | cbn [append_m]; rewrite (proj1 Hl); cbn [st_mem]]
               | split; [| append_ne Hpc' k']].

(* The same after a jump that writes the landing pad. *)
Ltac append_elp_step Hl He Hpc' k' d' e' r' :=
        split; [refine (append_CS_elp _ _ _ _ _ Hl He _); [left; reflexivity | eassumption] |];
        split; [exists k', d', e', r'; split; [exact Hpc' |];
                split; [cbn [append_rl append_regs]; regs_after Hl | cbn [append_m]; rewrite (proj1 Hl)]
               | split; [| append_ne Hpc' k']].

(* The measure, from the point `k` to `k'`. *)
Ltac append_dec Hl Hpc Hpc' k k' :=
        rewrite (append_Mz_pt _ k _ Hpc ltac:(lia)), (append_Mz_pt _ k' _ Hpc' ltac:(lia)), (proj1 Hl);
        append_mk_tac; lia.

Ltac append_lf_facts H :=
        let Hpre := fresh "Hpre" in let Hd := fresh "Hd" in let He := fresh "He" in
        let Hsv := fresh "Hsv" in let H32 := fresh "H32" in let H36 := fresh "H36" in
        let H40 := fresh "H40" in let H44 := fresh "H44" in let Hbk := fresh "Hbk" in
        let HG := fresh "HG" in
        pose proof H as (Hpre & Hd & He & Hsv & H32 & H36 & H40 & H44 & Hbk & HG).

Lemma append_go l sg k d e r s fs fl :
        append_CL l sg ->
        append_CS l s ->
        append_pt l sg k d e r s fs fl ->
        (k < 64)%nat ->
                forall n b, exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ append_CS l s'
                /\ (exists k' d' e' r', append_pt l sg k' d' e' r' s' fs fl)
                /\ 0 <= append_Mz l s' < append_Mz l s
                /\ _pc_addr s' <> _pc_addr s.
Proof.
        intros HL HC (Hpc & Hr & Hm) Hk n b.
        pose proof HC as (Hc & Hcode & _ & Hmr).
        pose proof (append_CL_rng l sg HL) as (Rra & Rbuf & Rcnt & Rdn & Rdr & Rn).
        pose proof HL as (_ & _ & Harg & Hsb).
        pose proof (append_CL_buf l sg HL) as (Hbn & Hna).
        pose proof (append_split _ Rra) as (Ra1 & Ra2 & Ra3 & Ra4).
        pose proof (append_split _ Rbuf) as (Rb1 & Rb2 & Rb3 & Rb4).
        destruct k as [| k].
        { (* 0: lui t0, 256 *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X1 & X10 & X11 & X12 & _). destruct Hm as (_ & HG).
          pose proof (append_code_word s 0 Hcode ltac:(lia)) as W.
          destruct (append_0 n b s Hc Hpc W) as (s' & Ho & Hl & Hpc' & Hx').
          exists s'. split; [exact Ho |].
          append_reg_step Hl Hpc' 1%nat d e r.
          - exact HG.
          - append_dec Hl Hpc Hpc' 0%nat 1%nat. }
        destruct k as [| k].
        { (* 1: addi t0, t0, 0 *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & X1 & X10 & X11 & _).
          pose proof (append_code_word s 1 Hcode ltac:(lia)) as W.
          destruct (append_1 n b s _ Hc Hpc X5 W) as (s' & Ho & Hl & Hpc' & Hx').
          exists s'. split; [exact Ho |].
          append_reg_step Hl Hpc' 2%nat d e r.
          - exact Hm.
          - append_dec Hl Hpc Hpc' 1%nat 2%nat. }
        destruct k as [| k].
        { (* 2: sw ra, 24(t0) *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & X1 & X10 & X11 & _).
          pose proof (append_code_word s 2 Hcode ltac:(lia)) as W.
          destruct (append_2 n b s _ Hc Hpc X5 X1 W) as (s' & Ho & Hl & Hpc').
          pose proof (append_store (st_mem s) 0x100018 24 (abi_ra l) eq_refl ltac:(lia)) as (S1 & S2 & S3 & _).
          exists s'. split; [exact Ho |].
          append_st_step Hl Hpc' 24 3%nat d e r.
          - split; [exact S1 | exact (append_G_lo _ _ _ _ _ _ S3 Hm)].
          - append_dec Hl Hpc Hpc' 2%nat 3%nat. }
        destruct k as [| k].
        { (* 3: srli t1, ra, 32 *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & X1 & X10 & X11 & _).
          pose proof (append_code_word s 3 Hcode ltac:(lia)) as W.
          destruct (append_3 n b s _ Hc Hpc X1 Rra W) as (s' & Ho & Hl & Hpc' & Hx').
          exists s'. split; [exact Ho |].
          append_reg_step Hl Hpc' 4%nat d e r.
          - exact Hm.
          - append_dec Hl Hpc Hpc' 3%nat 4%nat. }
        destruct k as [| k].
        { (* 4: sw t1, 28(t0) *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & X6 & X10 & X11 & _). destruct Hm as (H24 & HG).
          pose proof (append_code_word s 4 Hcode ltac:(lia)) as W.
          destruct (append_4 n b s _ Hc Hpc X5 X6 W) as (s' & Ho & Hl & Hpc').
          pose proof (append_store (st_mem s) 0x10001c 28 (abi_ra l / 2 ^ 32) eq_refl ltac:(lia))
                  as (S1 & S2 & S3 & _).
          exists s'. split; [exact Ho |].
          append_st_step Hl Hpc' 28 5%nat d e r.
          - split; [split |].
            + rewrite S2 by lia. exact H24.
            + rewrite S1. apply Z.mod_small. lia.
            + exact (append_G_lo _ _ _ _ _ _ (fun x Hx => S3 x ltac:(lia)) HG).
          - append_dec Hl Hpc Hpc' 4%nat 5%nat. }
        destruct k as [| k].
        { (* 5: lw t1, 0(t0) *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & X10 & X11 & _). pose proof Hm as (Hsv & HG).
          pose proof (append_stv_range sg) as Rs.
          pose proof (append_code_word s 5 Hcode ltac:(lia)) as W.
          destruct (append_5 n b s (append_stv sg) Hc Hpc X5 (append_rd _ _ _ (append_G_w0 _ _ _ _ _ HG))
                  ltac:(lia) W) as (s' & Ho & Hl & Hpc' & Hx').
          apply append_reg_sx in Hx'; [| lia].
          exists s'. split; [exact Ho |].
          append_reg_step Hl Hpc' 6%nat d e r.
          - exact Hm.
          - append_dec Hl Hpc Hpc' 5%nat 6%nat. }
        destruct k as [| k].
        { (* 6: addi t2, zero, 1 *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & X10 & X11 & X6 & _).
          pose proof (append_code_word s 6 Hcode ltac:(lia)) as W.
          destruct (append_6 n b s Hc Hpc W) as (s' & Ho & Hl & Hpc' & Hx').
          exists s'. split; [exact Ho |].
          append_reg_step Hl Hpc' 7%nat d e r.
          - exact Hm.
          - append_dec Hl Hpc Hpc' 6%nat 7%nat. }
        destruct k as [| k].
        { (* 7: bne t1, t2 *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & X10 & X11 & X6 & X7 & _). destruct Hm as (Hsv & HG).
          pose proof (append_stv_range sg) as Rs.
          pose proof (append_code_word s 7 Hcode ltac:(lia)) as W.
          destruct (Z.eq_dec (append_stv sg) 1) as [E | E].
          - destruct (append_7_n n b s (append_stv sg) 1 Hc Hpc X6 X7 ltac:(rewrite E; reflexivity) W)
                    as (s' & Ho & Hl & Hpc').
            exists s'. split; [exact Ho |].
            append_reg_step Hl Hpc' 8%nat d e r.
            + exact (conj Hsv (conj HG (append_stv_1 sg E))).
            + append_dec Hl Hpc Hpc' 7%nat 8%nat.
          - destruct (append_7_t n b s (append_stv sg) 1 Hc Hpc X6 X7
                    ltac:(rewrite !Z.mod_small by lia; exact E) W) as (s' & Ho & Hl & Hpc').
            exists s'. split; [exact Ho |].
            append_reg_step Hl Hpc' 55%nat d e r.
            + exact (conj Hsv HG).
            + append_dec Hl Hpc Hpc' 7%nat 55%nat. }
        destruct k as [| k].
        { (* 8: lw t1, 12(t0) *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & X10 & X11 & _). pose proof Hm as (Hsv & HG & ES).
          pose proof (append_GT _ _ _ _ _ HG ES) as (_ & _ & _ & H12 & _).
          pose proof (append_code_word s 8 Hcode ltac:(lia)) as W.
          destruct (append_8 n b s (L.log_nxt sg) Hc Hpc X5 (append_rd _ _ _ H12) ltac:(lia) W)
                  as (s' & Ho & Hl & Hpc' & Hx').
          apply append_reg_sx in Hx'; [| lia].
          exists s'. split; [exact Ho |].
          append_reg_step Hl Hpc' 9%nat d e r.
          - exact Hm.
          - append_dec Hl Hpc Hpc' 8%nat 9%nat. }
        destruct k as [| k].
        { (* 9: lw t2, 16(t0) *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & X10 & X11 & X6 & _). pose proof Hm as (Hsv & HG & ES).
          pose proof (append_GT _ _ _ _ _ HG ES) as (_ & _ & _ & _ & H16 & _).
          pose proof (append_code_word s 9 Hcode ltac:(lia)) as W.
          destruct (append_9 n b s (L.st_dur_lo sg) Hc Hpc X5 (append_rd _ _ _ H16) ltac:(lia) W)
                  as (s' & Ho & Hl & Hpc' & Hx').
          apply append_reg_sx in Hx'; [| lia].
          exists s'. split; [exact Ho |].
          append_reg_step Hl Hpc' 10%nat d e r.
          - exact Hm.
          - append_dec Hl Hpc Hpc' 9%nat 10%nat. }
        destruct k as [| k].
        { (* 10: sub t2, t1, t2 *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & X10 & X11 & X6 & X7 & _).
          pose proof (append_code_word s 10 Hcode ltac:(lia)) as W.
          destruct (append_10 n b s _ _ Hc Hpc X6 X7 W) as (s' & Ho & Hl & Hpc' & Hx').
          exists s'. split; [exact Ho |].
          append_reg_step Hl Hpc' 11%nat d e r.
          - exact Hm.
          - append_dec Hl Hpc Hpc' 10%nat 11%nat. }
        destruct k as [| k].
        { (* 11: lui t3, 128 *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & X10 & X11 & X6 & X7 & _).
          pose proof (append_code_word s 11 Hcode ltac:(lia)) as W.
          destruct (append_11 n b s Hc Hpc W) as (s' & Ho & Hl & Hpc' & Hx').
          exists s'. split; [exact Ho |].
          append_reg_step Hl Hpc' 12%nat d e r.
          - exact Hm.
          - append_dec Hl Hpc Hpc' 11%nat 12%nat. }
        destruct k as [| k].
        { (* 12: sub t2, t3, t2 *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & X10 & X11 & X6 & X7 & X28 & _).
          pose proof (append_code_word s 12 Hcode ltac:(lia)) as W.
          destruct (append_12 n b s _ _ Hc Hpc X28 X7 W) as (s' & Ho & Hl & Hpc' & Hx').
          exists s'. split; [exact Ho |].
          append_reg_step Hl Hpc' 13%nat d e r.
          - exact Hm.
          - append_dec Hl Hpc Hpc' 12%nat 13%nat. }
        destruct k as [| k].
        { (* 13: bltu t2, a1 *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & X10 & X11 & X6 & X28 & X7 & _). destruct Hm as (Hsv & HG & ES).
          assert (R7 : 0 <= RING - (L.log_nxt sg - L.st_dur_lo sg) < 2 ^ 64) by (unfold RING in *; lia).
          pose proof (append_code_word s 13 Hcode ltac:(lia)) as W.
          destruct (Z_lt_le_dec (RING - (L.log_nxt sg - L.st_dur_lo sg)) (abi_arg1 l)) as [Hlt | Hge].
          - destruct (append_13_t n b s _ _ Hc Hpc X7 R7 X11 Rcnt Hlt W) as (s' & Ho & Hl & Hpc').
            exists s'. split; [exact Ho |].
            append_reg_step Hl Hpc' 55%nat d e r.
            + exact (conj Hsv HG).
            + append_dec Hl Hpc Hpc' 13%nat 55%nat.
          - destruct (append_13_n n b s _ _ Hc Hpc X7 R7 X11 Rcnt Hge W) as (s' & Ho & Hl & Hpc').
            exists s'. split; [exact Ho |].
            append_reg_step Hl Hpc' 14%nat d e r.
            + refine (conj Hsv (conj HG (conj ES _))). unfold RING in *. lia.
            + append_dec Hl Hpc Hpc' 13%nat 14%nat. }
        destruct k as [| k].
        { (* 14: add t2, t1, a1 *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & X10 & X11 & X6 & _).
          pose proof (append_code_word s 14 Hcode ltac:(lia)) as W.
          destruct (append_14 n b s _ _ Hc Hpc X6 X11 W) as (s' & Ho & Hl & Hpc' & Hx').
          exists s'. split; [exact Ho |].
          append_reg_step Hl Hpc' 15%nat d e r.
          - exact Hm.
          - append_dec Hl Hpc Hpc' 14%nat 15%nat. }
        destruct k as [| k].
        { (* 15: lui t3, 262144 *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & X10 & X11 & X7 & _).
          pose proof (append_code_word s 15 Hcode ltac:(lia)) as W.
          destruct (append_15 n b s Hc Hpc W) as (s' & Ho & Hl & Hpc' & Hx').
          exists s'. split; [exact Ho |].
          append_reg_step Hl Hpc' 16%nat d e r.
          - exact Hm.
          - append_dec Hl Hpc Hpc' 15%nat 16%nat. }
        destruct k as [| k].
        { (* 16: bgeu t2, t3 *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & X10 & X11 & X7 & X28 & _). destruct Hm as (Hsv & HG & ES & Hcap).
          assert (R7 : 0 <= L.log_nxt sg + abi_arg1 l < 2 ^ 64) by (unfold RING in *; lia).
          assert (R28 : 0 <= 2 ^ 30 < 2 ^ 64) by lia.
          pose proof (append_code_word s 16 Hcode ltac:(lia)) as W.
          destruct (Z_lt_le_dec (L.log_nxt sg + abi_arg1 l) (2 ^ 30)) as [Hlt | Hge].
          - destruct (append_16_n n b s _ _ Hc Hpc X7 R7 X28 R28 Hlt W) as (s' & Ho & Hl & Hpc').
            exists s'. split; [exact Ho |].
            append_reg_step Hl Hpc' 17%nat d e r.
            + exact (conj Hsv (conj HG (conj ES (conj Hcap Hlt)))).
            + append_dec Hl Hpc Hpc' 16%nat 17%nat.
          - destruct (append_16_t n b s _ _ Hc Hpc X7 R7 X28 R28 Hge W) as (s' & Ho & Hl & Hpc').
            exists s'. split; [exact Ho |].
            append_reg_step Hl Hpc' 55%nat d e r.
            + exact (conj Hsv HG).
            + append_dec Hl Hpc Hpc' 16%nat 55%nat. }
        destruct k as [| k].
        { (* 17: sw a0, 32(t0) *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & X10 & X11 & _). destruct Hm as ((H24 & H28) & HG & Hpre).
          pose proof (append_code_word s 17 Hcode ltac:(lia)) as W.
          destruct (append_17 n b s _ Hc Hpc X5 X10 W) as (s' & Ho & Hl & Hpc').
          pose proof (append_store (st_mem s) 0x100020 32 (abi_arg0 l) eq_refl ltac:(lia)) as (S1 & S2 & S3 & _).
          exists s'. split; [exact Ho |].
          append_st_step Hl Hpc' 32 18%nat d e r.
          - split; [split; rewrite S2 by lia; assumption |].
            split; [exact (append_G_lo _ _ _ _ _ _ (fun x Hx => S3 x ltac:(lia)) HG) |].
            exact (conj Hpre S1).
          - append_dec Hl Hpc Hpc' 17%nat 18%nat. }
        destruct k as [| k].
        { (* 18: srli t2, a0, 32 *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & X10 & X11 & _).
          pose proof (append_code_word s 18 Hcode ltac:(lia)) as W.
          destruct (append_18 n b s _ Hc Hpc X10 Rbuf W) as (s' & Ho & Hl & Hpc' & Hx').
          exists s'. split; [exact Ho |].
          append_reg_step Hl Hpc' 19%nat d e r.
          - exact Hm.
          - append_dec Hl Hpc Hpc' 18%nat 19%nat. }
        destruct k as [| k].
        { (* 19: sw t2, 36(t0) *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & X11 & X7 & _). destruct Hm as ((H24 & H28) & HG & Hpre & H32).
          pose proof (append_code_word s 19 Hcode ltac:(lia)) as W.
          destruct (append_19 n b s _ Hc Hpc X5 X7 W) as (s' & Ho & Hl & Hpc').
          pose proof (append_store (st_mem s) 0x100024 36 (abi_arg0 l / 2 ^ 32) eq_refl ltac:(lia))
                  as (S1 & S2 & S3 & _).
          exists s'. split; [exact Ho |].
          append_st_step Hl Hpc' 36 20%nat d e r.
          - split; [split; rewrite S2 by lia; assumption |].
            split; [exact (append_G_lo _ _ _ _ _ _ (fun x Hx => S3 x ltac:(lia)) HG) |].
            split; [exact Hpre |]. split; [rewrite S2 by lia; exact H32 |].
            rewrite S1. apply Z.mod_small. lia.
          - append_dec Hl Hpc Hpc' 19%nat 20%nat. }
        destruct k as [| k].
        { (* 20: sw a1, 40(t0) *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & X11 & _). destruct Hm as ((H24 & H28) & HG & Hpre & H32 & H36).
          pose proof Hpre as (_ & Hcap & _).
          pose proof (append_code_word s 20 Hcode ltac:(lia)) as W.
          destruct (append_20 n b s _ Hc Hpc X5 X11 W) as (s' & Ho & Hl & Hpc').
          pose proof (append_store (st_mem s) 0x100028 40 (abi_arg1 l) eq_refl ltac:(lia)) as (S1 & S2 & S3 & _).
          exists s'. split; [exact Ho |].
          append_st_step Hl Hpc' 40 21%nat d e r.
          - split; [split; rewrite S2 by lia; assumption |].
            split; [exact (append_G_lo _ _ _ _ _ _ (fun x Hx => S3 x ltac:(lia)) HG) |].
            split; [exact Hpre |]. split; [rewrite S2 by lia; exact H32 |].
            split; [rewrite S2 by lia; exact H36 |].
            rewrite S1. apply Z.mod_small. unfold RING in *. lia.
          - append_dec Hl Hpc Hpc' 20%nat 21%nat. }
        destruct k as [| k].
        { (* 21: sw zero, 44(t0) *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & _). destruct Hm as ((H24 & H28) & HG & Hpre & H32 & H36 & H40).
          pose proof (append_code_word s 21 Hcode ltac:(lia)) as W.
          destruct (append_21 n b s Hc Hpc X5 W) as (s' & Ho & Hl & Hpc').
          pose proof (append_store (st_mem s) 0x10002c 44 0 eq_refl ltac:(lia)) as (S1 & S2 & S3 & _).
          exists s'. split; [exact Ho |].
          append_st_step Hl Hpc' 44 22%nat 0 0 r.
          - split; [exact Hpre |]. split; [lia |]. split; [lia |].
            split; [split; rewrite S2 by lia; assumption |].
            split; [rewrite S2 by lia; exact H32 |].
            split; [rewrite S2 by lia; exact H36 |].
            split; [rewrite S2 by lia; exact H40 |].
            split; [rewrite S1; reflexivity |].
            split; [intros j Hj; lia |].
            exact (append_G_lo _ _ _ _ _ _ (fun x Hx => S3 x ltac:(lia)) HG).
          - rewrite (append_Mz_pt _ 21 _ Hpc ltac:(lia)), (append_Mz_pt _ 22 _ Hpc' ltac:(lia)), (proj1 Hl).
            cbn [st_mem]. rewrite S1. append_mk_tac. lia. }
        destruct k as [| k].
        { (* 22: lw t4, 44(t0) *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & _). append_lf_facts Hm.
          pose proof (append_lf_cnt _ _ _ _ _ _ _ Hsb Hm) as Hcr.
          pose proof (append_code_word s 22 Hcode ltac:(lia)) as W.
          destruct (append_22 n b s d Hc Hpc X5 (append_rd _ _ _ H44) ltac:(unfold RING in *; lia) W)
                  as (s' & Ho & Hl & Hpc' & Hx').
          apply append_reg_sx in Hx'; [| unfold RING in *; lia].
          exists s'. split; [exact Ho |].
          append_reg_step Hl Hpc' 23%nat d e r.
          - exact Hm.
          - append_dec Hl Hpc Hpc' 22%nat 23%nat. }
        destruct k as [| k].
        { (* 23: lw a1, 40(t0) *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & X29 & _). append_lf_facts Hm.
          pose proof (append_lf_cnt _ _ _ _ _ _ _ Hsb Hm) as Hcr.
          pose proof (append_code_word s 23 Hcode ltac:(lia)) as W.
          destruct (append_23 n b s (abi_arg1 l) Hc Hpc X5 (append_rd _ _ _ H40) ltac:(unfold RING in *; lia) W)
                  as (s' & Ho & Hl & Hpc' & Hx').
          apply append_reg_sx in Hx'; [| unfold RING in *; lia].
          exists s'. split; [exact Ho |].
          append_reg_step Hl Hpc' 24%nat d e r.
          - exact Hm.
          - append_dec Hl Hpc Hpc' 23%nat 24%nat. }
        destruct k as [| k].
        { (* 24: sub a1, a1, t4 *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & X29 & X11 & _). append_lf_facts Hm.
          pose proof (append_code_word s 24 Hcode ltac:(lia)) as W.
          destruct (append_24 n b s _ _ Hc Hpc X11 X29 W) as (s' & Ho & Hl & Hpc' & Hx').
          exists s'. split; [exact Ho |].
          append_reg_step Hl Hpc' 25%nat d e r.
          - exact Hm.
          - append_dec Hl Hpc Hpc' 24%nat 25%nat. }
        destruct k as [| k].
        { (* 25: beq a1, zero *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & X29 & X11 & _). append_lf_facts Hm.
          pose proof (append_code_word s 25 Hcode ltac:(lia)) as W.
          destruct (Z.eq_dec (abi_arg1 l - d) 0) as [E | E].
          - destruct (append_25_t n b s _ Hc Hpc X11 ltac:(rewrite E; reflexivity) W) as (s' & Ho & Hl & Hpc').
            exists s'. split; [exact Ho |].
            append_reg_step Hl Hpc' 51%nat d e r.
            + split; [exact Hm | lia].
            + append_dec Hl Hpc Hpc' 25%nat 51%nat.
          - destruct (append_25_n n b s _ Hc Hpc X11
                    ltac:(rewrite Z.mod_small by lia; rewrite Z.mod_0_l by lia; exact E) W)
                    as (s' & Ho & Hl & Hpc').
            exists s'. split; [exact Ho |].
            append_reg_step Hl Hpc' 26%nat d e r.
            + split; [exact Hm | lia].
            + append_dec Hl Hpc Hpc' 25%nat 26%nat. }
        destruct k as [| k].
        { (* 26: lw t1, 12(t0) *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & X29 & X11 & _). append_lf_facts (proj1 Hm).
          pose proof (append_GT _ _ _ _ _ HG (proj1 Hpre)) as (_ & _ & _ & H12 & _).
          pose proof (append_code_word s 26 Hcode ltac:(lia)) as W.
          destruct (append_26 n b s (L.log_nxt sg) Hc Hpc X5 (append_rd _ _ _ H12) ltac:(lia) W)
                  as (s' & Ho & Hl & Hpc' & Hx').
          apply append_reg_sx in Hx'; [| lia].
          exists s'. split; [exact Ho |].
          append_reg_step Hl Hpc' 27%nat d e r.
          - exact Hm.
          - append_dec Hl Hpc Hpc' 26%nat 27%nat. }
        destruct k as [| k].
        { (* 27: add t1, t1, t4 *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & X29 & X11 & X6 & _). append_lf_facts (proj1 Hm).
          pose proof (append_code_word s 27 Hcode ltac:(lia)) as W.
          destruct (append_27 n b s _ _ Hc Hpc X6 X29 W) as (s' & Ho & Hl & Hpc' & Hx').
          exists s'. split; [exact Ho |].
          append_reg_step Hl Hpc' 28%nat d e r.
          - exact Hm.
          - append_dec Hl Hpc Hpc' 27%nat 28%nat. }
        destruct k as [| k].
        { (* 28: lui t3, 128 *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & X29 & X11 & X6 & _). append_lf_facts (proj1 Hm).
          pose proof (append_code_word s 28 Hcode ltac:(lia)) as W.
          destruct (append_28 n b s Hc Hpc W) as (s' & Ho & Hl & Hpc' & Hx').
          exists s'. split; [exact Ho |].
          append_reg_step Hl Hpc' 29%nat d e r.
          - exact Hm.
          - append_dec Hl Hpc Hpc' 28%nat 29%nat. }
        destruct k as [| k].
        { (* 29: addi t2, t3, -1 *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & X29 & X11 & X6 & X28 & _). append_lf_facts (proj1 Hm).
          pose proof (append_code_word s 29 Hcode ltac:(lia)) as W.
          destruct (append_29 n b s _ Hc Hpc X28 W) as (s' & Ho & Hl & Hpc' & Hx').
          exists s'. split; [exact Ho |].
          append_reg_step Hl Hpc' 30%nat d e r.
          - exact Hm.
          - append_dec Hl Hpc Hpc' 29%nat 30%nat. }
        destruct k as [| k].
        { (* 30: and t1, t1, t2 *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & X29 & X11 & X6 & X28 & X7 & _). append_lf_facts (proj1 Hm).
          pose proof (append_lf_cnt _ _ _ _ _ _ _ Hsb (proj1 Hm)) as Hcr.
          pose proof (append_code_word s 30 Hcode ltac:(lia)) as W.
          destruct (append_30 n b s _ _ Hc Hpc X6 ltac:(unfold RING in *; lia) X7 ltac:(unfold RING; lia) W)
                  as (s' & Ho & Hl & Hpc' & Hx').
          rewrite append_land in Hx'.
          exists s'. split; [exact Ho |].
          append_reg_step Hl Hpc' 31%nat d e r.
          - exact Hm.
          - append_dec Hl Hpc Hpc' 30%nat 31%nat. }
        destruct k as [| k].
        { (* 31: sub t2, t3, t1 *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & X29 & X11 & X28 & X6 & _). append_lf_facts (proj1 Hm).
          pose proof (append_code_word s 31 Hcode ltac:(lia)) as W.
          destruct (append_31 n b s _ _ Hc Hpc X28 X6 W) as (s' & Ho & Hl & Hpc' & Hx').
          exists s'. split; [exact Ho |].
          append_reg_step Hl Hpc' 32%nat d e r.
          - exact Hm.
          - append_dec Hl Hpc Hpc' 31%nat 32%nat. }
        destruct k as [| k].
        { (* 32: bgeu t2, a1 *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & X29 & X11 & X28 & X6 & X7 & _). append_lf_facts (proj1 Hm).
          pose proof (Z.mod_pos_bound (L.log_nxt sg + d) RING ltac:(unfold RING; lia)) as Rof.
          assert (R7 : 0 <= RING - (L.log_nxt sg + d) mod RING < 2 ^ 64) by (unfold RING in *; lia).
          assert (R11 : 0 <= abi_arg1 l - d < 2 ^ 64) by lia.
          pose proof (append_code_word s 32 Hcode ltac:(lia)) as W.
          destruct (Z_lt_le_dec (RING - (L.log_nxt sg + d) mod RING) (abi_arg1 l - d)) as [Hlt | Hge].
          - destruct (append_32_n n b s _ _ Hc Hpc X7 R7 X11 R11 Hlt W) as (s' & Ho & Hl & Hpc').
            exists s'. split; [exact Ho |].
            append_reg_step Hl Hpc' 33%nat d e r.
            + exact (conj (proj1 Hm) (conj (proj2 Hm) Hlt)).
            + append_dec Hl Hpc Hpc' 32%nat 33%nat.
          - destruct (append_32_t n b s _ _ Hc Hpc X7 R7 X11 R11 Hge W) as (s' & Ho & Hl & Hpc').
            assert (X11' : reg T.x11 (Z.min (abi_arg1 l - d) (RING - (L.log_nxt sg + d) mod RING)) s)
                    by (rewrite Z.min_l by lia; exact X11).
            exists s'. split; [exact Ho |].
            append_reg_step Hl Hpc' 34%nat d e r.
            + exact Hm.
            + append_dec Hl Hpc Hpc' 32%nat 34%nat. }
        destruct k as [| k].
        { (* 33: addi a1, t2, 0 *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & X29 & X11 & X28 & X6 & X7 & _). destruct Hm as (Hlf & Hdc & Hlt).
          append_lf_facts Hlf.
          pose proof (append_code_word s 33 Hcode ltac:(lia)) as W.
          destruct (append_33 n b s _ Hc Hpc X7 W) as (s' & Ho & Hl & Hpc' & Hx').
          assert (Hx'' : reg T.x11 (Z.min (abi_arg1 l - d) (RING - (L.log_nxt sg + d) mod RING)) s')
                  by (rewrite Z.min_r by lia; exact Hx').
          exists s'. split; [exact Ho |].
          append_reg_step Hl Hpc' 34%nat d e r.
          - exact (conj Hlf Hdc).
          - append_dec Hl Hpc Hpc' 33%nat 34%nat. }
        destruct k as [| k].
        { (* 34: add a2, t3, t1 *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & X29 & X28 & X6 & X11 & _). append_lf_facts (proj1 Hm).
          pose proof (append_code_word s 34 Hcode ltac:(lia)) as W.
          destruct (append_34 n b s _ _ Hc Hpc X28 X6 W) as (s' & Ho & Hl & Hpc' & Hx').
          exists s'. split; [exact Ho |].
          append_reg_step Hl Hpc' 35%nat d e r.
          - exact Hm.
          - append_dec Hl Hpc Hpc' 34%nat 35%nat. }
        destruct k as [| k].
        { (* 35: lw a0, 32(t0) *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & X29 & X11 & X12 & _). append_lf_facts (proj1 Hm).
          pose proof (append_code_word s 35 Hcode ltac:(lia)) as W.
          destruct (append_35 n b s (abi_arg0 l mod 2 ^ 32) Hc Hpc X5 (append_rd _ _ _ H32) Rb1 W)
                  as (s' & Ho & Hl & Hpc' & Hx').
          exists s'. split; [exact Ho |].
          append_reg_step Hl Hpc' 36%nat d e r.
          - exact Hm.
          - append_dec Hl Hpc Hpc' 35%nat 36%nat. }
        destruct k as [| k].
        { (* 36: slli a0, a0, 32 *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & X29 & X11 & X12 & X10 & _). append_lf_facts (proj1 Hm).
          pose proof (append_reg_in _ _ _ X10) as X10'.
          pose proof (append_code_word s 36 Hcode ltac:(lia)) as W.
          destruct (append_36 n b s _ Hc Hpc X10' (Z.mod_pos_bound _ (2 ^ 64) ltac:(lia)) W)
                  as (s' & Ho & Hl & Hpc' & Hx').
          apply append_shl in Hx'; [| exact Rb1].
          exists s'. split; [exact Ho |].
          append_reg_step Hl Hpc' 37%nat d e r.
          - exact Hm.
          - append_dec Hl Hpc Hpc' 36%nat 37%nat. }
        destruct k as [| k].
        { (* 37: srli a0, a0, 32 *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & X29 & X11 & X12 & X10 & _). append_lf_facts (proj1 Hm).
          pose proof (append_code_word s 37 Hcode ltac:(lia)) as W.
          destruct (append_37 n b s _ Hc Hpc X10 Rb3 W) as (s' & Ho & Hl & Hpc' & Hx').
          rewrite Z.div_mul in Hx' by lia.
          exists s'. split; [exact Ho |].
          append_reg_step Hl Hpc' 38%nat d e r.
          - exact Hm.
          - append_dec Hl Hpc Hpc' 37%nat 38%nat. }
        destruct k as [| k].
        { (* 38: lw t2, 36(t0) *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & X29 & X11 & X12 & X10 & _). append_lf_facts (proj1 Hm).
          pose proof (append_code_word s 38 Hcode ltac:(lia)) as W.
          destruct (append_38 n b s (abi_arg0 l / 2 ^ 32) Hc Hpc X5 (append_rd _ _ _ H36) Rb2 W)
                  as (s' & Ho & Hl & Hpc' & Hx').
          exists s'. split; [exact Ho |].
          append_reg_step Hl Hpc' 39%nat d e r.
          - exact Hm.
          - append_dec Hl Hpc Hpc' 38%nat 39%nat. }
        destruct k as [| k].
        { (* 39: slli t2, t2, 32 *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & X29 & X11 & X12 & X10 & X7 & _). append_lf_facts (proj1 Hm).
          pose proof (append_reg_in _ _ _ X7) as X7'.
          pose proof (append_code_word s 39 Hcode ltac:(lia)) as W.
          destruct (append_39 n b s _ Hc Hpc X7' (Z.mod_pos_bound _ (2 ^ 64) ltac:(lia)) W)
                  as (s' & Ho & Hl & Hpc' & Hx').
          apply append_shl in Hx'; [| exact Rb2].
          exists s'. split; [exact Ho |].
          append_reg_step Hl Hpc' 40%nat d e r.
          - exact Hm.
          - append_dec Hl Hpc Hpc' 39%nat 40%nat. }
        destruct k as [| k].
        { (* 40: or a0, a0, t2 *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & X29 & X11 & X12 & X10 & X7 & _). append_lf_facts (proj1 Hm).
          pose proof (append_code_word s 40 Hcode ltac:(lia)) as W.
          destruct (append_40 n b s _ _ Hc Hpc X10 ltac:(lia) X7 Rb4 W) as (s' & Ho & Hl & Hpc' & Hx').
          rewrite append_lor in Hx'.
          exists s'. split; [exact Ho |].
          append_reg_step Hl Hpc' 41%nat d e r.
          - exact Hm.
          - append_dec Hl Hpc Hpc' 40%nat 41%nat. }
        destruct k as [| k].
        { (* 41: add a0, a0, t4 *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & X29 & X11 & X12 & X10 & _). append_lf_facts (proj1 Hm).
          pose proof (append_code_word s 41 Hcode ltac:(lia)) as W.
          destruct (append_41 n b s _ _ Hc Hpc X10 X29 W) as (s' & Ho & Hl & Hpc' & Hx').
          exists s'. split; [exact Ho |].
          append_reg_step Hl Hpc' 42%nat d e r.
          - exact Hm.
          - append_dec Hl Hpc Hpc' 41%nat 42%nat. }
        destruct k as [| k].
        { (* 42: lui ra, 20 *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X11 & X12 & X10 & _). append_lf_facts (proj1 Hm).
          pose proof (append_code_word s 42 Hcode ltac:(lia)) as W.
          destruct (append_42 n b s Hc Hpc W) as (s' & Ho & Hl & Hpc' & Hx').
          exists s'. split; [exact Ho |].
          append_reg_step Hl Hpc' 43%nat d e r.
          - exact Hm.
          - append_dec Hl Hpc Hpc' 42%nat 43%nat. }
        destruct k as [| k].
        { (* 43: jalr ra, 512(ra) *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X11 & X12 & X10 & X1 & _). append_lf_facts (proj1 Hm).
          pose proof (append_code_word s 43 Hcode ltac:(lia)) as W.
          destruct (append_43 n b s Hc Hpc X1 W) as (s' & Ho & Hl & He' & Hpc' & Hx').
          exists s'. split; [exact Ho |].
          append_elp_step Hl He' Hpc' 65%nat d e r.
          - exact Hm.
          - append_dec Hl Hpc Hpc' 43%nat 65%nat. }
        destruct k as [| k].
        { (* 44: bge zero, a0 *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X10 & _). destruct Hm as (Hlf & Rr & Hle & Hgt). append_lf_facts Hlf.
          pose proof (append_code_word s 44 Hcode ltac:(lia)) as W.
          destruct (Z_le_gt_dec r 0) as [Hr0 | Hr0].
          - destruct (append_44_t n b s r Hc Hpc X10 Rr Hr0 W) as (s' & Ho & Hl & Hpc').
            exists s'. split; [exact Ho |].
            append_reg_step Hl Hpc' 55%nat d e r.
            + exact (conj Hsv HG).
            + append_dec Hl Hpc Hpc' 44%nat 55%nat.
          - destruct (append_44_n n b s r Hc Hpc X10 Rr ltac:(lia) W) as (s' & Ho & Hl & Hpc').
            exists s'. split; [exact Ho |].
            append_reg_step Hl Hpc' 45%nat d e r.
            + split; [exact Hlf | split; [lia | apply Hgt; lia]].
            + append_dec Hl Hpc Hpc' 44%nat 45%nat. }
        destruct k as [| k].
        { (* 45: lui t0, 256 *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X10 & _). append_lf_facts (proj1 Hm).
          pose proof (append_code_word s 45 Hcode ltac:(lia)) as W.
          destruct (append_45 n b s Hc Hpc W) as (s' & Ho & Hl & Hpc' & Hx').
          exists s'. split; [exact Ho |].
          append_reg_step Hl Hpc' 46%nat d e r.
          - exact Hm.
          - append_dec Hl Hpc Hpc' 45%nat 46%nat. }
        destruct k as [| k].
        { (* 46: addi t0, t0, 0 *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & X10 & _). append_lf_facts (proj1 Hm).
          pose proof (append_code_word s 46 Hcode ltac:(lia)) as W.
          destruct (append_46 n b s _ Hc Hpc X5 W) as (s' & Ho & Hl & Hpc' & Hx').
          exists s'. split; [exact Ho |].
          append_reg_step Hl Hpc' 47%nat d e r.
          - exact Hm.
          - append_dec Hl Hpc Hpc' 46%nat 47%nat. }
        destruct k as [| k].
        { (* 47: lw t4, 44(t0) *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & X10 & _). append_lf_facts (proj1 Hm).
          pose proof (append_lf_cnt _ _ _ _ _ _ _ Hsb (proj1 Hm)) as Hcr.
          pose proof (append_code_word s 47 Hcode ltac:(lia)) as W.
          destruct (append_47 n b s d Hc Hpc X5 (append_rd _ _ _ H44) ltac:(unfold RING in *; lia) W)
                  as (s' & Ho & Hl & Hpc' & Hx').
          apply append_reg_sx in Hx'; [| unfold RING in *; lia].
          exists s'. split; [exact Ho |].
          append_reg_step Hl Hpc' 48%nat d e r.
          - exact Hm.
          - append_dec Hl Hpc Hpc' 47%nat 48%nat. }
        destruct k as [| k].
        { (* 48: add t4, t4, a0 *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & X10 & X29 & _). destruct Hm as (Hlf & Hr0 & Hed). append_lf_facts Hlf.
          pose proof (append_code_word s 48 Hcode ltac:(lia)) as W.
          destruct (append_48 n b s _ _ Hc Hpc X29 X10 W) as (s' & Ho & Hl & Hpc' & Hx').
          rewrite <- Hed in Hx'.
          exists s'. split; [exact Ho |].
          append_reg_step Hl Hpc' 49%nat d e r.
          - split; [exact Hlf | lia].
          - append_dec Hl Hpc Hpc' 48%nat 49%nat. }
        destruct k as [| k].
        { (* 49: sw t4, 44(t0) *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & X29 & _). destruct Hm as (Hlf & Hde). append_lf_facts Hlf.
          pose proof (append_lf_cnt _ _ _ _ _ _ _ Hsb Hlf) as Hcr.
          pose proof (append_code_word s 49 Hcode ltac:(lia)) as W.
          destruct (append_49 n b s _ Hc Hpc X5 X29 W) as (s' & Ho & Hl & Hpc').
          pose proof (append_store (st_mem s) 0x10002c 44 e eq_refl ltac:(lia)) as (S1 & S2 & S3 & _).
          assert (S1' : append_wm (_mem_write (st_mem s) (definitions.Z_to_bv 64 0x10002c) 4
                  (definitions.Z_to_bv 32 e)) 44 = e) by (rewrite S1; apply Z.mod_small; unfold RING in *; lia).
          exists s'. split; [exact Ho |].
          append_st_step Hl Hpc' 44 50%nat e e r.
          - destruct Hsv as (H24 & H28).
            split; [exact Hpre |]. split; [lia |]. split; [lia |].
            split; [split; rewrite S2 by lia; assumption |].
            split; [rewrite S2 by lia; exact H32 |].
            split; [rewrite S2 by lia; exact H36 |].
            split; [rewrite S2 by lia; exact H40 |].
            split; [exact S1' |].
            split; [exact Hbk |].
            exact (append_G_lo _ _ _ _ _ _ (fun x Hx => S3 x ltac:(lia)) HG).
          - rewrite (append_Mz_pt _ 49 _ Hpc ltac:(lia)), (append_Mz_pt _ 50 _ Hpc' ltac:(lia)), (proj1 Hl).
            cbn [st_mem]. rewrite S1'. append_mk_tac. lia. }
        destruct k as [| k].
        { (* 50: jal zero, -112 *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & _). append_lf_facts Hm.
          pose proof (append_code_word s 50 Hcode ltac:(lia)) as W.
          destruct (append_50 n b s Hc Hpc W) as (s' & Ho & Hl & Hpc').
          exists s'. split; [exact Ho |].
          append_reg_step Hl Hpc' 22%nat d e r.
          - exact Hm.
          - append_dec Hl Hpc Hpc' 50%nat 22%nat. }
        destruct k as [| k].
        { (* 51: lw a0, 12(t0) *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & X29 & _). append_lf_facts (proj1 Hm).
          pose proof (append_GT _ _ _ _ _ HG (proj1 Hpre)) as (_ & _ & _ & H12 & _).
          pose proof (append_code_word s 51 Hcode ltac:(lia)) as W.
          destruct (append_51 n b s (L.log_nxt sg) Hc Hpc X5 (append_rd _ _ _ H12) ltac:(lia) W)
                  as (s' & Ho & Hl & Hpc' & Hx').
          apply append_reg_sx in Hx'; [| lia].
          exists s'. split; [exact Ho |].
          append_reg_step Hl Hpc' 52%nat d e r.
          - exact Hm.
          - append_dec Hl Hpc Hpc' 51%nat 52%nat. }
        destruct k as [| k].
        { (* 52: add a0, a0, t4 *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & X29 & X10 & _). append_lf_facts (proj1 Hm).
          pose proof (append_code_word s 52 Hcode ltac:(lia)) as W.
          destruct (append_52 n b s _ _ Hc Hpc X10 X29 W) as (s' & Ho & Hl & Hpc' & Hx').
          exists s'. split; [exact Ho |].
          append_reg_step Hl Hpc' 53%nat d e r.
          - exact Hm.
          - append_dec Hl Hpc Hpc' 52%nat 53%nat. }
        destruct k as [| k].
        { (* 53: sw a0, 12(t0) *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & X10 & _). destruct Hm as (Hlf & Hdc). subst d.
          append_lf_facts Hlf.
          pose proof (append_code_word s 53 Hcode ltac:(lia)) as W.
          destruct (append_53 n b s _ Hc Hpc X5 X10 W) as (s' & Ho & Hl & Hpc').
          pose proof (append_store (st_mem s) 0x10000c 12 (L.log_nxt sg + abi_arg1 l) eq_refl ltac:(lia))
                  as (S1 & S2 & S3 & _).
          exists s'. split; [exact Ho |].
          append_st_step Hl Hpc' 12 54%nat (abi_arg1 l) e (L.log_nxt sg + abi_arg1 l).
          - destruct Hsv as (H24 & H28).
            split; [split; rewrite S2 by lia; assumption |].
            split; [exact (append_G_ok l sg _ fs fl Harg Hsb ltac:(lia) ltac:(lia) Hbn Hna Hlf) |].
            right. split; [exact Hpre | reflexivity].
          - append_dec Hl Hpc Hpc' 53%nat 54%nat. }
        destruct k as [| k].
        { (* 54: jal zero, 8 *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X10 & _).
          pose proof (append_code_word s 54 Hcode ltac:(lia)) as W.
          destruct (append_54 n b s Hc Hpc W) as (s' & Ho & Hl & Hpc').
          exists s'. split; [exact Ho |].
          append_reg_step Hl Hpc' 56%nat d e r.
          - exact Hm.
          - append_dec Hl Hpc Hpc' 54%nat 56%nat. }
        destruct k as [| k].
        { (* 55: addi a0, zero, -1 *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hm as (Hsv & HG).
          pose proof (append_code_word s 55 Hcode ltac:(lia)) as W.
          destruct (append_55 n b s Hc Hpc W) as (s' & Ho & Hl & Hpc' & Hx').
          exists s'. split; [exact Ho |].
          append_reg_step Hl Hpc' 56%nat d e (-1).
          - exact (conj Hsv (conj (append_ret_fail _ _ _ _ _ HG) (or_introl eq_refl))).
          - append_dec Hl Hpc Hpc' 55%nat 56%nat. }
        destruct k as [| k].
        { (* 56: lui t0, 256 *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X10 & _).
          pose proof (append_code_word s 56 Hcode ltac:(lia)) as W.
          destruct (append_56 n b s Hc Hpc W) as (s' & Ho & Hl & Hpc' & Hx').
          exists s'. split; [exact Ho |].
          append_reg_step Hl Hpc' 57%nat d e r.
          - exact Hm.
          - append_dec Hl Hpc Hpc' 56%nat 57%nat. }
        destruct k as [| k].
        { (* 57: addi t0, t0, 0 *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & X10 & _).
          pose proof (append_code_word s 57 Hcode ltac:(lia)) as W.
          destruct (append_57 n b s _ Hc Hpc X5 W) as (s' & Ho & Hl & Hpc' & Hx').
          exists s'. split; [exact Ho |].
          append_reg_step Hl Hpc' 58%nat d e r.
          - exact Hm.
          - append_dec Hl Hpc Hpc' 57%nat 58%nat. }
        destruct k as [| k].
        { (* 58: lw t1, 28(t0) *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & X10 & _). pose proof Hm as ((H24 & H28) & _).
          pose proof (append_code_word s 58 Hcode ltac:(lia)) as W.
          destruct (append_58 n b s (abi_ra l / 2 ^ 32) Hc Hpc X5 (append_rd _ _ _ H28) Ra2 W)
                  as (s' & Ho & Hl & Hpc' & Hx').
          exists s'. split; [exact Ho |].
          append_reg_step Hl Hpc' 59%nat d e r.
          - exact Hm.
          - append_dec Hl Hpc Hpc' 58%nat 59%nat. }
        destruct k as [| k].
        { (* 59: slli t1, t1, 32 *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & X10 & X6 & _).
          pose proof (append_reg_in _ _ _ X6) as X6'.
          pose proof (append_code_word s 59 Hcode ltac:(lia)) as W.
          destruct (append_59 n b s _ Hc Hpc X6' (Z.mod_pos_bound _ (2 ^ 64) ltac:(lia)) W)
                  as (s' & Ho & Hl & Hpc' & Hx').
          apply append_shl in Hx'; [| exact Ra2].
          exists s'. split; [exact Ho |].
          append_reg_step Hl Hpc' 60%nat d e r.
          - exact Hm.
          - append_dec Hl Hpc Hpc' 59%nat 60%nat. }
        destruct k as [| k].
        { (* 60: lw ra, 24(t0) *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X5 & X10 & X6 & _). pose proof Hm as ((H24 & H28) & _).
          pose proof (append_code_word s 60 Hcode ltac:(lia)) as W.
          destruct (append_60 n b s (abi_ra l mod 2 ^ 32) Hc Hpc X5 (append_rd _ _ _ H24) Ra1 W)
                  as (s' & Ho & Hl & Hpc' & Hx').
          exists s'. split; [exact Ho |].
          append_reg_step Hl Hpc' 61%nat d e r.
          - exact Hm.
          - append_dec Hl Hpc Hpc' 60%nat 61%nat. }
        destruct k as [| k].
        { (* 61: slli ra, ra, 32 *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X10 & X6 & X1 & _).
          pose proof (append_reg_in _ _ _ X1) as X1'.
          pose proof (append_code_word s 61 Hcode ltac:(lia)) as W.
          destruct (append_61 n b s _ Hc Hpc X1' (Z.mod_pos_bound _ (2 ^ 64) ltac:(lia)) W)
                  as (s' & Ho & Hl & Hpc' & Hx').
          apply append_shl in Hx'; [| exact Ra1].
          exists s'. split; [exact Ho |].
          append_reg_step Hl Hpc' 62%nat d e r.
          - exact Hm.
          - append_dec Hl Hpc Hpc' 61%nat 62%nat. }
        destruct k as [| k].
        { (* 62: srli ra, ra, 32 *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X10 & X6 & X1 & _).
          pose proof (append_code_word s 62 Hcode ltac:(lia)) as W.
          destruct (append_62 n b s _ Hc Hpc X1 Ra3 W) as (s' & Ho & Hl & Hpc' & Hx').
          rewrite Z.div_mul in Hx' by lia.
          exists s'. split; [exact Ho |].
          append_reg_step Hl Hpc' 63%nat d e r.
          - exact Hm.
          - append_dec Hl Hpc Hpc' 62%nat 63%nat. }
        destruct k as [| k].
        { (* 63: or ra, ra, t1 *)
          cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
          destruct Hr as (X10 & X6 & X1 & _).
          pose proof (append_code_word s 63 Hcode ltac:(lia)) as W.
          destruct (append_63 n b s _ _ Hc Hpc X1 ltac:(lia) X6 Ra4 W) as (s' & Ho & Hl & Hpc' & Hx').
          rewrite append_lor in Hx'.
          exists s'. split; [exact Ho |].
          append_reg_step Hl Hpc' 64%nat d e r.
          - exact Hm.
          - append_dec Hl Hpc Hpc' 63%nat 64%nat. }
        lia.
Qed.

(* ========================================================================== *)
(* The return                                                                 *)
(* ========================================================================== *)

Lemma append_last l sg r s fs fl d e :
        append_CL l sg ->
        append_CS l s ->
        append_pt l sg 64 d e r s fs fl ->
                forall n b, exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ RET Oappend l sg s s' fs fl.
Proof.
        intros HL HC (Hpc & Hr & Hm) n b.
        pose proof HC as (Hc & Hcode & _ & _).
        pose proof HL as (Hl0 & HE & Harg & Hsb).
        pose proof HE as (_ & _ & Hev & _).
        pose proof (append_CL_rng l sg HL) as (Rra & Rbuf & Rcnt & Rdn & Rdr & Rn).
        cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
        destruct Hr as (X10 & X1 & _). destruct Hm as (Hsv & HG & Hrr).
        pose proof (append_code_word s 64 Hcode ltac:(lia)) as W.
        destruct (append_64 n b s (abi_ra l) Hc Hpc X1 Hev W) as (s' & Ho & Hl & He & Hpc').
        assert (HC' : append_CS l s').
        { refine (append_CS_elp _ _ _ _ _ Hl He HC). right. reflexivity. }
        exists s'. split; [exact Ho |].
        pose proof HC' as (_ & _ & Hst & Hmr).
        assert (Rr : - 2 ^ 63 <= r < 2 ^ 63) by (destruct Hrr as [-> | ((_ & _ & Hx) & ->)]; lia).
        pose proof (reg_only _ _ _ _ _ Hl X10 eq_refl) as X10'.
        assert (Er : abi_signed_res0 s' = r) by exact (append_reg_signed T.x10 r s' X10' Rr).
        rewrite <- (proj1 Hl) in HG.
        apply (ret_intro Oappend l sg s s' fs fl).
        - exact Hl0.
        - exact HE.
        - exact Hst.
        - exact Hmr.
        - exact (reg_pc _ _ Hpc' Rra).
        - change (L.log_op_append (hid Oappend sg) (_mem_bytes (zt l) (abi_arg0 l) (abi_arg1 l))
                  (abi_signed_res0 s') (ret_state Oappend sg l s')).
          set (bytes := _mem_bytes (zt l) (abi_arg0 l) (abi_arg1 l)).
          assert (Harg' : L.st_arg sg = L.arg_append bytes) by exact Harg.
          assert (Hlen : Z.of_nat (List.length bytes) = abi_arg1 l) by (unfold bytes; rewrite append_bytes_len; lia).
          pose proof (append_ret_log sg bytes r Harg') as (El & _ & _ & _ & _).
          assert (El' : L.st_log (ret_state Oappend sg l s') = L.st_log (ret_abs Oappend sg r))
                  by (rewrite <- Er; reflexivity).
          unfold L.log_op_append. cbv zeta. rewrite Er, El', El.
          destruct Hrr as [Er1 | ((ES & Hcap & Hlt) & Er1)].
          + right. subst r. split; reflexivity.
          + left. subst r.
            assert (Ef : (L.log_nxt sg + abi_arg1 l =? -1) = false) by (apply Z.eqb_neq; lia).
            rewrite Ef. rewrite Ef in El.
            split; [exact ES |].
            change (L.log_nxt (hid Oappend sg)) with (L.log_nxt sg).
            change (L.st_dur_lo (hid Oappend sg)) with (L.st_dur_lo sg).
            change (L.st_log (hid Oappend sg)) with (L.st_log sg).
            split; [rewrite Hlen; unfold L.TL_LOG_CAPACITY; unfold RING in Hcap; lia |].
            split; [reflexivity |].
            rewrite (nxt_append sg (ret_state Oappend sg l s') bytes ltac:(rewrite El', El; reflexivity)). lia.
        - apply (append_G_fields s' fs fl (ret_abs Oappend sg r)).
          + exact (append_G_of l s' fs fl _ HG).
          + rewrite <- Er. reflexivity.
          + rewrite <- Er. reflexivity.
          + rewrite <- Er. reflexivity.
          + rewrite <- Er. reflexivity.
          + rewrite <- Er. reflexivity.
Qed.

(* ========================================================================== *)
(* The file                                                                   *)
(* ========================================================================== *)

Lemma append_file_args l sg d e r s fs fl :
        append_CL l sg ->
        append_pt l sg 65 d e r s fs fl ->
                abi_arg0 s = abi_arg0 l + d
                /\ abi_arg1 s = Z.min (abi_arg1 l - d) (RING - (L.log_nxt sg + d) mod RING)
                /\ abi_signed_arg2 s = RING + (L.log_nxt sg + d) mod RING
                /\ abi_ra s = 0x114b0
                /\ _pc_addr s = 0x14200
                /\ 0 <= d < abi_arg1 l
                /\ abi_arg1 l <= RING.
Proof.
        intros HL (Hpc & Hr & Hm). cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
        destruct Hr as (X10 & X11 & X12 & X1 & _). destruct Hm as (Hlf & Hdc).
        pose proof Hlf as (_ & Hd & _).
        pose proof HL as (_ & _ & _ & Hsb).
        pose proof (append_CL_rng l sg HL) as (Rra & Rbuf & Rcnt & Rdn & Rdr & Rn).
        pose proof (append_CL_buf l sg HL) as (Hbn & _).
        pose proof (append_lf_cnt _ _ _ _ _ _ _ Hsb Hlf) as Hcr.
        pose proof (Z.mod_pos_bound (L.log_nxt sg + d) RING ltac:(unfold RING; lia)) as Rof.
        split; [exact (reg_abi T.x10 _ s X10 ltac:(lia)) |].
        split; [exact (reg_abi T.x11 _ s X11 ltac:(unfold RING in *; lia)) |].
        split; [exact (append_reg_signed T.x12 _ s X12 ltac:(unfold RING in *; lia)) |].
        split; [exact (reg_abi T.x1 _ s X1 ltac:(lia)) |].
        split; [exact (reg_pc _ _ Hpc (append_pc_range 65 ltac:(lia))) |].
        lia.
Qed.

Lemma append_fpre l sg d e r s fs fl :
        append_CL l sg ->
        append_CS l s ->
        append_pt l sg 65 d e r s fs fl ->
                fpre Fpwrite s fs /\ abi_ra s <> _pc_addr s.
Proof.
        intros HL HC Hp.
        destruct (append_file_args l sg d e r s fs fl HL Hp) as (A0 & A1 & A2 & Ara & E & Hd & Hcr).
        destruct Hp as (_ & _ & Hm). cbn [append_m] in Hm. destruct Hm as (Hlf & Hdc).
        pose proof Hlf as (Hpre & _ & _ & _ & _ & _ & _ & _ & _ & HG).
        pose proof (append_GT _ _ _ _ _ HG (proj1 Hpre)) as (_ & _ & _ & _ & _ & _ & Hfs & _).
        pose proof (append_CL_buf l sg HL) as (Hbn & _).
        pose proof HL as (_ & HE & _).
        pose proof HC as (_ & _ & Hls & _).
        split; [split; [| split; [exact Hfs |]] |].
        - destruct HE as (Hp0 & _). pose proof Hls as ((H2 & _) & _).
          unfold abi_precond, abi_sp, _state_regs_to_z in *. unfold _state_regs_to_bv in H2.
          rewrite <- H2. exact Hp0.
        - rewrite A0, A1. lia.
        - rewrite Ara, E. lia.
Qed.

(* The call of the file: to the point 44. *)
Lemma append_file l sg d e r s fs fl s' fl' :
        append_CL l sg ->
        append_CS l s ->
        append_pt l sg 65 d e r s fs fl ->
        FG.stepcond s s' ->
        FT.fs_op_pwrite fl (FG._mem_bytes s (abi_arg0 s) (abi_arg1 s)) (abi_signed_arg2 s)
                (abi_signed_res0 s') fl' ->
                append_CS l s'
                /\ rec_ok fl' sg
                /\ rec_ok fl' (hid Oappend sg)
                /\ (exists k' d' e' r', append_pt l sg k' d' e' r' s' fs fl')
                /\ 0 <= append_Mz l s' < append_Mz l s.
Proof.
        intros HL HC Hp (Hst & Hpm & Hret) Hpw.
        destruct (append_file_args l sg d e r s fs fl HL Hp) as (A0 & A1 & A2 & Ara & E & Hd & Hcr).
        destruct Hp as (Hpc & _ & Hm). cbn [append_m] in Hm. destruct Hm as (Hlf & Hdc).
        pose proof Hlf as (Hpre & _ & _ & Hsv & H32 & H36 & H40 & H44 & Hbk & HG).
        pose proof HL as (_ & _ & _ & Hsb).
        pose proof (append_CL_rng l sg HL) as (Rra & Rbuf & Rcnt & Rdn & Rdr & Rn).
        pose proof (append_CL_buf l sg HL) as (Hbn & Hna).
        pose proof HC as (Hc & Hcode & Hls & Hmr).
        assert (Hpm' : st_mem s' = st_mem s) by (symmetry; exact Hpm).
        assert (Hret' : _pc_addr s' = abi_ra s) by exact Hret.
        rewrite A0, A1, A2 in Hpw.
        destruct (append_file_bok l sg fl fl' d s (abi_signed_res0 s') _ _ eq_refl eq_refl Hsb Hpre
                ltac:(lia) ltac:(lia) Hbn Hna Hmr Hbk Hpw) as (Bk & Hlo & Hring & Hrc).
        set (rr := abi_signed_res0 s') in *.
        set (e' := if 0 <? rr then d + rr else d) in *.
        assert (He' : d <= e' /\ e' <= abi_arg1 l /\ (rr <= 0 -> e' = d) /\ (0 < rr -> e' = d + rr))
                by (unfold e'; destruct (Z.ltb_spec 0 rr); lia).
        destruct He' as (He1 & He2 & He3 & He4).
        assert (HG' : append_GM l (st_mem s) fs fl' sg)
                by exact (append_G_file l (st_mem s) fs fl fl' sg HG (proj1 Hpre) Hlo Hring).
        assert (Hpc' : reg T.PC (append_pc 44) s').
        { apply pc_reg. rewrite Hret', Ara. reflexivity. }
        split.
        { split; [exact (conf_keep s s' (proj2 Hst) Hc) |].
          split; [exact (append_code_mem s s' Hpm' Hcode) |].
          split; [exact (abi_stepcond_trans l s s' Hls Hst) |].
          intros a Ha. rewrite Hpm'. exact (Hmr a Ha). }
        split; [exact (G_rec _ fs fl' sg HG') |].
        split; [exact (G_rec_hid Oappend _ fs fl' sg HG') |].
        split.
        { exists 44%nat, d, e', rr. split; [exact Hpc' |].
          split; [cbn [append_rl append_regs]; split; [exact (proj1 (append_signed_reg s' T.x10)) | exact I] |].
          cbn [append_m]. rewrite Hpm'.
          split; [| split; [exact (proj2 (append_signed_reg s' T.x10)) | split; [exact He3 | exact He4]]].
          refine (conj Hpre (conj (conj (proj1 Hd) He1) (conj He2 (conj Hsv (conj H32 (conj H36 (conj H40
                  (conj H44 (conj Bk HG'))))))))). }
        rewrite (append_Mz_pt _ 65 _ Hpc ltac:(lia)), (append_Mz_pt _ 44 _ Hpc' ltac:(lia)), Hpm', H44.
        append_mk_tac. lia.
Qed.

(* ========================================================================== *)
(* The code                                                                   *)
(* ========================================================================== *)

Lemma append_sizes :
        _section_size (tl_log_setup_sec e_static) = 220
        /\ _section_size (tl_log_append_sec e_static) = 260
        /\ _section_size (tl_log_read_sec e_static) = 96
        /\ _section_size (tl_log_truncate_prefix_sec e_static) = 56
        /\ _section_size (tl_log_flush_sec e_static) = 232
        /\ _section_size (tl_log_stat_sec e_static) = 84.
Proof.
        vm_compute. repeat split.
Qed.

Lemma append_in_sec k s :
        (k < 65)%nat ->
        _pc_addr s = append_pc k ->
                in_sec Oappend s.
Proof.
        intros Hk E. pose proof append_sizes as (_ & S1 & _).
        unfold in_sec. cbn [op_addr sec_of]. rewrite E, S1. unfold append_pc.
        destruct (Nat.eqb_spec k 65); lia.
Qed.

Lemma append_not_code s :
        _pc_addr s = 0x14200 ->
                ~ in_code s.
Proof.
        intros H (x & Hx). pose proof append_sizes as (S0 & S1 & S2 & S3 & S4 & S5).
        unfold in_sec in Hx. destruct x; cbn [op_addr sec_of] in Hx; lia.
Qed.

Lemma append_in_log k :
        (k <= 65)%nat ->
                addr_in_log_sec e_static (append_pc k) = true.
Proof.
        intros Hk. destruct (Nat.eq_dec k 65) as [-> | Hn]; [vm_compute; reflexivity |].
        pose proof append_sizes as (_ & S1 & _).
        assert (H : addr_in_sec e_static "tl_log_append"%string (tl_log_append_sec e_static) (append_pc k) = true).
        { unfold addr_in_sec. rewrite S1. change (e_static "tl_log_append"%string) with 0x11400.
          unfold append_pc. destruct (Nat.eqb_spec k 65) as [| _]; [lia |].
          apply andb_true_intro. split; [apply Z.leb_le | apply Z.ltb_lt]; lia. }
        unfold addr_in_log_sec. rewrite H, orb_true_r. reflexivity.
Qed.

Lemma append_pc_int k s :
        (0 < k <= 65)%nat ->
        _pc_addr s = append_pc k ->
                pc_internal e_static s = true.
Proof.
        intros Hk E. unfold pc_internal, at_label. rewrite E, (append_in_log k ltac:(lia)).
        change (e_static "tl_log_setup"%string) with 0x11000.
        change (e_static "tl_log_append"%string) with 0x11400.
        change (e_static "tl_log_read"%string) with 0x11800.
        change (e_static "tl_log_truncate_prefix"%string) with 0x11c00.
        change (e_static "tl_log_flush"%string) with 0x12000.
        change (e_static "tl_log_stat"%string) with 0x12400.
        assert (P : 0x11400 < append_pc k <= 0x11500 \/ append_pc k = 0x14200)
                by (unfold append_pc; destruct (Nat.eqb_spec k 65); lia).
        destruct (Z.eqb_spec (append_pc k) 0x11000); [lia |].
        destruct (Z.eqb_spec (append_pc k) 0x11400); [lia |].
        destruct (Z.eqb_spec (append_pc k) 0x11800); [lia |].
        destruct (Z.eqb_spec (append_pc k) 0x11c00); [lia |].
        destruct (Z.eqb_spec (append_pc k) 0x12000); [lia |].
        destruct (Z.eqb_spec (append_pc k) 0x12400); [lia |].
        reflexivity.
Qed.

Lemma append_fop k s :
        _pc_addr s = append_pc k ->
        (k <= 65)%nat ->
                fop_at s = if Nat.eqb k 65 then Some Fpwrite else None.
Proof.
        intros E Hk. unfold fop_at. cbv zeta. rewrite E. unfold append_pc.
        destruct (Nat.eqb_spec k 65) as [_ | Hn]; [reflexivity |].
        destruct (Z.eqb_spec (0x11400 + 4 * Z.of_nat k) 0x14000); [lia |].
        destruct (Z.eqb_spec (0x11400 + 4 * Z.of_nat k) 0x14100); [lia |].
        destruct (Z.eqb_spec (0x11400 + 4 * Z.of_nat k) 0x14200); [lia |].
        destruct (Z.eqb_spec (0x11400 + 4 * Z.of_nat k) 0x14300); [lia |].
        reflexivity.
Qed.

Lemma append_code_E l :
        E_precond e_static l ->
                code_ok l.
Proof.
        intros (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & C0 & C1 & C2 & C3 & C4 & C5).
        exact (conj C0 (conj C1 (conj C2 (conj C3 (conj C4 C5))))).
Qed.

(* ========================================================================== *)
(* The contract                                                               *)
(* ========================================================================== *)

Definition append_C (l : state) (sg : L.state) (s : state) (fs : option bool) (fl : FT.log) : Prop :=
        append_CL l sg
        /\ append_CS l s
        /\ rec_ok fl sg
        /\ rec_ok fl (hid Oappend sg)
        /\ exists k d e r, append_pt l sg k d e r s fs fl.

Definition append_M (l : state) (sg : L.state) (s : state) (fs : option bool) (fl : FT.log) : nat :=
        Z.to_nat (append_Mz l s).

(* The state after an instruction before the last one. *)
Definition append_nx (l : state) (sg : L.state) (s : state) (fs : option bool) (fl : FT.log) (s' : state) : Prop :=
        append_CS l s'
        /\ (exists k' d' e' r', append_pt l sg k' d' e' r' s' fs fl)
        /\ 0 <= append_Mz l s' < append_Mz l s
        /\ _pc_addr s' <> _pc_addr s.

Lemma append_go_1 l sg k d e r s fs fl :
        append_CL l sg ->
        append_CS l s ->
        append_pt l sg k d e r s fs fl ->
        (k < 64)%nat ->
                (forall s', exec_eval_step_1 s s' -> append_nx l sg s fs fl s')
                /\ (exists s', exec_eval_step_1 s s' /\ append_nx l sg s fs fl s').
Proof.
        intros HL HC Hp Hk. exact (step_tla s (append_nx l sg s fs fl) (append_go l sg k d e r s fs fl HL HC Hp Hk)).
Qed.

Lemma append_c_entry l sg fs fl :
        _pc_addr l = op_addr Oappend ->
        E_precond e_static l ->
        G l fs fl sg ->
        L.st_arg sg = arg_of Oappend (zt l) ->
                append_C l sg l fs fl.
Proof.
        intros H0 HE HG Ha.
        split; [exact (conj H0 (conj HE (conj Ha (proj1 HG)))) |].
        split.
        { split; [exact (proj1 (proj2 HE)) |]. split; [exact (append_code_E l HE) |].
          split; [exact (abi_stepcond_refl l) |]. intros a _. reflexivity. }
        split; [exact (G_rec l fs fl sg HG) |].
        split; [exact (G_rec_hid Oappend l fs fl sg HG) |].
        exists 0%nat, 0, 0, 0. split; [exact (pc_reg _ _ H0) |].
        split; [cbn [append_rl append_regs];
                exact (conj (abi_reg T.x1 l) (conj (abi_reg T.x10 l) (conj (abi_reg T.x11 l)
                        (conj (abi_reg T.x12 l) I)))) |].
        cbn [append_m]. split; [reflexivity | exact (append_GM_of l l fs fl sg HG)].
Qed.

Lemma append_c_in l sg s fs fl :
        append_C l sg s fs fl ->
                (in_sec Oappend s \/ fop_at s <> None)
                /\ conf_default s
                /\ code_ok s
                /\ (pc_internal e_static s = true \/ _pc_addr s = op_addr Oappend).
Proof.
        intros (HL & HC & _ & _ & k & d & e & r & Hp).
        pose proof (append_pt_k _ _ _ _ _ _ _ _ _ Hp) as Hk.
        pose proof (append_pt_pc _ _ _ _ _ _ _ _ _ Hp) as E.
        pose proof HC as (Hc & Hcode & _).
        split; [| split; [exact Hc | split; [exact Hcode |]]].
        - destruct (Nat.eq_dec k 65) as [-> | Hn].
          + right. rewrite (append_fop 65 s E ltac:(lia)). discriminate.
          + left. exact (append_in_sec k s ltac:(lia) E).
        - destruct k as [| k].
          + right. exact E.
          + left. exact (append_pc_int (S k) s ltac:(lia) E).
Qed.

Lemma append_c_lab l sg s fs fl :
        append_C l sg s fs fl ->
        _pc_addr s = op_addr Oappend ->
                lab_eq l s.
Proof.
        intros (HL & HC & _ & _ & k & d & e & r & Hp) H.
        pose proof (append_pt_pc _ _ _ _ _ _ _ _ _ Hp) as E.
        rewrite H in E. cbn [op_addr] in E.
        assert (k = 0%nat) as ->.
        { unfold append_pc in E. destruct (Nat.eqb_spec k 65); lia. }
        destruct Hp as (_ & Hr & Hm). cbn [append_rl append_regs] in Hr. cbn [append_m] in Hm.
        destruct Hr as (X1 & X10 & X11 & X12 & _). destruct Hm as (Hmem & _).
        pose proof HC as (_ & _ & Hst & _).
        split; [exact Hst |]. split; [exact (abi_stepcond_sym l s Hst) |].
        split; [exact Hmem |].
        split; [exact (reg_abi T.x1 _ s X1 (abi_range T.x1 l)) |].
        split; [exact (reg_abi T.x10 _ s X10 (abi_range T.x10 l)) |].
        split; [exact (reg_abi T.x11 _ s X11 (abi_range T.x11 l)) |].
        exact (append_reg_signed_eq T.x12 l s X12).
Qed.

Lemma append_c_file l sg s fs fl y :
        append_C l sg s fs fl ->
        fop_at s = Some y ->
                fpre y s fs /\ abi_ra s <> _pc_addr s.
Proof.
        intros (HL & HC & _ & _ & k & d & e & r & Hp) Hy.
        pose proof (append_pt_k _ _ _ _ _ _ _ _ _ Hp) as Hk.
        pose proof (append_pt_pc _ _ _ _ _ _ _ _ _ Hp) as E.
        rewrite (append_fop k s E Hk) in Hy.
        destruct (Nat.eqb_spec k 65) as [-> | Hn]; [| discriminate Hy].
        injection Hy as <-. exact (append_fpre l sg d e r s fs fl HL HC Hp).
Qed.

Lemma append_c_enabled l sg s fs fl :
        append_C l sg s fs fl ->
        in_code s ->
                exists s', exec_eval_step_1 s s' /\ s' <> s.
Proof.
        intros (HL & HC & _ & _ & k & d & e & r & Hp) Hin.
        pose proof (append_pt_k _ _ _ _ _ _ _ _ _ Hp) as Hk.
        pose proof (append_pt_pc _ _ _ _ _ _ _ _ _ Hp) as E.
        destruct (Nat.lt_ge_cases k 64) as [H | H].
        - destruct (proj2 (append_go_1 l sg k d e r s fs fl HL HC Hp H)) as (s' & H1 & (_ & _ & Hlt & _)).
          exists s'. split; [exact H1 |]. intros Hs. rewrite Hs in Hlt. lia.
        - destruct (Nat.eq_dec k 64) as [-> | Hn].
          + destruct (proj2 (step_tla s (fun s' => RET Oappend l sg s s' fs fl)
                    (append_last l sg r s fs fl d e HL HC Hp))) as (s' & H1 & Hret).
            exists s'. split; [exact H1 |]. intros Hs. rewrite Hs in Hret.
            destruct Hret as (Hout & _). rewrite E, (append_in_log 64 ltac:(lia)) in Hout.
            discriminate Hout.
          + exfalso. apply (append_not_code s); [| exact Hin].
            rewrite E. replace k with 65%nat by lia. reflexivity.
Qed.

Lemma append_c_reset l sg s fs fl :
        append_C l sg s fs fl ->
                rec_ok fl (if Z.eqb (_pc_addr s) (op_addr Oappend) then sg else hid Oappend sg).
Proof.
        intros (_ & _ & H & H' & _). destruct (Z.eqb _ _); [exact H | exact H'].
Qed.

Lemma append_c_step l sg s fs fl s' fs' fl' :
        append_C l sg s fs fl ->
        STEP s fs fl s' fs' fl' ->
        s' <> s ->
                RET Oappend l sg s s' fs' fl'
                \/ (append_C l sg s' fs' fl'
                     /\ ((append_M l sg s' fs' fl' < append_M l sg s fs fl)%nat
                         \/ (exec_eval_step_2 s s' /\ append_M l sg s' fs' fl' = append_M l sg s fs fl))).
Proof.
        intros (HL & HC & Hrec & Hrech & k & d & e & r & Hp) (Hs1 & Hs2) _.
        pose proof (append_pt_k _ _ _ _ _ _ _ _ _ Hp) as Hk.
        pose proof (append_pt_pc _ _ _ _ _ _ _ _ _ Hp) as E.
        unfold append_M.
        destruct (Nat.eq_dec k 65) as [-> | Hn].
        - right.
          pose proof (append_fop 65 s E ltac:(lia)) as Hf. cbn [Nat.eqb] in Hf.
          destruct (append_fpre l sg d e r s fs fl HL HC Hp) as (Hpre & _).
          destruct (Hs2 Fpwrite Hf Hpre) as (Hsc & Hpw & Hfs).
          subst fs'.
          destruct (append_file l sg d e r s fs fl s' fl' HL HC Hp Hsc Hpw) as (HC' & Hrec' & Hrech' & Hp' & Hlt).
          split; [exact (conj HL (conj HC' (conj Hrec' (conj Hrech' Hp')))) |].
          left. apply Z2Nat.inj_lt; lia.
        - assert (Hin : in_code s) by (exists Oappend; exact (append_in_sec k s ltac:(lia) E)).
          destruct (Hs1 Hin) as ([H1 | H2] & -> & ->).
          + destruct (Nat.eq_dec k 64) as [-> | Hn'].
            * left. exact (proj1 (step_tla s (fun s' => RET Oappend l sg s s' fs fl)
                      (append_last l sg r s fs fl d e HL HC Hp)) s' H1).
            * destruct (proj1 (append_go_1 l sg k d e r s fs fl HL HC Hp ltac:(lia)) s' H1)
                      as (HC' & Hp' & Hlt & _).
              right. split; [exact (conj HL (conj HC' (conj Hrec (conj Hrech Hp')))) |].
              left. apply Z2Nat.inj_lt; lia.
          + right. pose proof (tick_tla s s' H2) as Ht.
            split.
            * split; [exact HL |].
              split; [refine (append_CS_only _ l s s' _ Ht HC); reflexivity |].
              split; [exact Hrec |]. split; [exact Hrech |].
              exists k, d, e, r. exact (append_pt_tick l sg k d e r s s' fs fl Ht Hp).
            * right. split; [exact H2 | rewrite (append_Mz_tick l s s' Ht); reflexivity].
Qed.

Lemma append_c_move l sg s fs fl s' :
        append_C l sg s fs fl ->
        in_code s ->
        exec_eval_step_1 s s' ->
                _pc_addr s' <> _pc_addr s.
Proof.
        intros (HL & HC & _ & _ & k & d & e & r & Hp) Hin H1.
        pose proof (append_pt_k _ _ _ _ _ _ _ _ _ Hp) as Hk.
        pose proof (append_pt_pc _ _ _ _ _ _ _ _ _ Hp) as E.
        destruct (Nat.lt_ge_cases k 64) as [H | H].
        - exact (proj2 (proj2 (proj2 (proj1 (append_go_1 l sg k d e r s fs fl HL HC Hp H) s' H1)))).
        - destruct (Nat.eq_dec k 64) as [-> | Hn].
          + destruct (proj1 (step_tla s (fun s' => RET Oappend l sg s s' fs fl)
                    (append_last l sg r s fs fl d e HL HC Hp)) s' H1) as (Hout & _).
            rewrite E. intros Hs. rewrite Hs, (append_in_log 64 ltac:(lia)) in Hout.
            discriminate Hout.
          + exfalso. apply (append_not_code s); [| exact Hin].
            rewrite E. replace k with 65%nat by lia. reflexivity.
Qed.

Lemma append_c_abi l sg s fs fl :
        append_C l sg s fs fl ->
                abi_stepcond l s.
Proof.
        intros (_ & (_ & _ & H & _) & _). exact H.
Qed.

Definition contract_append : contract Oappend :=
        {| C := append_C ;
           M := append_M ;
           c_entry := append_c_entry ;
           c_in := append_c_in ;
           c_lab := append_c_lab ;
           c_file := append_c_file ;
           c_enabled := append_c_enabled ;
           c_reset := append_c_reset ;
           c_step := append_c_step ;
           c_move := append_c_move ;
           c_abi := append_c_abi |}.
