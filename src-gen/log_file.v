(* SPDX-License-Identifier: NoAssertionLicense *)
(* GENERATED_BY_AI: CLAUDE_FABLE_5_2 OR OPUS_5_5 *)

(* The model of the file: what a write, a sync and a reset do to the bytes. *)

Require Import Stdlib.Bool.Bool.
Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Lists.List.


Require Import turtle.compat.sail.riscv.prelude_all.
Require Import turtle.compat.sail.riscv.lib.unsafe.extern.prelude_all.
Require Import turtle.demo.log.gen.log_mem.
Require Import turtle.demo.log.gen.log_if.

Module L := turtle.demo.log.tl_log_spec_tla.
Module FT := turtle.demo.log.tl_file_spec_tla.

#[local] Open Scope Z_scope.

Definition clean_e (le : FT.log_entry) : FT.log_entry :=
        FT.log_entry_update_status le FT.les_clean.

(* The entries that a reset may leave as the first one at `o`: the first
        entries at `o` up to the first clean one, made clean, or the default. *)
Fixpoint cands (l : FT.log) (o : Z) : list FT.log_entry :=
        match l with
                | nil => FT.log_entry_default o :: nil
                | le :: t =>
                        if Z.eqb o (FT.le_offset le) then
                                match FT.le_status le with
                                        | FT.les_clean => le :: nil
                                        | _ => clean_e le :: cands t o
                                        end
                        else cands t o
                end.

(* The comparisons of the goal, by cases. *)
Local Ltac zb :=
        repeat match goal with
                | |- context [Z.leb ?a ?b] => destruct (Z.leb_spec a b)
                | |- context [Z.ltb ?a ?b] => destruct (Z.ltb_spec a b)
                end;
        cbn [andb]; try reflexivity; try lia.

Lemma find_cons le t o :
        FT.log_find (le :: t) o
                = if Z.eqb o (FT.le_offset le) then le else FT.log_find t o.
Proof.
        unfold FT.log_find. cbn [find]. destruct (Z.eqb o (FT.le_offset le)); reflexivity.
Qed.

Lemma clean_e_clean le :
        FT.le_status le = FT.les_clean ->
                clean_e le = le.
Proof.
        destruct le as [o st b]. cbn. intros ->. reflexivity.
Qed.

Lemma nth_map_seq (f : nat -> Z) n i :
        (i < n)%nat ->
                nth i (map f (seq 0 n)) 0 = f i.
Proof.
        intros Hi. rewrite nth_indep with (d' := f 0%nat) by (rewrite length_map, length_seq; exact Hi).
        rewrite map_nth, seq_nth by exact Hi. reflexivity.
Qed.

(* ========================================================================== *)
(* Reset                                                                      *)
(* ========================================================================== *)

Lemma reset_all_clean l l' :
        FT.fs_op_reset l l' ->
                all_clean l'.
Proof.
        revert l'. induction l as [| le t IH]; intros l' H; cbn [FT.fs_op_reset] in H.
        - subst l'. intros le H. destruct H.
        - destruct (FT.le_status le) eqn:Es.
          + destruct H as (t' & -> & Ht).
            intros le0 [<- | Hin]; [exact Es | exact (IH t' Ht le0 Hin)].
          + destruct H as [H | (t' & -> & Ht)]; [exact (IH l' H) |].
            intros le0 [<- | Hin]; [reflexivity | exact (IH t' Ht le0 Hin)].
          + destruct H as [H | (t' & -> & Ht)]; [exact (IH l' H) |].
            intros le0 [<- | Hin]; [reflexivity | exact (IH t' Ht le0 Hin)].
Qed.

Lemma reset_id l l' :
        all_clean l ->
        FT.fs_op_reset l l' ->
                l' = l.
Proof.
        revert l'. induction l as [| le t IH]; intros l' Hc H; cbn [FT.fs_op_reset] in H.
        - exact H.
        - assert (Es : FT.le_status le = FT.les_clean) by (apply Hc; left; reflexivity).
          rewrite Es in H. destruct H as (t' & -> & Ht).
          f_equal. apply IH; [| exact Ht]. intros le0 Hin. apply Hc. right. exact Hin.
Qed.

Lemma reset_cands l l' o :
        FT.fs_op_reset l l' ->
                In (FT.log_find l' o) (cands l o).
Proof.
        revert l'. induction l as [| le t IH]; intros l' H; cbn [FT.fs_op_reset] in H.
        - subst l'. left. reflexivity.
        - cbn [cands]. destruct (FT.le_status le) eqn:Es.
          + destruct H as (t' & -> & Ht). rewrite find_cons.
            destruct (Z.eqb o (FT.le_offset le)); [left; reflexivity | exact (IH t' Ht)].
          + destruct H as [H | (t' & -> & Ht)].
            * destruct (Z.eqb o (FT.le_offset le)); [right |]; exact (IH l' H).
            * rewrite find_cons. cbn [FT.le_offset FT.log_entry_update_status].
              destruct (Z.eqb o (FT.le_offset le)); [left; reflexivity | exact (IH t' Ht)].
          + destruct H as [H | (t' & -> & Ht)].
            * destruct (Z.eqb o (FT.le_offset le)); [right |]; exact (IH l' H).
            * rewrite find_cons. cbn [FT.le_offset FT.log_entry_update_status].
              destruct (Z.eqb o (FT.le_offset le)); [left; reflexivity | exact (IH t' Ht)].
Qed.

Lemma cands_clean l o :
        fclean l o ->
                cands l o = FT.log_find l o :: nil.
Proof.
        unfold fclean. induction l as [| le t IH]; intros H.
        - reflexivity.
        - rewrite find_cons in *. cbn [cands].
          destruct (Z.eqb o (FT.le_offset le)).
          + rewrite H. reflexivity.
          + exact (IH H).
Qed.

(* A reset keeps a clean first entry. *)
Lemma reset_find_clean l l' o :
        FT.fs_op_reset l l' ->
        fclean l o ->
                FT.log_find l' o = FT.log_find l o.
Proof.
        intros H Hc. pose proof (reset_cands l l' o H) as Hi.
        rewrite (cands_clean l o Hc) in Hi. destruct Hi as [Hi | []]. symmetry. exact Hi.
Qed.

(* ========================================================================== *)
(* Write                                                                      *)
(* ========================================================================== *)

Lemma find_pwrite bytes off st l o :
        FT.log_find (FT._fs_op_pwrite_le_list bytes off st ++ l) o
                = if (Z.leb off o && Z.ltb o (off + Z.of_nat (List.length bytes)))%bool
                        then FT.Build_log_entry o st (nth (Z.to_nat (o - off)) bytes 0)
                        else FT.log_find l o.
Proof.
        revert off. induction bytes as [| h t IH]; intros off.
        - cbn [FT._fs_op_pwrite_le_list app List.length]. zb.
        - cbn [FT._fs_op_pwrite_le_list app List.length]. rewrite find_cons, IH. cbn [FT.le_offset].
          destruct (Z.eqb_spec o off) as [-> | Hne].
          + zb. rewrite Z.sub_diag. reflexivity.
          + zb. replace (Z.to_nat (o - off)) with (S (Z.to_nat (o - (off + 1)))) by lia.
            reflexivity.
Qed.

Lemma cands_pwrite bytes off st l o :
        cands (FT._fs_op_pwrite_le_list bytes off st ++ l) o
                = if (Z.leb off o && Z.ltb o (off + Z.of_nat (List.length bytes)))%bool
                        then match st with
                                | FT.les_clean => FT.Build_log_entry o st (nth (Z.to_nat (o - off)) bytes 0) :: nil
                                | _ => clean_e (FT.Build_log_entry o st (nth (Z.to_nat (o - off)) bytes 0)) :: cands l o
                                end
                        else cands l o.
Proof.
        revert off. induction bytes as [| h t IH]; intros off.
        - cbn [FT._fs_op_pwrite_le_list app List.length]. zb.
        - cbn [FT._fs_op_pwrite_le_list app List.length cands FT.le_offset FT.le_status].
          rewrite IH.
          destruct (Z.eqb_spec o off) as [-> | Hne].
          + zb. rewrite Z.sub_diag. destruct st; reflexivity.
          + zb. replace (Z.to_nat (o - off)) with (S (Z.to_nat (o - (off + 1)))) by lia.
            reflexivity.
Qed.

(* ========================================================================== *)
(* Sync                                                                       *)
(* ========================================================================== *)

Lemma find_sync l st o :
        FT.log_find (FT.log_replace_dirty_with_new_status l st) o
                = match FT.le_status (FT.log_find l o) with
                        | FT.les_dirty => FT.log_entry_update_status (FT.log_find l o) st
                        | _ => FT.log_find l o
                        end.
Proof.
        unfold FT.log_replace_dirty_with_new_status, FT.log_update.
        induction l as [| le t IH].
        - reflexivity.
        - cbn [map]. rewrite !find_cons.
          assert (Eo : FT.le_offset (match FT.le_status le with
                        | FT.les_dirty => FT.log_entry_update_status le st
                        | _ => le
                        end) = FT.le_offset le)
                by (destruct (FT.le_status le); reflexivity).
          rewrite Eo. destruct (Z.eqb o (FT.le_offset le)); [reflexivity | exact IH].
Qed.

Lemma cands_sync_undef l o :
        cands (FT.log_replace_dirty_with_new_status l FT.les_undef) o = cands l o.
Proof.
        unfold FT.log_replace_dirty_with_new_status, FT.log_update.
        induction l as [| le t IH].
        - reflexivity.
        - cbn [map cands]. destruct (FT.le_status le) eqn:Es;
                cbn [FT.le_offset FT.le_status FT.log_entry_update_status]; rewrite ?Es, IH; reflexivity.
Qed.

Lemma cands_sync_clean l o :
        FT.le_status (FT.log_find l o) <> FT.les_undef ->
                cands (FT.log_replace_dirty_with_new_status l FT.les_clean) o
                        = clean_e (FT.log_find l o) :: nil.
Proof.
        unfold FT.log_replace_dirty_with_new_status, FT.log_update.
        induction l as [| le t IH]; intros H.
        - reflexivity.
        - rewrite find_cons in *. cbn [map cands].
          destruct (FT.le_status le) eqn:Es;
                cbn [FT.le_offset FT.le_status FT.log_entry_update_status]; rewrite ?Es;
                destruct (Z.eqb o (FT.le_offset le)); try exact (IH H).
          + rewrite (clean_e_clean le Es). reflexivity.
          + reflexivity.
          + rewrite Es in H. contradiction.
Qed.

Lemma all_clean_sync l st :
        all_clean l ->
                FT.log_replace_dirty_with_new_status l st = l.
Proof.
        unfold FT.log_replace_dirty_with_new_status, FT.log_update.
        induction l as [| le t IH]; intros H.
        - reflexivity.
        - cbn [map]. rewrite (H le (or_introl eq_refl)). rewrite IH; [reflexivity |].
          intros le0 Hin. apply H. right. exact Hin.
Qed.

(* ========================================================================== *)
(* Read                                                                       *)
(* ========================================================================== *)

Lemma find_count_nth l o r i :
        0 <= r ->
        (i < Z.to_nat r)%nat ->
                nth i (FT.log_find_count l o r) 0 = fbyte l (o + Z.of_nat i).
Proof.
        intros _ Hi. unfold FT.log_find_count. cbv zeta.
        rewrite nth_map_seq by exact Hi. reflexivity.
Qed.

Lemma find_count_length l o r :
        List.length (FT.log_find_count l o r) = Z.to_nat r.
Proof.
        unfold FT.log_find_count. cbv zeta. rewrite length_map, length_seq. reflexivity.
Qed.

(* ========================================================================== *)
(* The bytes of the log of the spec                                           *)
(* ========================================================================== *)

(* The bytes `[off, off + r)` of the log, as `log_op_read` reads them. *)
Lemma lbyte_read sg off r :
        0 <= off ->
        0 <= r ->
        off + r <= L.log_nxt sg ->
                rev (firstn (Z.to_nat r) (skipn (Z.to_nat (L.log_nxt sg - off - r)) (L.st_log sg)))
                        = map (fun i => lbyte sg (off + Z.of_nat i)) (seq 0 (Z.to_nat r)).
Proof.
        intros Ho Hr Hn. unfold lbyte. unfold L.log_nxt in *.
        apply nth_ext with (d := 0) (d' := 0).
        - rewrite length_rev, length_firstn, length_skipn, length_map, length_seq. lia.
        - intros i Hi. rewrite length_rev, length_firstn, length_skipn in Hi.
          rewrite nth_map_seq by lia. cbv beta.
          rewrite rev_nth by (rewrite length_firstn, length_skipn; lia).
          rewrite length_firstn, length_skipn, nth_firstn.
          match goal with |- context [Nat.ltb ?a ?b] => destruct (Nat.ltb_spec a b) end; [| lia].
          rewrite nth_skipn. f_equal. lia.
Qed.

(* An append: the bytes below `nxt` stay, the new ones follow. *)
Lemma lbyte_append_lt sg sg' bytes o :
        L.st_log sg' = (rev bytes ++ L.st_log sg)%list ->
        0 <= o ->
        o < L.log_nxt sg + Z.of_nat (List.length bytes) ->
                lbyte sg' o
                        = if Z.ltb o (L.log_nxt sg) then lbyte sg o
                          else nth (Z.to_nat (o - L.log_nxt sg)) bytes 0.
Proof.
        intros H Ho Hn. unfold lbyte. unfold L.log_nxt in *. rewrite H, length_app, length_rev.
        destruct (Z.ltb_spec o (Z.of_nat (List.length (L.st_log sg)))).
        - rewrite app_nth2 by (rewrite length_rev; lia). rewrite length_rev. f_equal. lia.
        - rewrite app_nth1 by (rewrite length_rev; lia). rewrite rev_nth by lia. f_equal. lia.
Qed.

Lemma nxt_append sg sg' bytes :
        L.st_log sg' = (rev bytes ++ L.st_log sg)%list ->
                L.log_nxt sg' = L.log_nxt sg + Z.of_nat (List.length bytes).
Proof.
        intros H. unfold L.log_nxt. rewrite H, length_app, length_rev. lia.
Qed.

(* A reset back to `hi`: the bytes below `hi` stay. *)
Lemma lbyte_skip sg sg' hi o :
        0 <= hi <= L.log_nxt sg ->
        L.st_log sg' = skipn (Z.to_nat (L.log_nxt sg - hi)) (L.st_log sg) ->
        0 <= o < hi ->
                lbyte sg' o = lbyte sg o.
Proof.
        intros Hh Hs Ho. unfold lbyte. unfold L.log_nxt in *. rewrite Hs.
        rewrite length_skipn, nth_skipn. f_equal. lia.
Qed.

Lemma nxt_skip sg sg' hi :
        0 <= hi <= L.log_nxt sg ->
        L.st_log sg' = skipn (Z.to_nat (L.log_nxt sg - hi)) (L.st_log sg) ->
                L.log_nxt sg' = hi.
Proof.
        intros Hh Hs. unfold L.log_nxt in *. rewrite Hs, length_skipn. lia.
Qed.

(* ========================================================================== *)
(* What a reset recovers                                                      *)
(* ========================================================================== *)

Lemma reset_fbyte l l' o :
        FT.fs_op_reset l l' ->
        fclean l o ->
                fbyte l' o = fbyte l o.
Proof.
        intros H Hc. unfold fbyte. rewrite (reset_find_clean l l' o H Hc). reflexivity.
Qed.

Lemma reset_fclean l l' o :
        FT.fs_op_reset l l' ->
        fclean l o ->
                fclean l' o.
Proof.
        intros H Hc. unfold fclean in *. rewrite (reset_find_clean l l' o H Hc). exact Hc.
Qed.

Lemma reset_fword l l' a :
        FT.fs_op_reset l l' ->
        (forall i, 0 <= i < 4 -> fclean l (a + i)) ->
                fword l' a = fword l a.
Proof.
        intros H Hc. unfold fword.
        assert (H0 := Hc 0 ltac:(lia)). rewrite Z.add_0_r in H0.
        rewrite (reset_fbyte l l' a H H0), (reset_fbyte l l' (a + 1) H (Hc 1 ltac:(lia))),
                (reset_fbyte l l' (a + 2) H (Hc 2 ltac:(lia))),
                (reset_fbyte l l' (a + 3) H (Hc 3 ltac:(lia))).
        reflexivity.
Qed.

(* `fmarks` and `fring` read only first entries that are clean: a reset keeps
        them. *)
Lemma reset_fmarks l l' lo hi :
        FT.fs_op_reset l l' ->
        fmarks l lo hi ->
                fmarks l' lo hi.
Proof.
        unfold fmarks. cbv zeta. intros H (Hs & H0 & Hb & Hlo & Hhi).
        rewrite (reset_fbyte l l' 0 H H0).
        split; [exact Hs |]. split; [exact (reset_fclean l l' 0 H H0) |].
        split; [| split].
        - intros i Hi. destruct (Hb i Hi) as (Hc & Hr).
          split; [exact (reset_fclean l l' _ H Hc) |].
          rewrite (reset_fbyte l l' _ H Hc). exact Hr.
        - rewrite (reset_fword l l' _ H); [exact Hlo |].
          intros i Hi. exact (proj1 (Hb i ltac:(lia))).
        - rewrite (reset_fword l l' _ H); [exact Hhi |].
          intros i Hi. replace (12 + 8 * fbyte l 0 + i) with (8 + 8 * fbyte l 0 + (4 + i)) by lia.
          exact (proj1 (Hb (4 + i) ltac:(lia))).
Qed.

Lemma reset_fring l l' sg lo hi :
        FT.fs_op_reset l l' ->
        fring l sg lo hi ->
                fring l' sg lo hi.
Proof.
        intros H Hf o Ho. destruct (Hf o Ho) as (Hc & Hb).
        split; [exact (reset_fclean l l' _ H Hc) |].
        rewrite (reset_fbyte l l' _ H Hc). exact Hb.
Qed.

(* Outside a call, a reset recovers the durable marks. *)
Lemma G_rec s fs fl sg :
        G s fs fl sg ->
                rec_ok fl sg.
Proof.
        unfold G. intros (_ & Hg). destruct (L.st_setup sg) as [[|] |].
        - destruct Hg as (_ & _ & _ & _ & _ & _ & _ & Hm & Hr & _).
          intros l' H. exists (L.st_dur_lo sg), (L.st_dur_hi sg).
          split; [exact (reset_fmarks _ _ _ _ H Hm) |].
          split; [exact (reset_fring _ _ _ _ _ H Hr) |].
          left. split; reflexivity.
        - destruct Hg as (_ & Hr). exact Hr.
        - destruct Hg as (_ & _ & _ & _ & _ & _ & Hm & Hr & _).
          intros l' H. exists (L.st_dur_lo sg), (L.st_dur_hi sg).
          split; [exact (reset_fmarks _ _ _ _ H Hm) |].
          split; [exact (reset_fring _ _ _ _ _ H Hr) |].
          left. split; reflexivity.
Qed.

(* `rec_ok` does not depend on the label or the result; the internal state
        of a call allows more unless a flush was in progress. *)
Lemma rec_hid_if x fl sg :
        (L.st_setup sg = Some false
                \/ L._st_internal sg <> Some (op_name Oflush)
                \/ x = Oflush) ->
        rec_ok fl sg ->
                rec_ok fl (hid x sg).
Proof.
        intros Hx H l' Hr. destruct (H l' Hr) as (lo & hi & Hm & Hf & Hc).
        exists lo, hi. split; [exact Hm |]. split; [exact Hf |].
        destruct Hc as [Hc | (Hs & Hlo & Hhi)]; [left; exact Hc | right].
        split; [| split; [exact Hlo | exact Hhi]].
        cbn [hid L.st_setup L._st_internal].
        destruct Hx as [Hx | [Hx | ->]].
        - left. exact Hx.
        - destruct Hs as [Hs | Hs]; [left; exact Hs | exfalso; exact (Hx Hs)].
        - right. reflexivity.
Qed.

(* Outside a call, a reset in a call recovers the durable marks. *)
Lemma G_rec_hid x s fs fl sg :
        G s fs fl sg ->
                rec_ok fl (hid x sg).
Proof.
        intros Hg. pose proof (G_rec s fs fl sg Hg) as Hr.
        destruct Hg as (_ & Hg). destruct (L.st_setup sg) as [[|] |] eqn:Es.
        - destruct Hg as (_ & _ & _ & _ & _ & _ & _ & Hm & Hf & _).
          intros l' H. exists (L.st_dur_lo sg), (L.st_dur_hi sg).
          split; [exact (reset_fmarks _ _ _ _ H Hm) |].
          split; [exact (reset_fring _ _ _ _ _ H Hf) |].
          left. split; reflexivity.
        - apply rec_hid_if; [left; exact Es | exact Hr].
        - destruct Hg as (_ & _ & _ & _ & _ & _ & Hm & Hf & _).
          intros l' H. exists (L.st_dur_lo sg), (L.st_dur_hi sg).
          split; [exact (reset_fmarks _ _ _ _ H Hm) |].
          split; [exact (reset_fring _ _ _ _ _ H Hf) |].
          left. split; reflexivity.
Qed.
