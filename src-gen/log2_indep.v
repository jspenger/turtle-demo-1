(* SPDX-License-Identifier: NoAssertionLicense *)
(* GENERATED_BY_AI: CLAUDE_FABLE_5_2 OR OPUS_5_5 *)

(* thm_2: libc and main do not depend on the states hidden by `rm`. *)

Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Strings.String.

Require Import turtle.tla.TLA.
Require Import turtle.gen.a_proof.
Require Import turtle.gen.l_proof.
Require Import turtle.compat.sail.riscv.prelude_all.
Require Import turtle.compat.sail.riscv.lib.unsafe.extern.prelude_all.
Require Import turtle.compat.sail.riscv.lib.unsafe.libc.prelude_all.
Require Import turtle.demo.log.exec_reset.
Require Import turtle.demo.log.conf_default.
Require Import turtle.demo.log.tl_log_impl.
Require Import turtle.demo.log.thm_def.
Require Import turtle.demo.log.thm_2_def.

#[local] Open Scope tla_scope.

(* ========================================================================== *)
(* Addresses                                                                  *)
(* ========================================================================== *)

(* Shown by `rm`, and not at a label of tl_log. *)
Definition D0 (s : state) : Prop :=
        pc_internal e_static s = false /\ at_label e_static s = false.

Lemma sizes :
        (_section_size (tl_log_setup_sec e_static) = 220
        /\ _section_size (tl_log_append_sec e_static) = 260
        /\ _section_size (tl_log_read_sec e_static) = 96
        /\ _section_size (tl_log_truncate_prefix_sec e_static) = 56
        /\ _section_size (tl_log_flush_sec e_static) = 232
        /\ _section_size (tl_log_stat_sec e_static) = 84)%Z.
Proof.
        vm_compute. repeat split.
Qed.

Lemma d0_pc s :
        (_pc_addr s < 0x11000 \/ 0x14300 < _pc_addr s)%Z ->
                D0 s.
Proof.
        intros H. destruct sizes as (S1 & S2 & S3 & S4 & S5 & S6).
        unfold D0, pc_internal, at_label, addr_in_log_sec, addr_in_sec.
        rewrite S1, S2, S3, S4, S5, S6.
        change (e_static "tl_log_setup"%string) with 0x11000%Z.
        change (e_static "tl_log_append"%string) with 0x11400%Z.
        change (e_static "tl_log_read"%string) with 0x11800%Z.
        change (e_static "tl_log_truncate_prefix"%string) with 0x11c00%Z.
        change (e_static "tl_log_flush"%string) with 0x12000%Z.
        change (e_static "tl_log_stat"%string) with 0x12400%Z.
        change (e_static "tl_file_setup"%string) with 0x14000%Z.
        change (e_static "tl_file_pread"%string) with 0x14100%Z.
        change (e_static "tl_file_pwrite"%string) with 0x14200%Z.
        change (e_static "tl_file_fdatasync"%string) with 0x14300%Z.
        split.
        - apply not_true_iff_false. intros Hp. apply andb_true_iff in Hp. destruct Hp as (Hp & _).
          rewrite !orb_true_iff, !andb_true_iff, !Z.leb_le, !Z.ltb_lt, !Z.eqb_eq in Hp. lia.
        - apply not_true_iff_false. intros Hp.
          rewrite !orb_true_iff, !Z.eqb_eq in Hp. lia.
Qed.

Lemma e_linked_vals :
        (e_linked "printf"%string = 0x15000
        /\ e_linked "exit"%string = 0x15100
        /\ e_linked "getrandom"%string = 0x15200
        /\ e_linked "main"%string = 0x10000)%Z.
Proof.
        split; [reflexivity | split; [reflexivity | split; reflexivity]].
Qed.

Lemma main_size :
        _section_size (main_sec e_linked) = 252%Z.
Proof.
        reflexivity.
Qed.

(* ========================================================================== *)
(* Stuttering                                                                 *)
(* ========================================================================== *)

(* A step of the one that changes is a step of the other, both equivalent to
        a third. *)
Lemma stutter_step {State : Type} (b c o : behavior State) :
        util_stuttering_equivalent b o -> util_stuttering_equivalent c o ->
        forall n, c (S n) <> c n -> exists j, c n = b j /\ c (S n) = b (S j).
Proof.
        intros (f & g & Hfm & Hgm & Hfs & Hgs & Hb) (f' & g' & Hfm' & Hgm' & Hfs' & Hgs' & Hc) n Hne.
        destruct (util_monotone_surjective_cross f' Hfm' Hfs' n) as [k [Hk Hk1]].
        assert (Hg : g' (S k) = S (g' k)).
        { destruct (util_monotone_surjective_step g' Hgm' Hgs' k) as [H | H]; [| exact H].
          exfalso. apply Hne. rewrite <- Hk1, <- Hk, Hc, Hc, H. reflexivity. }
        destruct (util_monotone_surjective_cross g Hgm Hgs (g' k)) as [i [Hi Hi1]].
        assert (Hf : f (S i) = S (f i)).
        { destruct (util_monotone_surjective_step f Hfm Hfs i) as [H | H]; [| exact H].
          exfalso. apply Hne. rewrite <- Hk1, <- Hk, Hc, Hc, Hg, <- Hi1, <- Hi, <- Hb, <- Hb, H. reflexivity. }
        exists (f i). split.
        - rewrite Hb, Hi, <- Hc, Hk. reflexivity.
        - rewrite <- Hf, Hb, Hi1, <- Hg, <- Hc, Hk1. reflexivity.
Qed.

(* From any point of the one, a point of the other: the states of the other
        from there are states of the one from here, and a step of the other
        from there that changes is a step of the one from here. *)
Lemma stutter_tail {State : Type} (b c o : behavior State) :
        util_stuttering_equivalent b o -> util_stuttering_equivalent c o ->
        forall k, exists k',
                (forall i, exists j, b (k' + i) = c (k + j))
                /\ (forall m, k' <= m -> b (S m) <> b m ->
                        exists j, k <= j /\ c j = b m /\ c (S j) = b (S m)).
Proof.
        intros (f & g & Hfm & Hgm & Hfs & Hgs & Hb) (f' & g' & Hfm' & Hgm' & Hfs' & Hgs' & Hc) k.
        destruct (Hfs' k) as [n0 Hn0].
        destruct (util_monotone_surjective_cross g Hgm Hgs (g' n0)) as [n1 [Hn1 Hn1']].
        exists (f n1). split.
        - intros i. destruct (Hfs (f n1 + i)) as [n Hn].
          destruct (Nat.le_gt_cases n1 n) as [Hle | Hgt].
          + destruct (Hgs' (g n)) as [n' Hn'].
            destruct (Nat.le_gt_cases n0 n') as [Hle' | Hgt'].
            * exists (f' n' - k).
              replace (k + (f' n' - k)) with (f' n') by (pose proof (util_monotone_le f' Hfm' n0 n' Hle'); lia).
              rewrite <- Hn, Hb, Hc, Hn'. reflexivity.
            * exists 0. rewrite Nat.add_0_r.
              assert (Eg : g n = g n1).
              { pose proof (util_monotone_le g' Hgm' n' n0 ltac:(lia)). pose proof (util_monotone_le g Hgm n1 n Hle). lia. }
              rewrite <- Hn, Hb, Eg, Hn1, <- Hc, Hn0. reflexivity.
          + exists 0. rewrite Nat.add_0_r.
            assert (Ef : f n1 + i = f n1) by (pose proof (util_monotone_le f Hfm n n1 ltac:(lia)); lia).
            rewrite Ef, Hb, Hn1, <- Hc, Hn0. reflexivity.
        - intros m Hm Hne.
          destruct (util_monotone_surjective_cross f Hfm Hfs m) as [i [Hi Hi']].
          assert (Hgi : g (S i) = S (g i)).
          { destruct (util_monotone_surjective_step g Hgm Hgs i) as [Eg | Eg]; [| exact Eg].
            exfalso. apply Hne. rewrite <- Hi', <- Hi, Hb, Hb, Eg. reflexivity. }
          assert (Hin1 : n1 <= i).
          { destruct (Nat.le_gt_cases n1 i) as [H | H]; [exact H |].
            exfalso. pose proof (util_monotone_le f Hfm (S i) n1 H). lia. }
          destruct (util_monotone_surjective_cross g' Hgm' Hgs' (g i)) as [n2 [Hn2 Hn2']].
          assert (Hfn2 : f' (S n2) = S (f' n2)).
          { destruct (util_monotone_surjective_step f' Hfm' Hfs' n2) as [Ef | Ef]; [| exact Ef].
            exfalso. apply Hne.
            rewrite <- Hi', <- Hi, Hb, Hb, Hgi, <- Hn2', <- Hn2, <- Hc, <- Hc, Ef. reflexivity. }
          assert (Hn02 : n0 <= n2).
          { destruct (Nat.le_gt_cases n0 n2) as [H | H]; [exact H |].
            exfalso. pose proof (util_monotone_le g' Hgm' (S n2) n0 H). pose proof (util_monotone_le g Hgm n1 i Hin1). lia. }
          exists (f' n2). split; [| split].
          + rewrite <- Hn0. exact (util_monotone_le f' Hfm' n0 n2 Hn02).
          + rewrite Hc, Hn2, <- Hi, Hb. reflexivity.
          + rewrite <- Hfn2, Hc, Hn2', <- Hgi, <- Hi', Hb. reflexivity.
Qed.

(* Every state of the one is a state of the other. *)
Lemma stutter_point {State : Type} (b c o : behavior State) :
        util_stuttering_equivalent b o -> util_stuttering_equivalent c o ->
        forall k, exists j, b j = c k.
Proof.
        intros (f & g & Hfm & Hgm & Hfs & Hgs & Hb) (f' & g' & Hfm' & Hgm' & Hfs' & Hgs' & Hc) k.
        destruct (Hfs' k) as [n Hn]. destruct (Hgs (g' n)) as [m Hm].
        exists (f m). rewrite Hb, Hm, <- Hc, Hn. reflexivity.
Qed.

(* ========================================================================== *)
(* Weak fairness, at an index                                                 *)
(* ========================================================================== *)

Lemma wf_elim {St V : Type} (b : behavior St) (A : St -> St -> Prop) (v : St -> V) :
        (\wf (\lift2 A) \sub v) b ->
        forall k,
        (forall j, exists s', A (b (k + j)) s' /\ v (b (k + j)) <> v s') ->
                exists m,
                A (b (k + m)) (b (S (k + m)))
                /\ v (b (k + m)) <> v (b (S (k + m))).
Proof.
        intros H k Hen. specialize (H k). unfold Implication in H.
        destruct H as (m & HA & Hne).
        - intros j. destruct (Hen j) as (s' & Ha & Hv).
          exists (fun n => match n with O => b (k + j) | S _ => s' end).
          unfold NonStutter, And, Not, Unchanged, Lift2, util_suffix.
          rewrite Nat.add_0_r. split; [reflexivity |]. split; assumption.
        - exists m. unfold Lift2, util_suffix in HA.
          unfold Not, Unchanged, Lift2, util_suffix in Hne.
          rewrite Nat.add_0_r, Nat.add_1_r, Nat.add_succ_r in HA, Hne.
          exact (conj HA Hne).
Qed.

Lemma wf_intro {St V : Type} (b : behavior St) (A : St -> St -> Prop) (v : St -> V) :
        (forall k,
                (forall j, exists s', A (b (k + j)) s' /\ v (b (k + j)) <> v s') ->
                        exists m,
                        A (b (k + m)) (b (S (k + m)))
                        /\ v (b (k + m)) <> v (b (S (k + m)))) ->
                (\wf (\lift2 A) \sub v) b.
Proof.
        intros H k Hen.
        destruct (H k) as (m & HA & Hne).
        - intros j. destruct (Hen j) as (beh' & H0 & (HA & Hne)).
          exists (beh' 1).
          unfold Lift2 in HA. unfold Not, Unchanged, Lift2 in Hne.
          rewrite H0 in HA, Hne. unfold util_suffix in HA, Hne.
          rewrite Nat.add_0_r in HA, Hne. exact (conj HA Hne).
        - exists m. split.
          + unfold Lift2, util_suffix.
            rewrite Nat.add_0_r, Nat.add_1_r, Nat.add_succ_r. exact HA.
          + unfold Not, Unchanged, Lift2, util_suffix.
            rewrite Nat.add_0_r, Nat.add_1_r, Nat.add_succ_r. exact Hne.
Qed.

(* ========================================================================== *)
(* What `rm` shows                                                            *)
(* ========================================================================== *)

Lemma rm_snd s :
        snd (rm e_static s) = snd s.
Proof.
        unfold rm. destruct (pc_internal e_static (fst s)); reflexivity.
Qed.

Lemma rm_eq_snd s t :
        rm e_static s = rm e_static t -> snd s = snd t.
Proof.
        intros H. rewrite <- (rm_snd s), <- (rm_snd t), H. reflexivity.
Qed.

Lemma rm_eq_shown (s t : state * bool) :
        rm e_static s = rm e_static t ->
        pc_internal e_static (fst t) = false ->
                s = t.
Proof.
        destruct s as (s1 & b1), t as (t1 & b2). unfold rm. cbn [fst snd].
        intros H Ht. rewrite Ht in H.
        destruct (pc_internal e_static s1); cbn in H; [discriminate H |].
        injection H as E1 E2. subst. reflexivity.
Qed.

(* ========================================================================== *)
(* Witnesses of `exec_reset`                                                  *)
(* ========================================================================== *)

(* `w` follows `sigma` from `k` up to the next reset. *)
Definition wit_at (sigma : behavior (state * bool)) (k : nat) (w : behavior state) : Prop :=
        forall i,
        (forall j, 0 < j <= i -> snd (sigma (k + j)) = false) ->
                w i = fst (sigma (k + i)).

Lemma wit_start (F : property state) (sigma : behavior (state * bool)) k :
        exec_reset F sigma ->
        (k = 0 \/ snd (sigma k) = true) ->
                exists w, F w /\ wit_at sigma k w.
Proof.
        intros (_ & H0 & Hr) [-> | Hk].
        - destruct H0 as (w & Hw & Ha). exists w. split; [exact Hw | exact Ha].
        - assert (Hk' : Lift1 (fun s : state * bool => snd s = true) (util_suffix sigma k)).
          { unfold Lift1, util_suffix. rewrite Nat.add_0_r. exact Hk. }
          destruct (Hr k Hk') as (w & Hw & Ha). exists w. split; [exact Hw | exact Ha].
Qed.

(* The last start (0 or a reset) at or before `j`. *)
Lemma last_start (sigma : behavior (state * bool)) j :
        exists k, k <= j /\ (k = 0 \/ snd (sigma k) = true)
                /\ forall i, k < i <= j -> snd (sigma i) = false.
Proof.
        induction j as [| j (k & Hk & Hs & Hf)].
        - exists 0. split; [lia |]. split; [left; reflexivity |]. intros i Hi. exfalso. lia.
        - destruct (snd (sigma (S j))) eqn:Ej.
          + exists (S j). split; [lia |]. split; [right; exact Ej |]. intros i Hi. exfalso. lia.
          + exists k. split; [lia |]. split; [exact Hs |]. intros i Hi.
            destruct (Nat.eq_dec i (S j)) as [-> | Hne]; [exact Ej | apply Hf; lia].
Qed.

(* Every state of `sigma` is a state of a witness, and so is the next one if
        it is not a reset. *)
Lemma wit_pos (F : property state) (sigma : behavior (state * bool)) j :
        exec_reset F sigma ->
                exists w m, F w
                /\ w m = fst (sigma j)
                /\ (snd (sigma (S j)) = false -> w (S m) = fst (sigma (S j))).
Proof.
        intros HF. destruct (last_start sigma j) as (k & Hk & Hs & Hf).
        destruct (wit_start F sigma k HF Hs) as (w & Hw & Ha).
        exists w, (j - k). split; [exact Hw |]. split.
        - pose proof (Ha (j - k)) as H. replace (k + (j - k)) with j in H by lia.
          apply H. intros i Hi. apply Hf. lia.
        - intros Hj. pose proof (Ha (S (j - k))) as H. replace (k + S (j - k)) with (S j) in H by lia.
          apply H. intros i Hi.
          destruct (Nat.eq_dec (k + i) (S j)) as [Ei | Ei]; [rewrite Ei; exact Hj | apply Hf; lia].
Qed.

(* The first reset after `k'`. *)
Lemma first_reset (sigma' : behavior (state * bool)) k' n :
        forall r, r <= n -> k' < r -> snd (sigma' r) = true ->
                exists r0, k' < r0 /\ snd (sigma' r0) = true
                /\ forall i, k' < i < r0 -> snd (sigma' i) = false.
Proof.
        induction n as [| n IH]; intros r Hr Hk Ht; [exfalso; lia |].
        destruct (excluded_middle (exists i, k' < i < r /\ snd (sigma' i) = true)) as [(i & Hi & Hti) | Hno].
        - apply (IH i); [lia | lia | exact Hti].
        - exists r. split; [exact Hk |]. split; [exact Ht |].
          intros i Hi. destruct (snd (sigma' i)) eqn:Ei; [| reflexivity].
          exfalso. apply Hno. exists i. split; [exact Hi | exact Ei].
Qed.

(* ========================================================================== *)
(* A segment of the other behaviour                                           *)
(* ========================================================================== *)

(* What a behaviour `b` built for a segment of `sigma'` has: each step is a
        stutter, from outside D0, or a step of a witness; each suffix contains
        the suffix of a witness; the first state is that of a witness, if
        shown. *)
Definition seg_ok (F : property state) (b : behavior state) : Prop :=
        (forall i,
                b (S i) = b i
                \/ ~ D0 (b i)
                \/ exists w m, F w /\ w m = b i /\ w (S m) = b (S i))
        /\ (forall m, exists w p, F w
                /\ (forall i, exists j,
                        pc_internal e_static (b (m + j)) = false -> w (p + i) = b (m + j))
                /\ (forall n, D0 (w (p + n)) -> w (S (p + n)) <> w (p + n) ->
                        exists j, m <= j /\ b j = w (p + n) /\ b (S j) = w (S (p + n))))
        /\ (exists w, F w /\ (pc_internal e_static (w 0) = false -> w 0 = b 0)).

(* E: a step of `sigma` from D0 ends in a shown state. *)
Lemma e_next (sigma : behavior (state * bool)) (HE : E e_static sigma) j :
        D0 (fst (sigma j)) ->
                pc_internal e_static (fst (sigma (S j))) = false.
Proof.
        intros (Hv & Hl).
        destruct (pc_internal e_static (fst (sigma (S j)))) eqn:Ei; [| reflexivity].
        pose proof (HE j) as H. unfold Lift2, util_suffix in H.
        rewrite Nat.add_0_r, Nat.add_1_r in H. destruct H as (Ha & _).
        rewrite (Ha Hv Ei) in Hl. discriminate Hl.
Qed.

Lemma step_w
                (F : property state) (sigma sigma' : behavior (state * bool))
                (tau : behavior (option state * bool)) (HE : E e_static sigma)
                (Hs : util_stuttering_equivalent (fun n => rm e_static (sigma n)) tau)
                (Hs' : util_stuttering_equivalent (fun n => rm e_static (sigma' n)) tau)
                (HF : exec_reset F sigma) i :
        snd (sigma' (S i)) = false ->
                fst (sigma' (S i)) = fst (sigma' i)
                \/ ~ D0 (fst (sigma' i))
                \/ exists w m, F w /\ w m = fst (sigma' i) /\ w (S m) = fst (sigma' (S i)).
Proof.
        intros Hb.
        destruct (excluded_middle (D0 (fst (sigma' i)))) as [Hd | Hd]; [| right; left; exact Hd].
        destruct (excluded_middle (rm e_static (sigma' (S i)) = rm e_static (sigma' i))) as [Heq | Hne].
        - left. rewrite (rm_eq_shown _ _ Heq (proj1 Hd)). reflexivity.
        - right; right.
          destruct (stutter_step _ _ _ Hs Hs' i Hne) as (j & Hj & Hj'). cbv beta in Hj, Hj'.
          assert (E1 : sigma j = sigma' i) by exact (rm_eq_shown _ _ (eq_sym Hj) (proj1 Hd)).
          assert (Hd' : D0 (fst (sigma j))) by (rewrite E1; exact Hd).
          assert (E2 : sigma' (S i) = sigma (S j)) by exact (rm_eq_shown _ _ Hj' (e_next sigma HE j Hd')).
          assert (Hb' : snd (sigma (S j)) = false) by (rewrite <- E2; exact Hb).
          destruct (wit_pos F sigma j HF) as (w & m & Hw & Hm & Hm').
          exists w, m. split; [exact Hw |]. split.
          + rewrite Hm, E1. reflexivity.
          + rewrite (Hm' Hb'), E2. reflexivity.
Qed.

(* A shown state of `sigma'` is a state of a witness. *)
Lemma junction
                (F : property state) (sigma sigma' : behavior (state * bool))
                (tau : behavior (option state * bool))
                (Hs : util_stuttering_equivalent (fun n => rm e_static (sigma n)) tau)
                (Hs' : util_stuttering_equivalent (fun n => rm e_static (sigma' n)) tau)
                (HF : exec_reset F sigma) i :
        exists w q, F w /\ (pc_internal e_static (fst (sigma' i)) = false -> w q = fst (sigma' i)).
Proof.
        destruct (stutter_point _ _ _ Hs Hs' i) as (j & Hj). cbv beta in Hj.
        destruct (wit_pos F sigma j HF) as (w & m & Hw & Hm & _).
        exists w, m. split; [exact Hw |]. intros Hv.
        rewrite Hm, (rm_eq_shown _ _ Hj Hv). reflexivity.
Qed.

Lemma start_fact
                (F : property state) (sigma sigma' : behavior (state * bool))
                (tau : behavior (option state * bool))
                (Hs : util_stuttering_equivalent (fun n => rm e_static (sigma n)) tau)
                (Hs' : util_stuttering_equivalent (fun n => rm e_static (sigma' n)) tau)
                (HF : exec_reset F sigma) k' :
        (k' = 0 \/ snd (sigma' k') = true) ->
                exists w, F w /\ (pc_internal e_static (w 0) = false -> w 0 = fst (sigma' k')).
Proof.
        intros Hk.
        assert (Hj : exists j, rm e_static (sigma j) = rm e_static (sigma' k')
                /\ (j = 0 \/ snd (sigma j) = true)).
        { destruct Hk as [-> | Hk].
          - exists 0. split; [| left; reflexivity].
            pose proof (stuttering_equivalent_head _ _ Hs) as E1.
            pose proof (stuttering_equivalent_head _ _ Hs') as E2.
            cbv beta in E1, E2. rewrite E1, E2. reflexivity.
          - destruct (stutter_point _ _ _ Hs Hs' k') as (j & Hj). cbv beta in Hj.
            exists j. split; [exact Hj |]. right. rewrite (rm_eq_snd _ _ Hj). exact Hk. }
        destruct Hj as (j & Hj & Hst).
        destruct (wit_start F sigma j HF Hst) as (w & Hw & Ha).
        assert (H0 : w 0 = fst (sigma (j + 0))) by (apply Ha; intros l Hl; exfalso; lia).
        rewrite Nat.add_0_r in H0.
        exists w. split; [exact Hw |]. intros Hv. rewrite H0 in Hv |- *.
        rewrite (rm_eq_shown _ _ (eq_sym Hj) Hv). reflexivity.
Qed.

(* A segment that ends with a reset at `r'`: `sigma'` up to `r'`, then the
        rest of a witness. *)
Lemma seg_fin
                (F : property state) (sigma sigma' : behavior (state * bool))
                (tau : behavior (option state * bool)) (HE : E e_static sigma)
                (Hs : util_stuttering_equivalent (fun n => rm e_static (sigma n)) tau)
                (Hs' : util_stuttering_equivalent (fun n => rm e_static (sigma' n)) tau)
                (HF : exec_reset F sigma) k' r' :
        (k' = 0 \/ snd (sigma' k') = true) ->
        k' < r' ->
        snd (sigma' r') = true ->
        (forall i, k' < i < r' -> snd (sigma' i) = false) ->
                exists b, wit_at sigma' k' b /\ seg_ok F b.
Proof.
        intros Hk Hr Ht Hm.
        destruct (junction F sigma sigma' tau Hs Hs' HF (r' - 1)) as (wt & q & Hwt & Hq).
        destruct (start_fact F sigma sigma' tau Hs Hs' HF k' Hk) as (w0 & Hw0 & H0).
        pose (b := fun i => if Nat.ltb i (r' - k') then fst (sigma' (k' + i))
                else wt (S q + (i - (r' - k')))).
        assert (Hlt : forall i, i < r' - k' -> b i = fst (sigma' (k' + i))).
        { intros i Hi. unfold b. rewrite (proj2 (Nat.ltb_lt i (r' - k')) Hi). reflexivity. }
        assert (Hge : forall i, r' - k' <= i -> b i = wt (S q + (i - (r' - k')))).
        { intros i Hi. unfold b. rewrite (proj2 (Nat.ltb_ge i (r' - k')) Hi). reflexivity. }
        exists b. split; [| split; [| split]].
        - intros i Hf. destruct (Nat.lt_ge_cases i (r' - k')) as [Hi | Hi]; [exact (Hlt i Hi) |].
          exfalso. pose proof (Hf (r' - k') ltac:(lia)) as H.
          replace (k' + (r' - k')) with r' in H by lia. rewrite Ht in H. discriminate H.
        - intros i. destruct (Nat.lt_ge_cases (S i) (r' - k')) as [Hi | Hi].
          + rewrite (Hlt i ltac:(lia)), (Hlt (S i) Hi), Nat.add_succ_r.
            apply (step_w F sigma sigma' tau HE Hs Hs' HF). apply Hm. lia.
          + destruct (Nat.eq_dec (S i) (r' - k')) as [Ei | Ei].
            * rewrite (Hge (S i) Hi), (Hlt i ltac:(lia)).
              replace (S i - (r' - k')) with 0 by lia. rewrite Nat.add_0_r.
              destruct (excluded_middle (D0 (fst (sigma' (k' + i))))) as [Hd | Hd]; [| right; left; exact Hd].
              right; right. exists wt, q. split; [exact Hwt |]. split; [| reflexivity].
              replace (k' + i) with (r' - 1) in Hd |- * by lia. exact (Hq (proj1 Hd)).
            * rewrite (Hge (S i) Hi), (Hge i ltac:(lia)).
              right; right. exists wt, (S q + (i - (r' - k'))). split; [exact Hwt |]. split; [reflexivity |].
              f_equal. lia.
        - intros m. exists wt, (S q + (Nat.max m (r' - k') - (r' - k'))). split; [exact Hwt |]. split.
          + intros i. exists (Nat.max m (r' - k') - m + i). intros _.
            rewrite Hge by lia. f_equal. lia.
          + intros n _ _. exists (Nat.max m (r' - k') + n). split; [lia |]. split.
            * rewrite Hge by lia. f_equal. lia.
            * rewrite Hge by lia. f_equal. lia.
        - exists w0. split; [exact Hw0 |]. rewrite (Hlt 0 ltac:(lia)), Nat.add_0_r. exact H0.
Qed.

(* A segment without a further reset: `sigma'` itself. *)
Lemma seg_inf
                (F : property state) (sigma sigma' : behavior (state * bool))
                (tau : behavior (option state * bool)) (HE : E e_static sigma)
                (Hs : util_stuttering_equivalent (fun n => rm e_static (sigma n)) tau)
                (Hs' : util_stuttering_equivalent (fun n => rm e_static (sigma' n)) tau)
                (HF : exec_reset F sigma) k' :
        (k' = 0 \/ snd (sigma' k') = true) ->
        (forall r, k' < r -> snd (sigma' r) = false) ->
                exists b, wit_at sigma' k' b /\ seg_ok F b.
Proof.
        intros Hk Hno.
        destruct (start_fact F sigma sigma' tau Hs Hs' HF k' Hk) as (w0 & Hw0 & H0).
        exists (fun i => fst (sigma' (k' + i))). split; [| split; [| split]].
        - intros i _. reflexivity.
        - intros i. cbv beta. rewrite Nat.add_succ_r. apply (step_w F sigma sigma' tau HE Hs Hs' HF). apply Hno. lia.
        - intros m. destruct (stutter_tail _ _ _ Hs Hs' (k' + S m)) as (k'' & Ht1 & Ht2).
          assert (Hfl : forall i, k'' <= i -> snd (sigma i) = false).
          { intros i Hi. destruct (Ht1 (i - k'')) as (j & Hj). cbv beta in Hj.
            replace (k'' + (i - k'')) with i in Hj by lia.
            rewrite (rm_eq_snd _ _ Hj). apply Hno. lia. }
          destruct (last_start sigma k'') as (k0 & Hk0 & Hst & Hf0).
          destruct (wit_start F sigma k0 HF Hst) as (w & Hw & Ha).
          assert (Hwa : forall i, w i = fst (sigma (k0 + i))).
          { intros i. apply Ha. intros l Hl.
            destruct (Nat.le_gt_cases (k0 + l) k'') as [H | H]; [apply Hf0; lia | apply Hfl; lia]. }
          exists w, (k'' - k0). split; [exact Hw |]. split.
          + intros i. destruct (Ht1 i) as (j & Hj). cbv beta in Hj. exists (S j). cbv beta. intros Hv.
            rewrite Hwa. replace (k0 + (k'' - k0 + i)) with (k'' + i) by lia.
            replace (k' + (m + S j)) with (k' + S m + j) in Hv |- * by lia.
            rewrite (rm_eq_shown _ _ Hj Hv). reflexivity.
          + intros n Hd Hne. rewrite Hwa in Hd. rewrite !Hwa in Hne. rewrite !Hwa.
            replace (k0 + (k'' - k0 + n)) with (k'' + n) in Hd, Hne |- * by lia.
            replace (k0 + S (k'' - k0 + n)) with (S (k'' + n)) in Hne |- * by lia.
            pose proof (e_next sigma HE (k'' + n) Hd) as Hv'.
            assert (Hb : rm e_static (sigma (S (k'' + n))) <> rm e_static (sigma (k'' + n))).
            { intros E0. apply Hne. rewrite (rm_eq_shown _ _ E0 (proj1 Hd)). reflexivity. }
            destruct (Ht2 (k'' + n) ltac:(lia) Hb) as (j & Hkj & Hj & Hj'). cbv beta in Hj, Hj'.
            exists (j - k'). split; [lia |]. cbv beta.
            replace (k' + (j - k')) with j by lia. replace (k' + S (j - k')) with (S j) by lia.
            split.
            * rewrite (rm_eq_shown _ _ Hj (proj1 Hd)). reflexivity.
            * rewrite (rm_eq_shown _ _ Hj' Hv'). reflexivity.
        - exists w0. split; [exact Hw0 |]. cbv beta. rewrite Nat.add_0_r. exact H0.
Qed.

Lemma seg
                (F : property state) (sigma sigma' : behavior (state * bool))
                (tau : behavior (option state * bool)) (HE : E e_static sigma)
                (Hs : util_stuttering_equivalent (fun n => rm e_static (sigma n)) tau)
                (Hs' : util_stuttering_equivalent (fun n => rm e_static (sigma' n)) tau)
                (HF : exec_reset F sigma) k' :
        (k' = 0 \/ snd (sigma' k') = true) ->
                exists b, wit_at sigma' k' b /\ seg_ok F b.
Proof.
        intros Hk.
        destruct (excluded_middle (exists r, k' < r /\ snd (sigma' r) = true)) as [(r & Hr & Ht) | Hno].
        - destruct (first_reset sigma' k' r r (le_n r) Hr Ht) as (r0 & H1 & H2 & H3).
          exact (seg_fin F sigma sigma' tau HE Hs Hs' HF k' r0 Hk H1 H2 H3).
        - apply (seg_inf F sigma sigma' tau HE Hs Hs' HF k' Hk). intros r Hr.
          destruct (snd (sigma' r)) eqn:Er; [| reflexivity].
          exfalso. apply Hno. exists r. split; [exact Hr | exact Er].
Qed.

(* ========================================================================== *)
(* The parts of a property                                                    *)
(* ========================================================================== *)

Lemma seg_next (F : property state) b (N : state -> state -> Prop) :
        (forall w, F w -> ([][\lift2 N]_ exec_vars) w) ->
        (forall s s', ~ D0 s -> N s s') ->
        seg_ok F b ->
                ([][\lift2 N]_ exec_vars) b.
Proof.
        intros HN HD (H1 & _ & _). apply next_intro. intros i.
        destruct (H1 i) as [E0 | [Hd | (w & m & Hw & E1 & E2)]].
        - right. symmetry. exact E0.
        - left. exact (HD _ _ Hd).
        - rewrite <- E1, <- E2. exact (next_at w N (HN w Hw) m).
Qed.

Lemma seg_wf (F : property state) b (A : state -> state -> Prop) :
        (forall w, F w -> (\wf (\lift2 A) \sub exec_vars) w) ->
        (forall s s', A s s' -> D0 s) ->
        seg_ok F b ->
                (\wf (\lift2 A) \sub exec_vars) b.
Proof.
        intros HW HA (_ & H2 & _). apply wf_intro. intros m Hen.
        destruct (H2 m) as (w & p & Hw & Ha & Hb).
        assert (Hen' : forall i, exists s', A (w (p + i)) s' /\ exec_vars (w (p + i)) <> exec_vars s').
        { intros i. destruct (Ha i) as (j & Hj). destruct (Hen j) as (s' & Hs' & Hne').
          rewrite (Hj (proj1 (HA _ _ Hs'))). exists s'. split; assumption. }
        destruct (wf_elim w A exec_vars (HW w Hw) p Hen') as (n & Han & Hne).
        assert (Hne' : w (S (p + n)) <> w (p + n)).
        { intros E0. apply Hne. unfold exec_vars. symmetry. exact E0. }
        destruct (Hb n (HA _ _ Han) Hne') as (j & Hmj & E1 & E2).
        exists (j - m). replace (m + (j - m)) with j by lia. rewrite E1, E2. split; assumption.
Qed.

Lemma seg_init (F : property state) b (P : state -> Prop) :
        (forall w, F w -> P (w 0)) ->
        (forall s, P s -> pc_internal e_static s = false) ->
        seg_ok F b ->
                P (b 0).
Proof.
        intros HP Hv (_ & _ & (w & Hw & E0)).
        rewrite <- (E0 (Hv _ (HP w Hw))). exact (HP w Hw).
Qed.

(* `exec_reset F` holds for every behaviour with the image of one that
        satisfies E, if `F` is made of its parts. *)
Lemma reset_univ (F : property state) :
        (forall b, seg_ok F b -> F b) ->
        forall sigma sigma' tau,
        E e_static sigma ->
        util_stuttering_equivalent (fun n => rm e_static (sigma n)) tau ->
        util_stuttering_equivalent (fun n => rm e_static (sigma' n)) tau ->
        exec_reset F sigma ->
                exec_reset F sigma'.
Proof.
        intros HR sigma sigma' tau HE Hs Hs' HF.
        pose proof HF as (H0 & _).
        split; [| split].
        - pose proof (stuttering_equivalent_head _ _ Hs) as E1.
          pose proof (stuttering_equivalent_head _ _ Hs') as E2. cbv beta in E1, E2.
          change (snd (sigma' 0) = false).
          rewrite <- (rm_snd (sigma' 0)), E2, <- E1, rm_snd. exact H0.
        - destruct (seg F sigma sigma' tau HE Hs Hs' HF 0 (or_introl eq_refl)) as (b & Hw & Hb).
          exists b. split; [exact (HR b Hb) | exact Hw].
        - intros k Hk. unfold Lift1, util_suffix in Hk. rewrite Nat.add_0_r in Hk. cbv beta in Hk.
          destruct (seg F sigma sigma' tau HE Hs Hs' HF k (or_intror Hk)) as (b & Hw & Hb).
          exists b. split; [exact (HR b Hb) | exact Hw].
Qed.

(* ========================================================================== *)
(* libc and main                                                              *)
(* ========================================================================== *)

Lemma libc_seg b :
        seg_ok (unsafe_libc e_linked) b -> unsafe_libc e_linked b.
Proof.
        intros Hb. destruct e_linked_vals as (Ep & Ee & Eg & _).
        split; [split | split; [| split]].
        - apply (seg_next (unsafe_libc e_linked) b); [intros w ((Hw & _) & _); exact Hw | | exact Hb].
          intros s s' Hd Hpc. exfalso. apply Hd. apply d0_pc. rewrite Hpc, Ep. lia.
        - apply (seg_wf (unsafe_libc e_linked) b); [intros w ((_ & Hw) & _); exact Hw | | exact Hb].
          intros s s' (Hpc & _). apply d0_pc. rewrite Hpc, Ep. lia.
        - apply (seg_next (unsafe_libc e_linked) b); [intros w (_ & Hw & _); exact Hw | | exact Hb].
          intros s s' Hd Hpc. exfalso. apply Hd. apply d0_pc. rewrite Hpc, Ee. lia.
        - apply (seg_next (unsafe_libc e_linked) b); [intros w (_ & _ & (Hw & _)); exact Hw | | exact Hb].
          intros s s' Hd Hpc. exfalso. apply Hd. apply d0_pc. rewrite Hpc, Eg. lia.
        - apply (seg_wf (unsafe_libc e_linked) b); [intros w (_ & _ & (_ & Hw)); exact Hw | | exact Hb].
          intros s s' (Hpc & _). apply d0_pc. rewrite Hpc, Eg. lia.
Qed.

Definition F_main : property state :=
        exec conf_default e_linked (Some "main"%string)
                (Some (conf_stack_addr + conf_stack_size)%Z) main_s.

Lemma main_seg b :
        seg_ok F_main b -> F_main b.
Proof.
        intros Hb. destruct e_linked_vals as (_ & _ & _ & Em).
        pose (P := fun s =>
                conf_default s
                /\ exec_init_pc_1 (e_linked "main"%string) s
                /\ exec_init_sp_1 (conf_stack_addr + conf_stack_size)%Z s
                /\ exec_init_src_1 (main_sec e_linked) (e_linked "main"%string) s).
        assert (HP : forall w, F_main w -> P (w 0)).
        { intros w (H1 & H2 & H3 & (_ & H4) & _). exact (conj H1 (conj H2 (conj H3 H4))). }
        assert (Hv : forall s, P s -> pc_internal e_static s = false).
        { intros s (_ & Hpc & _). unfold exec_init_pc_1 in Hpc.
          apply d0_pc. rewrite Hpc, Em. lia. }
        destruct (seg_init F_main b P HP Hv Hb) as (I1 & I2 & I3 & I4).
        unfold F_main.
        split; [exact I1 |]. split; [exact I2 |]. split; [exact I3 |].
        split; [split; [exact I | exact I4] |].
        split.
        - split; [exact I |].
          apply (seg_next F_main b); [intros w (_ & _ & _ & _ & (_ & Hw) & _); exact Hw | | exact Hb].
          intros s s' Hd Hr. exfalso. apply Hd. apply d0_pc. rewrite main_size, Em in Hr. lia.
        - split; [exact I |].
          apply (seg_wf F_main b); [intros w (_ & _ & _ & _ & _ & (_ & Hw)); exact Hw | | exact Hb].
          intros s s' (Hr & _). apply d0_pc. rewrite main_size, Em in Hr. lia.
Qed.

(* ========================================================================== *)
(* thm_2 independence                                                         *)
(* ========================================================================== *)

Lemma indep_1 :
        thm_2_independence_1_def.
Proof.
        unfold thm_2_independence_1_def.
        intros tau (sigma & Hs & HE & Hl) sigma' Hs'.
        exact (reset_univ (unsafe_libc e_linked) libc_seg sigma sigma' tau HE Hs Hs' Hl).
Qed.

Lemma indep_2 :
        thm_2_independence_2_def.
Proof.
        unfold thm_2_independence_2_def.
        intros tau (sigma & Hs & HE & Hl) sigma' Hs'.
        exact (reset_univ F_main main_seg sigma sigma' tau HE Hs Hs' Hl).
Qed.
