(* SPDX-License-Identifier: NoAssertionLicense *)
(* GENERATED_BY_AI: CLAUDE_FABLE_5_2 OR OPUS_5_5 *)

(* thm_2: a run of the linked program without E, cut after K steps. *)

Require Import Stdlib.Bool.Bool.
Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Lists.List.

Require Import turtle.tla.TLA.
Require Import turtle.gen.a_proof.
Require Import turtle.gen.b_proof.
Require Import turtle.gen.c_proof.
Require Import turtle.gen.l_proof.
Require Import turtle.compat.sail.riscv.prelude_all.
Require Import turtle.compat.sail.riscv.lib.unsafe.extern.prelude_all.
Require Import turtle.compat.sail.riscv.lib.unsafe.libc.prelude_all.
Require Import turtle.demo.log.exec_reset.
Require Import turtle.demo.log.thm_def.
Require Import turtle.demo.log.thm_2_def.
Require Import turtle.demo.log.gen.log_if.
Require Import turtle.demo.log.gen.log2_if.
Require Import turtle.demo.log.gen.log_master.

Module FT := turtle.demo.log.tl_file_spec_tla.

(* ========================================================================== *)
(* Monotone surjective maps                                                   *)
(* ========================================================================== *)

Lemma ms_below (f : nat -> nat) :
        util_monotone f -> util_surjective f ->
                forall i j, (j <= f i)%nat -> exists m, (m <= i)%nat /\ f m = j.
Proof.
        intros Hf Sf i j Hj. destruct (Sf j) as (x & Hx).
        destruct (Nat.le_gt_cases x i) as [Hle | Hgt].
        - exists x. split; [exact Hle | exact Hx].
        - exists i. split; [lia |].
          pose proof (util_monotone_le f Hf i x (Nat.lt_le_incl _ _ Hgt)). lia.
Qed.

(* The map from the index `n` on. *)
Lemma ms_shift (f : nat -> nat) n :
        util_monotone f -> util_surjective f ->
                util_monotone (fun m => f (n + m) - f n)%nat
                /\ util_surjective (fun m => f (n + m) - f n)%nat.
Proof.
        intros Hf Sf. split.
        - intros m. cbv beta. pose proof (Hf (n + m)%nat). rewrite Nat.add_succ_r. lia.
        - intros y. destruct (Sf (f n + y)%nat) as (x & Hx).
          destruct (Nat.le_gt_cases n x) as [Hle | Hgt].
          + exists (x - n)%nat. cbv beta. replace (n + (x - n))%nat with x by lia. lia.
          + exists 0%nat. cbv beta. rewrite Nat.add_0_r.
            pose proof (util_monotone_le f Hf x n (Nat.lt_le_incl _ _ Hgt)). lia.
Qed.

(* ========================================================================== *)
(* Stuttering closedness of exec_reset                                        *)
(* ========================================================================== *)

(* `d` repeats states of `b`. *)
Lemma until_expand (F : property state) (b d : behavior (state * bool)) (f : nat -> nat) :
        util_stuttering_closed F ->
        util_monotone f -> util_surjective f ->
        (forall n, d n = b (f n)) ->
        _exec_until_reset F b ->
                _exec_until_reset F d.
Proof.
        intros HF Hf Sf Hd (b' & Hb & Ha).
        pose proof (util_monotone_surjective_0 f Hf Sf) as F0.
        exists (fun n => b' (f n)). split.
        - exact (HF b' _ (stuttering_equivalent_expand b' (fun n => b' (f n)) f Hf Sf
                  (fun n => eq_refl)) Hb).
        - intros i Hi. rewrite Hd. apply Ha. intros j Hj.
          destruct (ms_below f Hf Sf i j (proj2 Hj)) as (m & Hm & Ef).
          destruct m as [| m]; [rewrite F0 in Ef; lia |].
          pose proof (Hi (S m) ltac:(lia)) as H. rewrite Hd, Ef in H. exact H.
Qed.

(* `b` skips repeated states of `d`, not the first state of a reset. *)
Lemma until_contract (F : property state) (b d : behavior (state * bool)) (f : nat -> nat) :
        util_stuttering_closed F ->
        util_monotone f -> util_surjective f ->
        (forall n, d n = b (f n)) ->
        (forall n, (0 < n)%nat -> snd (d n) = true -> (0 < f n)%nat) ->
        _exec_until_reset F d ->
                _exec_until_reset F b.
Proof.
        intros HF Hf Sf Hd Hpos (d' & Hd' & Ha).
        pose proof (util_monotone_surjective_0 f Hf Sf) as F0.
        destruct (excluded_middle (exists n, (0 < n)%nat /\ snd (d n) = true)) as [Hr | Hno].
        - destruct (least (fun n => (0 < n)%nat /\ snd (d n) = true) Hr) as (R & (HR0 & HRt) & HRm).
          pose proof (Hpos R HR0 HRt) as HB0.
          assert (Hlt : forall n, (n < R)%nat -> (f n < f R)%nat).
          { intros n Hn. pose proof (util_monotone_le f Hf n R (Nat.lt_le_incl _ _ Hn)).
            destruct (Nat.eq_dec (f n) (f R)) as [E | E]; [| lia].
            exfalso. apply (HRm n Hn). split.
            - destruct n as [| n]; [rewrite F0 in E; lia | lia].
            - rewrite Hd, E, <- Hd. exact HRt. }
          assert (Hag : forall n, (n < R)%nat -> d' n = fst (d n)).
          { intros n Hn. apply Ha. intros j Hj.
            destruct (snd (d j)) eqn:E; [| reflexivity].
            exfalso. apply (HRm j ltac:(lia)). split; [lia | exact E]. }
          exists (fun k => if Nat.ltb k (f R) then fst (b k) else d' (R + (k - f R))%nat). split.
          + apply (HF d'); [| exact Hd'].
            apply stuttering_equivalent_sym.
            apply (stuttering_equivalent_expand _ d'
                    (fun n => if Nat.ltb n R then f n else (f R + (n - R))%nat)).
            * intros n. cbv beta.
              destruct (Nat.ltb_spec n R); destruct (Nat.ltb_spec (S n) R); cbv iota.
              -- exact (Hf n).
              -- pose proof (Hf n). assert (S n = R) by lia. subst R. lia.
              -- lia.
              -- lia.
            * intros y. destruct (Nat.lt_ge_cases y (f R)) as [Hy | Hy].
              -- destruct (ms_below f Hf Sf R y (Nat.lt_le_incl _ _ Hy)) as (m & Hm & Em).
                 exists m. cbv beta. destruct (Nat.ltb_spec m R); cbv iota; [exact Em |].
                 assert (m = R) by lia. subst m. lia.
              -- exists (R + (y - f R))%nat. cbv beta.
                 destruct (Nat.ltb_spec (R + (y - f R)) R); cbv iota; lia.
            * intros n. cbv beta. destruct (Nat.ltb_spec n R) as [Hn | Hn]; cbv iota.
              -- destruct (Nat.ltb_spec (f n) (f R)) as [_ | Hc];
                         [| pose proof (Hlt n Hn); lia].
                 cbv iota. rewrite (Hag n Hn), Hd. reflexivity.
              -- destruct (Nat.ltb_spec (f R + (n - R)) (f R)) as [Hc | _]; [lia |].
                 cbv iota. f_equal. lia.
          + intros i Hi. cbv beta. destruct (Nat.ltb_spec i (f R)) as [_ | Hc]; [reflexivity |].
            exfalso. pose proof (Hi (f R) ltac:(lia)) as H.
            rewrite <- Hd, HRt in H. discriminate.
        - exists (fun k => fst (b k)). split.
          + apply (HF d'); [| exact Hd'].
            apply stuttering_equivalent_sym.
            apply (stuttering_equivalent_expand _ d' f Hf Sf).
            intros n. cbv beta.
            assert (E : d' n = fst (d n)).
            { apply Ha. intros j Hj. destruct (snd (d j)) eqn:E; [| reflexivity].
              exfalso. apply Hno. exists j. split; [lia | exact E]. }
            rewrite E, Hd. reflexivity.
          + intros i _. reflexivity.
Qed.

Lemma reset_expand (F : property state) (b d : behavior (state * bool)) (f : nat -> nat) :
        util_stuttering_closed F ->
        util_monotone f -> util_surjective f ->
        (forall n, d n = b (f n)) ->
        exec_reset F b ->
                exec_reset F d.
Proof.
        intros HF Hf Sf Hd (H0 & HU & HA).
        pose proof (util_monotone_surjective_0 f Hf Sf) as F0.
        split; [| split].
        - unfold Lift1 in *. rewrite Hd, F0. exact H0.
        - exact (until_expand F b d f HF Hf Sf Hd HU).
        - intros k Hk. unfold Lift1, util_suffix in Hk. rewrite Nat.add_0_r in Hk.
          destruct (ms_shift f k Hf Sf) as (Hf' & Sf').
          apply (until_expand F (util_suffix b (f k)) (util_suffix d k) _ HF Hf' Sf').
          + intros n. unfold util_suffix. cbv beta. rewrite Hd.
            pose proof (util_monotone_le f Hf k (k + n) (Nat.le_add_r k n)).
            f_equal. lia.
          + pose proof (HA (f k)) as H. unfold Implication in H. apply H.
            unfold Lift1, util_suffix. rewrite Nat.add_0_r, <- Hd. exact Hk.
Qed.

Lemma reset_contract (F : property state) (b d : behavior (state * bool)) (f : nat -> nat) :
        util_stuttering_closed F ->
        util_monotone f -> util_surjective f ->
        (forall n, d n = b (f n)) ->
        exec_reset F d ->
                exec_reset F b.
Proof.
        intros HF Hf Sf Hd (H0 & HU & HA).
        pose proof (util_monotone_surjective_0 f Hf Sf) as F0.
        assert (Hb0 : snd (b 0%nat) = false).
        { unfold Lift1 in H0. rewrite Hd, F0 in H0. exact H0. }
        split; [exact Hb0 | split].
        - apply (until_contract F b d f HF Hf Sf Hd); [| exact HU].
          intros n Hn Ht. destruct (f n) as [| m] eqn:E; [| lia].
          rewrite Hd, E, Hb0 in Ht. discriminate.
        - intros k Hk. unfold Lift1, util_suffix in Hk. rewrite Nat.add_0_r in Hk.
          destruct (util_monotone_surjective_cross f Hf Sf k) as (n & Hn1 & Hn2).
          subst k.
          destruct (ms_shift f n Hf Sf) as (Hf' & Sf').
          apply (until_contract F (util_suffix b (f n)) (util_suffix d n) _ HF Hf' Sf').
          + intros m. unfold util_suffix. cbv beta. rewrite Hd.
            pose proof (util_monotone_le f Hf n (n + m) (Nat.le_add_r n m)).
            f_equal. lia.
          + intros m Hm _. cbv beta.
            pose proof (util_monotone_le f Hf (S n) (n + m) ltac:(lia)). lia.
          + pose proof (HA n) as H. unfold Implication in H. apply H.
            unfold Lift1, util_suffix. rewrite Nat.add_0_r, Hd. exact Hk.
Qed.

Lemma exec_reset_closed (F : property state) :
        util_stuttering_closed F ->
                util_stuttering_closed (exec_reset F).
Proof.
        intros HF b c (f & g & Hf & Hg & Sf & Sg & H) Hb.
        apply (reset_contract F c (fun n => b (f n)) g HF Hg Sg H).
        exact (reset_expand F b (fun n => b (f n)) f HF Hf Sf (fun n => eq_refl) Hb).
Qed.

(* ========================================================================== *)
(* Stuttering closedness of exec and of the libc                              *)
(* ========================================================================== *)

Lemma init_src_closed e l :
        util_stuttering_closed (exec_init_src e l).
Proof.
        induction l as [| [sym sec] l IH]; cbn [exec_init_src].
        - unfold _true_1. apply lift1_stuttering_closed.
        - apply and_stuttering_closed; [exact IH | apply lift1_stuttering_closed].
Qed.

Lemma next_src_closed e l :
        util_stuttering_closed (exec_next_src e l).
Proof.
        induction l as [| [sym sec] l IH]; cbn [exec_next_src].
        - unfold _true_1. apply lift1_stuttering_closed.
        - apply and_stuttering_closed; [exact IH |].
          apply always_stutter_stuttering_closed. apply lift2_reads.
Qed.

Lemma fair_src_closed e l :
        util_stuttering_closed (exec_fair_src e l).
Proof.
        induction l as [| [sym sec] l IH]; cbn [exec_fair_src].
        - unfold _true_1. apply lift1_stuttering_closed.
        - apply and_stuttering_closed; [exact IH |].
          apply weak_fairness_stuttering_closed. apply lift2_reads.
Qed.

Lemma exec_closed c e st sp src :
        util_stuttering_closed (exec c e st sp src).
Proof.
        unfold exec.
        apply and_stuttering_closed; [apply lift1_stuttering_closed |].
        apply and_stuttering_closed.
        { destruct st; cbn [exec_init_pc]; [| unfold _true_1]; apply lift1_stuttering_closed. }
        apply and_stuttering_closed.
        { destruct sp; cbn [exec_init_sp]; [| unfold _true_1]; apply lift1_stuttering_closed. }
        apply and_stuttering_closed; [apply init_src_closed |].
        apply and_stuttering_closed; [apply next_src_closed | apply fair_src_closed].
Qed.

Lemma libc_closed e :
        util_stuttering_closed (unsafe_libc e).
Proof.
        unfold unsafe_libc, unsafe_libc_stdio, unsafe_libc_stdlib, unsafe_libc_sys_random,
                _printf, _exit, _getrandom.
        apply and_stuttering_closed; [apply and_stuttering_closed |].
        - apply always_stutter_stuttering_closed. apply lift2_reads.
        - apply weak_fairness_stuttering_closed. apply lift2_reads.
        - apply and_stuttering_closed; [| apply and_stuttering_closed].
          + apply always_stutter_stuttering_closed. apply lift2_reads.
          + apply always_stutter_stuttering_closed. apply lift2_reads.
          + apply weak_fairness_stuttering_closed. apply lift2_reads.
Qed.

(* [] of a reflexive action. *)
Lemma always_refl_closed {St : Type} (A : St -> St -> Prop) :
        (forall s, A s s) ->
                util_stuttering_closed (Always (Lift2 A)).
Proof.
        intros Hr b c Hbc H k. unfold Lift2, util_suffix.
        rewrite Nat.add_0_r, Nat.add_1_r.
        destruct (stuttering_equivalent_step b c Hbc k) as [E | (j & E0 & E1)].
        - rewrite <- E. apply Hr.
        - pose proof (H j) as Hj. unfold Lift2, util_suffix in Hj.
          rewrite Nat.add_0_r, Nat.add_1_r in Hj. rewrite <- E0, <- E1. exact Hj.
Qed.

(* ========================================================================== *)
(* Runs                                                                       *)
(* ========================================================================== *)

Lemma run_of (mu : behavior ((state * bool) * FT.state)) :
        run0 mu ->
        (forall k, efacts mu k) ->
                run mu.
Proof.
        intros Hr He. constructor.
        - exact (q_init mu Hr).
        - exact (q_reset mu Hr).
        - exact (q_step mu Hr).
        - exact (q_off mu Hr).
        - exact (q_stay mu Hr).
        - intros k. exact (proj1 (He k)).
        - intros k. exact (proj1 (proj2 (He k))).
        - intros k H1 H2. exact (data_same _ _ (proj2 (proj2 (He k)) H1 H2)).
        - exact (q_fair_exec mu Hr).
        - exact (q_fair_file mu Hr).
Qed.

(* The PC at main: outside tl_log and the file. *)
Lemma start_out s :
        start s ->
                addr_in_log_sec e_static (_pc_addr s) = false
                /\ at_label e_static s = false
                /\ pc_internal e_static s = false
                /\ fop_at s = None
                /\ forall x, ~ in_sec x s.
Proof.
        intros (Hpc & _).
        assert (Ha : addr_in_log_sec e_static (_pc_addr s) = false) by (rewrite Hpc; reflexivity).
        assert (Hl : at_label e_static s = false) by (unfold at_label; rewrite Hpc; reflexivity).
        split; [exact Ha |]. split; [exact Hl |]. split.
        - unfold pc_internal. rewrite Ha. reflexivity.
        - split.
          + unfold fop_at. rewrite Hpc. reflexivity.
          + intros x Hx. unfold in_sec in Hx. rewrite Hpc, sec_size in Hx.
            destruct x; cbn [op_addr] in Hx; lia.
Qed.

(* A reset of the file keeps the clean entries. *)
Lemma reset_ex l :
        exists l', FT.fs_op_reset l l'.
Proof.
        induction l as [| le t (t' & Ht)].
        - exists nil. exact eq_refl.
        - cbn [FT.fs_op_reset]. destruct (FT.le_status le).
          + exists (le :: t'). exists t'. split; [reflexivity | exact Ht].
          + exists t'. left. exact Ht.
          + exists t'. left. exact Ht.
Qed.

(* `mu` up to K, then `z`. *)
Definition cut (mu : behavior ((state * bool) * FT.state)) (K : nat)
                (z : (state * bool) * FT.state) : behavior ((state * bool) * FT.state) :=
        fun n => if Nat.leb n K then mu n else z.

Lemma cut_lo mu K z n :
        (n <= K)%nat ->
                cut mu K z n = mu n.
Proof.
        intros Hn. unfold cut. destruct (Nat.leb_spec n K); [reflexivity | lia].
Qed.

Lemma cut_hi mu K z n :
        (K < n)%nat ->
                cut mu K z n = z.
Proof.
        intros Hn. unfold cut. destruct (Nat.leb_spec n K); [lia | reflexivity].
Qed.

(* The states of `cut mu K z` at `n <= K` are those of `mu`. *)
Ltac lo mu K z n :=
        let E := fresh "E" in
        assert (E : cut mu K z n = mu n) by (apply cut_lo; lia);
        unfold rs, rb, rfs, rfl in *; rewrite E in *; clear E.

(* A run that has the facts of E up to the step K agrees up to K with a
        run (reset after K). *)
Lemma run_trunc (mu : behavior ((state * bool) * FT.state)) (K : nat) :
        run0 mu ->
        (forall k, (k < K)%nat -> efacts mu k) ->
                exists mu' : behavior ((state * bool) * FT.state),
                run mu'
                /\ forall n, (n <= K)%nat -> mu' n = mu n.
Proof.
        intros Hr He.
        destruct (reset_ex (rfl mu K)) as (l' & Hl').
        pose (z := ((rs mu 0, true), FT.Build_state true None None l'
                (FT.st_arg (snd (mu 0%nat))) (FT.st_res (snd (mu 0%nat))))).
        assert (Hz : forall n, (K < n)%nat ->
                rs (cut mu K z) n = rs mu 0
                /\ rb (cut mu K z) n = true
                /\ rfs (cut mu K z) n = None
                /\ rfl (cut mu K z) n = l').
        { intros n Hn. unfold rs, rb, rfs, rfl. rewrite (cut_hi mu K z n Hn).
          repeat split. }
        assert (Hlo : forall k, rb (cut mu K z) (S k) = false -> (S k <= K)%nat).
        { intros k Hb. destruct (Nat.le_gt_cases (S k) K) as [H | H]; [exact H |].
          destruct (Hz _ H) as (_ & E & _). congruence. }
        pose proof (q_init mu Hr) as (I0 & I1 & I2 & I3).
        pose proof (start_out _ I1) as (O1 & O2 & O3 & O4 & O5).
        exists (cut mu K z). split; [| intros n Hn; exact (cut_lo mu K z n Hn)].
        constructor.
        - (* init *)
          lo mu K z 0%nat. exact (q_init mu Hr).
        - (* reset *)
          intros k Hb. destruct (Nat.le_gt_cases (S k) K) as [Hk | Hk].
          + lo mu K z k. lo mu K z (S k). exact (q_reset mu Hr k Hb).
          + destruct (Hz (S k) Hk) as (B1 & _ & B3 & B4).
            rewrite B1, B3, B4. split; [exact I1 |].
            destruct (Nat.eq_dec k K) as [-> | Hne].
            * right. split; [reflexivity |]. lo mu K z K. exact Hl'.
            * left. destruct (Hz k ltac:(lia)) as (_ & A2 & A3 & A4).
              rewrite A2, A3, A4. split; [reflexivity | split; reflexivity].
        - (* step *)
          intros k Hb Hne Hra. pose proof (Hlo k Hb) as Hk.
          lo mu K z k. lo mu K z (S k). exact (q_step mu Hr k Hb Hne Hra).
        - (* off *)
          intros k Hb Ho. pose proof (Hlo k Hb) as Hk.
          lo mu K z k. lo mu K z (S k). exact (q_off mu Hr k Hb Ho).
        - (* stay *)
          intros k y Hb Hs Hy Hp Hra. pose proof (Hlo k Hb) as Hk.
          lo mu K z k. lo mu K z (S k). exact (q_stay mu Hr k y Hb Hs Hy Hp Hra).
        - (* enter *)
          intros k H1 H2. destruct (Nat.le_gt_cases (S k) K) as [Hk | Hk].
          + lo mu K z k. lo mu K z (S k). exact (proj1 (He k ltac:(lia)) H1 H2).
          + exfalso. destruct (Hz (S k) Hk) as (B1 & _). rewrite B1 in H2. congruence.
        - (* pre *)
          intros k H1 H2. destruct (Nat.le_gt_cases (S k) K) as [Hk | Hk].
          + lo mu K z k. lo mu K z (S k). exact (proj1 (proj2 (He k ltac:(lia))) H1 H2).
          + exfalso. destruct (Hz (S k) Hk) as (B1 & _). rewrite B1 in H2. congruence.
        - (* data *)
          intros k H1 H2. pose proof (Hlo k H2) as Hk.
          lo mu K z k. lo mu K z (S k).
          exact (data_same _ _ (proj2 (proj2 (He k ltac:(lia))) H1 H2)).
        - (* fairness of the code: the reset at S K *)
          intros x P Hin Hen Htick i HP.
          destruct (Nat.le_gt_cases i K) as [Hi | Hi].
          2: { exfalso. destruct (Hz i Hi) as (B1 & _). rewrite B1 in HP.
               exact (O5 x (Hin _ HP)). }
          assert (HPi : P (rs mu i)) by (lo mu K z i; exact HP).
          destruct (excluded_middle (exists j, (i <= j < K)%nat
                  /\ P (rs mu j)
                  /\ (exec_eval_step_1 (rs mu j) (rs mu (S j)) \/ rb mu (S j) = true)))
                  as [(j & Hj & HPj & Hs) | Hno].
          + exists j. lo mu K z j. lo mu K z (S j).
            split; [lia |]. split; [exact HPj | exact Hs].
          + assert (Hall : forall d, (i + d <= K)%nat -> P (rs mu (i + d)%nat)).
            { induction d as [| d IH]; intros Hd; [rewrite Nat.add_0_r; exact HPi |].
              pose proof (IH ltac:(lia)) as HPd. rewrite Nat.add_succ_r.
              assert (Hb : rb mu (S (i + d)) = false).
              { destruct (rb mu (S (i + d))) eqn:Eb; [| reflexivity].
                exfalso. apply Hno. exists (i + d)%nat. split; [lia |].
                split; [exact HPd | right; exact Eb]. }
              destruct (excluded_middle (rs mu (S (i + d)) = rs mu (i + d)%nat)) as [Es | Es];
                      [rewrite Es; exact HPd |].
              assert (Hc : in_code (rs mu (i + d)%nat)) by (exists x; exact (Hin _ HPd)).
              assert (Hra : forall y, fop_at (rs mu (i + d)%nat) = Some y ->
                      abi_ra (rs mu (i + d)%nat) <> _pc_addr (rs mu (i + d)%nat)).
              { intros y Hy. rewrite (code_nofile _ Hc) in Hy. discriminate. }
              destruct (proj1 (q_step mu Hr (i + d)%nat Hb Es Hra) Hc) as ([H1 | H2] & _ & _).
              - exfalso. apply Hno. exists (i + d)%nat. split; [lia |].
                split; [exact HPd | left; exact H1].
              - exact (Htick _ _ HPd H2). }
            pose proof (Hall (K - i)%nat ltac:(lia)) as HK.
            replace (i + (K - i))%nat with K in HK by lia.
            exists K. destruct (Hz (S K) ltac:(lia)) as (_ & B2 & _).
            split; [exact Hi |]. split; [| right; exact B2].
            lo mu K z K. exact HK.
        - (* fairness of the file: the reset at S K *)
          intros i y Hy Hp Hra.
          destruct (Nat.le_gt_cases i K) as [Hi | Hi].
          2: { exfalso. destruct (Hz i Hi) as (B1 & _). rewrite B1 in Hy. congruence. }
          lo mu K z i.
          destruct (excluded_middle (exists j, (i <= j < K)%nat
                  /\ rs mu j = rs mu i
                  /\ rfs mu j = rfs mu i
                  /\ rfl mu j = rfl mu i
                  /\ (rs mu (S j) <> rs mu j \/ rb mu (S j) = true)))
                  as [(j & Hj & Hs) | Hno].
          + exists j. lo mu K z j. lo mu K z (S j). split; [lia | exact Hs].
          + assert (Hall : forall d, (i + d <= K)%nat ->
                    rs mu (i + d)%nat = rs mu i
                    /\ rfs mu (i + d)%nat = rfs mu i
                    /\ rfl mu (i + d)%nat = rfl mu i).
            { induction d as [| d IH]; intros Hd;
                      [rewrite Nat.add_0_r; split; [| split]; reflexivity |].
              destruct (IH ltac:(lia)) as (E1 & E2 & E3). rewrite Nat.add_succ_r.
              assert (Hb : rb mu (S (i + d)) = false).
              { destruct (rb mu (S (i + d))) eqn:Eb; [| reflexivity].
                exfalso. apply Hno. exists (i + d)%nat. split; [lia |].
                split; [exact E1 |]. split; [exact E2 |]. split; [exact E3 | right; exact Eb]. }
              assert (Es : rs mu (S (i + d)) = rs mu (i + d)%nat).
              { destruct (excluded_middle (rs mu (S (i + d)) = rs mu (i + d)%nat)) as [Es | Es];
                        [exact Es |].
                exfalso. apply Hno. exists (i + d)%nat. split; [lia |].
                split; [exact E1 |]. split; [exact E2 |]. split; [exact E3 | left; exact Es]. }
              unfold rs, rfs, rfl in *.
              rewrite <- E1 in Hy, Hra. rewrite <- E1, <- E2 in Hp.
              destruct (q_stay mu Hr (i + d)%nat y Hb Es Hy Hp Hra) as (F2 & F3).
              unfold rfs, rfl in F2, F3.
              rewrite Es, F2, F3. split; [exact E1 |]. split; [exact E2 | exact E3]. }
            pose proof (Hall (K - i)%nat ltac:(lia)) as HK.
            replace (i + (K - i))%nat with K in HK by lia.
            destruct HK as (E1 & E2 & E3).
            exists K. destruct (Hz (S K) ltac:(lia)) as (_ & B2 & _).
            lo mu K z K.
            split; [exact Hi |]. split; [exact E1 |]. split; [exact E2 |].
            split; [exact E3 | right; exact B2].
Qed.

(* ========================================================================== *)
(* The linked program                                                         *)
(* ========================================================================== *)

Lemma master0 (sigma : behavior (state * bool)) :
        impl_linked sigma ->
                exists mu : behavior ((state * bool) * FT.state),
                run0 mu
                /\ util_stuttering_equivalent (fun n => fst (mu n)) sigma
                /\ exec_reset (unsafe_libc e_linked) (fun n => fst (mu n))
                /\ exec_linked main_s (fun n => fst (mu n)).
Proof.
        intros (HX & Hu & HL & HM).
        destruct (master_run0 sigma HX Hu) as (mu & Hr & Hm).
        pose proof (stuttering_equivalent_sym _ _ Hm) as Hs.
        exists mu. split; [exact Hr |]. split; [exact Hm |]. split.
        - exact (exec_reset_closed _ (libc_closed e_linked) sigma _ Hs HL).
        - exact (exec_reset_closed _ (exec_closed _ _ _ _ _) sigma _ Hs HM).
Qed.

Lemma E_of_efacts (mu : behavior ((state * bool) * FT.state)) (sigma : behavior (state * bool)) :
        (forall k, efacts mu k) ->
        util_stuttering_equivalent (fun n => fst (mu n)) sigma ->
                E e_static sigma.
Proof.
        intros He Hm. unfold E.
        refine (always_refl_closed _ _ (fun n => fst (mu n)) sigma Hm _).
        - intros s. cbv beta zeta. split; [| split].
          + intros H1 H2. congruence.
          + intros H1 H2. apply at_label_in in H2. congruence.
          + intros _ _ addr _. reflexivity.
        - intros k. unfold Lift2, util_suffix. rewrite Nat.add_0_r, Nat.add_1_r. exact (He k).
Qed.
