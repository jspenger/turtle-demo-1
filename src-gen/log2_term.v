(* SPDX-License-Identifier: NoAssertionLicense *)
(* GENERATED_BY_AI: CLAUDE_FABLE_5_2 OR OPUS_5_5 *)

(* thm_2: main reaches the exit after the last reset (term_stmt), and the
        implementation terminates given the invariant (termination_1). *)

Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Arith.Wf_nat.
Require Import Stdlib.Logic.Classical_Prop.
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
Require Import turtle.demo.log.gen.log_if.
Require Import turtle.demo.log.gen.log2_if.
Require Import turtle.demo.log.gen.log2_run.
Require Import turtle.demo.log.gen.log2_call.
Require Import turtle.demo.log.gen.log2_main.
Require Import turtle.demo.log.gen.log2_inv.
Require Import turtle.demo.log.gen.log2_indep.
Require Import turtle.demo.log.gen.log2_sglue.
Require Import turtle.demo.log.gen.log_c_setup.
Require Import turtle.demo.log.gen.log_c_append.
Require Import turtle.demo.log.gen.log_c_read.
Require Import turtle.demo.log.gen.log_c_trunc.
Require Import turtle.demo.log.gen.log_c_flush.
Require Import turtle.demo.log.gen.log_c_stat.

Module FT := turtle.demo.log.tl_file_spec_tla.

#[local] Open Scope tla_scope.

(* ========================================================================== *)
(* Steps and fairness from a position on                                      *)
(* ========================================================================== *)

Definition tm_next (N : state -> state -> Prop) (B : behavior (state * bool)) (k0 : nat) : Prop :=
        forall k, (k0 <= k)%nat ->
                N (fst (B k)) (fst (B (S k))) \/ fst (B k) = fst (B (S k)).

Definition tm_fair (A : state -> state -> Prop) (B : behavior (state * bool)) (k0 : nat) : Prop :=
        forall k, (k0 <= k)%nat ->
        (forall j, (k <= j)%nat -> exists s', A (fst (B j)) s' /\ fst (B j) <> s') ->
                exists j, (k <= j)%nat /\ A (fst (B j)) (fst (B (S j))).

Lemma tm_next_of (w : behavior state) (N : state -> state -> Prop) (B : behavior (state * bool)) k0 :
        ([][\lift2 N]_ exec_vars) w ->
        (forall i, w i = fst (B (k0 + i)%nat)) ->
                tm_next N B k0.
Proof.
        intros H Ew k Hk.
        pose proof (next_at w N H (k - k0)%nat) as Hn.
        rewrite !Ew in Hn.
        replace (k0 + (k - k0))%nat with k in Hn by lia.
        replace (k0 + S (k - k0))%nat with (S k) in Hn by lia.
        exact Hn.
Qed.

Lemma tm_fair_of (w : behavior state) (A : state -> state -> Prop) (B : behavior (state * bool)) k0 :
        (\wf (\lift2 A) \sub exec_vars) w ->
        (forall i, w i = fst (B (k0 + i)%nat)) ->
                tm_fair A B k0.
Proof.
        intros H Ew k Hk Hen.
        destruct (wf_at w A H (k - k0)%nat) as (m & Hm).
        - intros j. rewrite Ew. replace (k0 + (k - k0 + j))%nat with (k + j)%nat by lia.
          apply Hen. lia.
        - exists (k + m)%nat. split; [lia |]. rewrite !Ew in Hm.
          replace (k0 + (k - k0 + m))%nat with (k + m)%nat in Hm by lia.
          replace (k0 + S (k - k0 + m))%nat with (S (k + m)) in Hm by lia.
          exact Hm.
Qed.

(* From Pp, Q is reached: a step from Pp stays in Pp or ends in Q, A is
        enabled in Pp and ends in Q, and A is fair. *)
Lemma tm_leads (B : behavior (state * bool)) (A : state -> state -> Prop) (Pp Q : nat -> Prop) :
        (forall k, Pp k ->
                (forall j, (k <= j)%nat -> exists s', A (fst (B j)) s' /\ fst (B j) <> s') ->
                        exists j, (k <= j)%nat /\ A (fst (B j)) (fst (B (S j)))) ->
        (forall i, Pp i -> Pp (S i) \/ Q (S i)) ->
        (forall i, Pp i -> exists s', A (fst (B i)) s' /\ fst (B i) <> s') ->
        (forall i, Pp i -> A (fst (B i)) (fst (B (S i))) -> Q (S i)) ->
        forall i, Pp i ->
                exists j, Q j.
Proof.
        intros Hwf Hstep Hen HA i Hi.
        destruct (classic (exists j, Q j)) as [H | Hno]; [exact H |].
        assert (Hall : forall d, Pp (i + d)%nat).
        { induction d as [| d IH]; [rewrite Nat.add_0_r; exact Hi |].
          rewrite Nat.add_succ_r. destruct (Hstep _ IH) as [H | H]; [exact H |].
          exfalso. apply Hno. exists (S (i + d)). exact H. }
        assert (Hj : forall j, (i <= j)%nat -> Pp j).
        { intros j Hij. pose proof (Hall (j - i)%nat) as H.
          replace (i + (j - i))%nat with j in H by lia. exact H. }
        destruct (Hwf i Hi) as (j & Hij & Ha).
        - intros j Hij. exact (Hen j (Hj j Hij)).
        - exists (S j). exact (HA j (Hj j Hij) Ha).
Qed.

(* ========================================================================== *)
(* The stages along the chain                                                 *)
(* ========================================================================== *)

Lemma m_op_lt k :
        (k < 63)%nat ->
                m_op k = None.
Proof.
        intros Hk. do 63 (destruct k as [| k]; [reflexivity |]). lia.
Qed.

Lemma m_ret_lt k :
        (m_ret k < 63)%nat.
Proof.
        do 71 (destruct k as [| k]; [cbn [m_ret]; lia |]). cbn [m_ret]. lia.
Qed.

(* The premise of term_stmt for the stages without a call. *)
Definition tm_none (code : state -> Prop) (P : nat -> Prop) (B : behavior (state * bool)) (R : nat) : Prop :=
        forall k st,
        (R <= k)%nat ->
        (st < 72)%nat ->
        m_op st = None ->
        m_stage code st (fst (B k)) ->
        P k ->
        (exists st', (st' < 72)%nat /\ m_stage code st' (fst (B (S k)))) ->
                P (S k).

(* At i, still at the stage st of k with the measure m. *)
Definition tm_stay (code : state -> Prop) (P : nat -> Prop) (B : behavior (state * bool))
                (st m k i : nat) : Prop :=
        (k <= i)%nat
        /\ m_stage code st (fst (B i))
        /\ P i
        /\ m_meas st (fst (B i)) = m.

(* At j, a stage with a measure below m. *)
Definition tm_later (code : state -> Prop) (P : nat -> Prop) (B : behavior (state * bool))
                (R m j : nat) : Prop :=
        (R <= j)%nat
        /\ exists st', (st' < 72)%nat
                /\ m_stage code st' (fst (B j))
                /\ P j
                /\ (m_meas st' (fst (B j)) < m)%nat.

Lemma tm_to_later code P B R st m i st' :
        tm_none code P B R ->
        (R <= i)%nat ->
        (st < 72)%nat ->
        m_op st = None ->
        m_stage code st (fst (B i)) ->
        P i ->
        (st' < 72)%nat ->
        m_stage code st' (fst (B (S i))) ->
        (m_meas st' (fst (B (S i))) < m)%nat ->
                tm_later code P B R m (S i).
Proof.
        intros HP Hi Hst Hop Hs Hp Hst' Hs' Hm.
        split; [lia |]. exists st'. split; [exact Hst' |]. split; [exact Hs' |].
        split; [| exact Hm].
        apply (HP i st Hi Hst Hop Hs Hp). exists st'. exact (conj Hst' Hs').
Qed.

Lemma tm_to_stay code P B R st m k i :
        tm_none code P B R ->
        (R <= k)%nat ->
        (st < 72)%nat ->
        m_op st = None ->
        tm_stay code P B st m k i ->
        m_stage code st (fst (B (S i))) ->
        m_meas st (fst (B (S i))) = m ->
                tm_stay code P B st m k (S i).
Proof.
        intros HP Hk Hst Hop (Hi & Hs & Hp & _) Hs' Hm'.
        split; [lia |]. split; [exact Hs' |]. split; [| exact Hm'].
        apply (HP i st); [lia | exact Hst | exact Hop | exact Hs | exact Hp |].
        exists st. exact (conj Hst Hs').
Qed.

(* An instruction of main: exec's fairness. *)
Definition tm_main_next : state -> state -> Prop :=
        exec_next_src_1 (main_sec e_linked) (e_linked "main"%string).

Definition tm_main_fair : state -> state -> Prop :=
        exec_fair_src_1 (main_sec e_linked) (e_linked "main"%string).

Lemma tm_main code P B R k0 (Hc : keeps code) k st :
        (k0 <= R)%nat ->
        tm_next tm_main_next B k0 ->
        tm_fair tm_main_fair B k0 ->
        tm_none code P B R ->
        (R <= k)%nat ->
        (st < 63)%nat ->
        m_stage code st (fst (B k)) ->
        P k ->
                exists j, tm_later code P B R (m_meas st (fst (B k))) j.
Proof.
        intros HkR Hn Hf HP Hk Hst Hs0 Hp0.
        set (m0 := m_meas st (fst (B k))).
        pose proof (m_op_lt st Hst) as Hop.
        assert (Hst72 : (st < 72)%nat) by lia.
        assert (Hgo : forall i, tm_stay code P B st m0 k i ->
                exec_eval_step_1 (fst (B i)) (fst (B (S i))) ->
                        tm_later code P B R m0 (S i)).
        { intros i (Hi & Hs & Hp & Hm) H1.
          destruct (m_step1 code Hc st _ _ Hst Hs H1) as (_ & _ & (st' & Hst' & Hlt & Hs')).
          apply (tm_to_later code P B R st m0 i st' HP);
                  [lia | exact Hst72 | exact Hop | exact Hs | exact Hp | exact Hst' | exact Hs' |].
          rewrite <- Hm. exact Hlt. }
        refine (tm_leads B tm_main_fair (tm_stay code P B st m0 k) (tm_later code P B R m0)
                _ _ _ _ k _).
        - intros i (Hi & _) Hen. exact (Hf i ltac:(lia) Hen).
        - intros i Hi. pose proof Hi as (Hki & Hs & _ & Hm).
          destruct (Hn i ltac:(lia)) as [Hx | Heq].
          + destruct (Hx (m_in_main code st _ Hst Hs)) as [H1 | H2].
            * right. exact (Hgo i Hi H1).
            * left. destruct (m_tick code Hc st _ _ Hs H2) as (Hs' & Hm' & _).
              apply (tm_to_stay code P B R st m0 k i HP Hk Hst72 Hop Hi Hs').
              rewrite Hm'. exact Hm.
          + left. apply (tm_to_stay code P B R st m0 k i HP Hk Hst72 Hop Hi);
                  rewrite <- Heq; [exact Hs | exact Hm].
        - intros i (_ & Hs & _ & _).
          destruct (m_enabled code Hc st _ Hst Hs) as (s' & H1 & Hne).
          exists s'. split; [split; [exact (m_in_main code st _ Hst Hs) | exact H1] |].
          intros E. apply Hne. symmetry. exact E.
        - intros i Hi (_ & H1). exact (Hgo i Hi H1).
        - split; [lia |]. split; [exact Hs0 |]. split; [exact Hp0 | reflexivity].
Qed.

(* getrandom: libc's fairness. *)
Definition tm_gr_next (s s' : state) : Prop :=
        _pc_addr s = e_linked "getrandom"%string ->
        _getrandom_precond s ->
        abi_precond s ->
                _getrandom_stepcond s s'
                /\ abi_stepcond s s'
                /\ abi_opt_stepcond_return s s'.

Definition tm_gr_fair (s s' : state) : Prop :=
        _pc_addr s = e_linked "getrandom"%string
        /\ _getrandom_precond s
        /\ abi_precond s
        /\ _getrandom_stepcond s s'
        /\ abi_stepcond s s'
        /\ abi_opt_stepcond_return s s'.

Lemma tm_gr code P B R k0 (Hc : keeps code) k st :
        (k0 <= R)%nat ->
        tm_next tm_gr_next B k0 ->
        tm_fair tm_gr_fair B k0 ->
        tm_none code P B R ->
        (R <= k)%nat ->
        st = 64%nat \/ st = 65%nat ->
        m_stage code st (fst (B k)) ->
        P k ->
                exists j, tm_later code P B R (m_meas st (fst (B k))) j.
Proof.
        intros HkR Hn Hf HP Hk Hst Hs0 Hp0.
        set (m0 := m_meas st (fst (B k))).
        assert (Hop : m_op st = None) by (destruct Hst as [-> | ->]; reflexivity).
        assert (Hst72 : (st < 72)%nat) by (destruct Hst as [-> | ->]; lia).
        assert (Hgo : forall i, tm_stay code P B st m0 k i ->
                _getrandom_stepcond (fst (B i)) (fst (B (S i))) ->
                abi_stepcond (fst (B i)) (fst (B (S i))) ->
                abi_opt_stepcond_return (fst (B i)) (fst (B (S i))) ->
                        tm_later code P B R m0 (S i)).
        { intros i (Hi & Hs & Hp & Hm) Hg Ha Hr.
          destruct (m_getrandom_ret code Hc st _ _ Hst Hs Hg Ha Hr) as (Hlt & Hlm & Hs' & _).
          apply (tm_to_later code P B R st m0 i (m_ret st) HP);
                  [lia | exact Hst72 | exact Hop | exact Hs | exact Hp | exact Hlt | exact Hs' |].
          rewrite <- Hm. exact Hlm. }
        refine (tm_leads B tm_gr_fair (tm_stay code P B st m0 k) (tm_later code P B R m0)
                _ _ _ _ k _).
        - intros i (Hi & _) Hen. exact (Hf i ltac:(lia) Hen).
        - intros i Hi. pose proof Hi as (Hki & Hs & _ & Hm).
          destruct (Hn i ltac:(lia)) as [Hx | Heq].
          + right. destruct (m_getrandom_at code st _ Hst Hs) as (Hpc & Hpre & Hab).
            destruct (Hx Hpc Hpre Hab) as (Hg & Ha & Hr). exact (Hgo i Hi Hg Ha Hr).
          + left. apply (tm_to_stay code P B R st m0 k i HP Hk Hst72 Hop Hi);
                  rewrite <- Heq; [exact Hs | exact Hm].
        - intros i (_ & Hs & _ & _).
          destruct (m_getrandom_at code st _ Hst Hs) as (Hpc & Hpre & Hab).
          destruct (m_getrandom_step code st _ Hst Hs) as (s' & Hne & Hg & Ha & Hr).
          exists s'. split; [exact (conj Hpc (conj Hpre (conj Hab (conj Hg (conj Ha Hr))))) |].
          intros E. apply Hne. symmetry. exact E.
        - intros i Hi (_ & _ & _ & Hg & Ha & Hr). exact (Hgo i Hi Hg Ha Hr).
        - split; [lia |]. split; [exact Hs0 |]. split; [exact Hp0 | reflexivity].
Qed.

(* exit: libc keeps the state. *)
Definition tm_ex_next (s s' : state) : Prop :=
        _pc_addr s = e_linked "exit"%string ->
        abi_precond s ->
                s' = s.

Lemma tm_exit B k0 k :
        tm_next tm_ex_next B k0 ->
        (k0 <= k)%nat ->
        _pc_addr (fst (B k)) = e_linked "exit"%string ->
        abi_precond (fst (B k)) ->
                (<>[] pc_at_exit) B.
Proof.
        intros Hn Hk Hpc Hab.
        assert (Hall : forall d, fst (B (k + d)%nat) = fst (B k)).
        { induction d as [| d IH]; [rewrite Nat.add_0_r; reflexivity |].
          rewrite Nat.add_succ_r.
          destruct (Hn (k + d)%nat ltac:(lia)) as [Hx | Heq].
          - rewrite IH in Hx. exact (Hx Hpc Hab).
          - rewrite <- Heq. exact IH. }
        exists k. intros d. unfold pc_at_exit, Lift1, util_suffix. cbv beta.
        rewrite Nat.add_0_r, Hall. exact Hpc.
Qed.

(* ========================================================================== *)
(* term_stmt                                                                  *)
(* ========================================================================== *)

Lemma term_proof : term_stmt.
Proof.
        unfold term_stmt.
        intros code P B R Hc HM HL Hres H0 HP0 Hnone Hlab.
        destruct (last_start B R) as (k0 & Hk0 & Hs0 & Hf0).
        assert (Hno : forall i, (k0 < i)%nat -> snd (B i) = false).
        { intros i Hi. destruct (Nat.le_gt_cases i R) as [H | H];
                  [apply Hf0; lia | exact (Hres i H)]. }
        destruct (wit_start _ B k0 HM Hs0) as (w & Hw & Hwa).
        destruct (wit_start _ B k0 HL Hs0) as (v & Hv & Hva).
        assert (Ew : forall i, w i = fst (B (k0 + i)%nat)).
        { intros i. apply Hwa. intros j Hj. apply Hno. lia. }
        assert (Ev : forall i, v i = fst (B (k0 + i)%nat)).
        { intros i. apply Hva. intros j Hj. apply Hno. lia. }
        destruct Hw as (_ & _ & _ & _ & (_ & Hmn) & (_ & Hmf)).
        destruct Hv as (_ & Hex & Hgn & Hgf).
        pose proof (tm_next_of w _ B k0 Hmn Ew) as Nm.
        pose proof (tm_fair_of w _ B k0 Hmf Ew) as Fm.
        pose proof (tm_next_of v _ B k0 Hex Ev) as Ne.
        pose proof (tm_next_of v _ B k0 Hgn Ev) as Ng.
        pose proof (tm_fair_of v _ B k0 Hgf Ev) as Fg.
        assert (Hall : forall m k st,
                (R <= k)%nat ->
                (st < 72)%nat ->
                m_stage code st (fst (B k)) ->
                P k ->
                m_meas st (fst (B k)) = m ->
                        (<>[] pc_at_exit) B).
        { intros m. induction m as [m IH] using lt_wf_ind. intros k st Hk Hst Hs Hp Hm.
          destruct (m_kinds st Hst) as [H63 | [(x & Hx) | [-> | [-> | ->]]]].
          - destruct (tm_main code P B R k0 Hc k st Hk0 Nm Fm Hnone Hk H63 Hs Hp)
                    as (j & Hj & st' & Hst' & Hs' & Hp' & Hm').
            exact (IH (m_meas st' (fst (B j))) ltac:(lia) j st' Hj Hst' Hs' Hp' eq_refl).
          - destruct (Hlab k st x Hk Hp Hx Hs) as (j & Hj & Hp' & Hs' & Hm').
            pose proof (m_ret_lt st) as Hr.
            exact (IH (m_meas (m_ret st) (fst (B (S j)))) ltac:(lia) (S j) (m_ret st)
                    ltac:(lia) ltac:(lia) Hs' Hp' eq_refl).
          - destruct (tm_gr code P B R k0 Hc k 64 Hk0 Ng Fg Hnone Hk (or_introl eq_refl) Hs Hp)
                    as (j & Hj & st' & Hst' & Hs' & Hp' & Hm').
            exact (IH (m_meas st' (fst (B j))) ltac:(lia) j st' Hj Hst' Hs' Hp' eq_refl).
          - destruct (tm_gr code P B R k0 Hc k 65 Hk0 Ng Fg Hnone Hk (or_intror eq_refl) Hs Hp)
                    as (j & Hj & st' & Hst' & Hs' & Hp' & Hm').
            exact (IH (m_meas st' (fst (B j))) ltac:(lia) j st' Hj Hst' Hs' Hp' eq_refl).
          - destruct (m_exit_at code _ Hs) as (Hpc & Hab).
            exact (tm_exit B k0 k Ne ltac:(lia) Hpc Hab). }
        exact (Hall _ R 0%nat (le_n R) ltac:(lia) H0 HP0 eq_refl).
Qed.

(* ========================================================================== *)
(* termination_1                                                              *)
(* ========================================================================== *)

Definition tm_contract (x : op) : contract x :=
        match x with
                | Osetup  => contract_setup
                | Oappend => contract_append
                | Oread   => contract_read
                | Otrunc  => contract_trunc
                | Oflush  => contract_flush
                | Ostat   => contract_stat
                end.

Lemma op_addr_inj x y :
        op_addr x = op_addr y ->
                x = y.
Proof.
        destruct x, y; cbn [op_addr]; intros H; first [reflexivity | lia].
Qed.

(* The positions kept along main: at a stage without a call, or at the
        entry of a call. *)
Definition tm_pos (mu : behavior ((state * bool) * FT.state)) (k : nat) : Prop :=
        (exists st, (st < 72)%nat /\ m_op st = None /\ m_stage code_ok st (rs mu k))
        \/ (exists x, entry mu x k).

Lemma term1_of :
        inv_stmt ->
                thm_2_termination_1_def.
Proof.
        intros Hinv. unfold thm_2_termination_1_def. intros sigma (Himpl & Hfin).
        destruct (master0 sigma Himpl) as (mu & Hr0 & Hsq & HL & HM).
        pose proof (stuttering_equivalent_sym _ _ Hsq) as Hts.
        assert (HX : exec_static tl_log_impl_s (fun n => fst (mu n))).
        { destruct Himpl as (HX0 & _).
          exact (exec_reset_closed _ (exec_closed _ _ _ _ _) sigma _ Hts HX0). }
        assert (Hef : forall k, efacts mu k).
        { intros k. exact (proj2 (Hinv mu Hr0 HX HL HM (S k)) k (Nat.lt_succ_diag_r k)). }
        pose proof (run_of mu Hr0 Hef) as Hrun.
        destruct (resets_finite_closed sigma _ Hts Hfin) as (N & HN).
        assert (HN' : forall i, (N <= i)%nat -> rb mu i = false).
        { intros i Hi. pose proof (HN (i - N)%nat) as H. unfold Lift1, util_suffix in H.
          cbv beta in H. rewrite Nat.add_0_r in H.
          replace (N + (i - N))%nat with i in H by lia. exact H. }
        destruct (last_start (fun n => fst (mu n)) N) as (R & HRN & Hs0 & Hf0).
        assert (Hno : forall i, (R < i)%nat -> rb mu i = false).
        { intros i Hi. destruct (Nat.le_gt_cases i N) as [H | H];
                  [exact (Hf0 i ltac:(lia)) | apply HN'; lia]. }
        destruct (wit_start _ (fun n => fst (mu n)) R HM Hs0) as (w & Hw & Hwa).
        destruct (wit_start _ (fun n => fst (mu n)) R HX Hs0) as (w' & Hw' & Hwa').
        assert (Ew : w 0%nat = rs mu R).
        { pose proof (Hwa 0%nat) as H. rewrite Nat.add_0_r in H.
          apply H. intros j Hj. exfalso. lia. }
        assert (Ew' : w' 0%nat = rs mu R).
        { pose proof (Hwa' 0%nat) as H. rewrite Nat.add_0_r in H.
          apply H. intros j Hj. exfalso. lia. }
        assert (Hcode : code_ok (rs mu R)).
        { rewrite <- Ew'. destruct Hw' as (_ & _ & _ & Hsrc & _). exact (code_ok_init w' Hsrc). }
        assert (H0 : m_stage code_ok 0 (rs mu R)).
        { rewrite <- Ew. apply (m_start_exec code_ok w Hw). rewrite Ew. exact Hcode. }
        refine (exit_closed _ sigma Hsq (term_proof code_ok (tm_pos mu) (fun n => fst (mu n)) R
                code_ok_keep HM HL Hno H0 _ _ _)).
        - unfold tm_pos. left. exists 0%nat. split; [lia |]. split; [reflexivity | exact H0].
        - intros k st Hk Hst Hop Hs _ (st' & Hst' & Hs').
          unfold tm_pos. destruct (m_op st') as [x |] eqn:Eo.
          + right. exists x. unfold entry. split.
            * exact (proj1 (m_call_at code_ok st' x _ Eo Hs' (proj2 (proj2 (m_prog code_ok st' _ Hs'))))).
            * exists k. split; [reflexivity |]. split; [apply Hno; lia |].
              exact (m_out code_ok st _ Hst Hop Hs).
          + left. exists st'. split; [exact Hst' |]. split; [exact Eo | exact Hs'].
        - intros k st x Hk Hp Hop Hs.
          destruct Hp as [(st0 & Hst0 & Hn0 & Hs0') | (x' & Hent)].
          + exfalso.
            pose proof (m_out code_ok st0 (rs mu k) Hst0 Hn0 Hs0') as H1.
            pose proof (proj2 (m_lab code_ok st x (rs mu k) Hop Hs)) as H2.
            rewrite H1 in H2. discriminate H2.
          + assert (Hcd : code_ok (rs mu k)).
            { exact (proj2 (proj2 (m_prog code_ok st (rs mu k) Hs))). }
            destruct (m_call_at code_ok st x (rs mu k) Hop Hs Hcd) as (Hpc & _).
            assert (Ex : x' = x).
            { apply op_addr_inj. rewrite <- Hpc. symmetry. exact (proj1 Hent). }
            subst x'.
            destruct (call_end mu tm_contract Hrun x k Hent) as (n & Hin & Hout).
            assert (Hkn : (k <= n)%nat) by exact (proj1 Hin).
            assert (Hb : rb mu (S n) = false) by (apply Hno; lia).
            destruct (call_ret mu Hrun tm_contract x k n Hent Hin Hb Hout) as (Hpc' & Ha & Hcf & Hfr).
            destruct (m_call_ret code_ok code_ok_keep st x (rs mu k) (rs mu (S n))
                    Hop Hs Hpc' Ha Hcf Hfr) as (Hlt & Hlm & Hs').
            exists n. split; [exact Hkn |].
            split; [| split; [exact Hs' | exact Hlm]].
            unfold tm_pos. left. exists (m_ret st).
            split; [exact Hlt |]. split; [exact (m_op_lt _ (m_ret_lt st)) | exact Hs'].
Qed.
