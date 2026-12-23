(* SPDX-License-Identifier: NoAssertionLicense *)
(* GENERATED_BY_AI: CLAUDE_FABLE_5_2 OR OPUS_5_5 *)

(* thm_2, termination_2: from term_stmt, on the aligned glue of the spec
        side; code := True, P k := no call of the spec in progress at k. *)

Require Import Stdlib.Bool.Bool.
Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Strings.String.

Require Import turtle.tla.TLA.
Require Import turtle.gen.a_proof.
Require Import turtle.compat.sail.riscv.prelude_all.
Require Import turtle.compat.sail.riscv.lib.unsafe.extern.prelude_all.
Require Import turtle.compat.sail.riscv.lib.unsafe.libc.prelude_all.
Require Import turtle.demo.log.exec_reset.
Require Import turtle.demo.log.conf_default.
Require Import turtle.demo.log.tl_log_spec.
Require Import turtle.demo.log.thm_def.
Require Import turtle.demo.log.thm_2_def.
Require Import turtle.demo.log.gen.log_if.
Require Import turtle.demo.log.gen.log_base.
Require Import turtle.demo.log.gen.log_spec.
Require Import turtle.demo.log.gen.log2_run.
Require Import turtle.demo.log.gen.log2_main.
Require Import turtle.demo.log.gen.log2_sglue.
Require Import turtle.demo.log.gen.log2_inv.

Module T := rv64d_types.
Module L := turtle.demo.log.tl_log_spec_tla.

#[local] Open Scope Z_scope.

(* ========================================================================== *)
(* The label stages                                                           *)
(* ========================================================================== *)

Lemma t2_op_cases st x :
        m_op st = Some x ->
                (st = 63%nat /\ x = Osetup)
                \/ (st = 66%nat /\ x = Oappend)
                \/ (st = 67%nat /\ x = Oread)
                \/ (st = 68%nat /\ x = Otrunc)
                \/ (st = 69%nat /\ x = Oflush)
                \/ (st = 70%nat /\ x = Ostat).
Proof.
        intros Hop.
        do 71 (destruct st as [| st];
                [ cbn [m_op] in Hop; first [ discriminate Hop | injection Hop as <-; tauto ] | ]).
        cbn [m_op] in Hop. discriminate Hop.
Qed.

(* At a label stage: the PC at the label, the precondition, ra elsewhere. *)
Lemma t2_call code st x s :
        m_op st = Some x ->
        m_stage code st s ->
                _pc_addr s = op_addr x
                /\ pre_of x s
                /\ abi_ra s <> op_addr x.
Proof.
        intros Hop Hst. pose proof (m_stage_pc code st s Hst) as Hpc.
        destruct Hst as (_ & _ & Hx).
        destruct (t2_op_cases st x Hop)
                as [(-> & ->) | [(-> & ->) | [(-> & ->) | [(-> & ->) | [(-> & ->) | (-> & ->)]]]]];
                cbn [m_pc m_regs] in Hpc, Hx;
                repeat match goal with H : _ /\ _ |- _ => destruct H end;
                (split; [exact Hpc |]);
                (split; [| unfold abi_ra; rewrite_regs; cbn [op_addr]; lia]);
                cbn [pre_of];
                unfold setup_precond, append_precond, read_precond, truncate_prefix_precond,
                        flush_precond, stat_precond, abi_precond, abi_sp, abi_arg0, abi_arg1,
                        abi_a0, abi_a1;
                rewrite_regs;
                repeat split; first [reflexivity | lia].
Qed.

(* A stage but a label is at no label. *)
Lemma t2_op_none code st s :
        (st < 72)%nat ->
        m_op st = None ->
        m_stage code st s ->
                op_at s = None.
Proof.
        intros Hk Hn Hst.
        destruct (op_at s) as [y |] eqn:E; [exfalso | reflexivity].
        pose proof (m_out code st s Hk Hn Hst) as Ho.
        rewrite (op_at_some s y E) in Ho.
        pose proof (proj2 (log_sec_iff (op_addr y)) (lab_log y)) as Hl.
        congruence.
Qed.

(* The memory of a return, as m_call_ret takes it. *)
Lemma t2_frame x l s :
        ret_call x l s ->
                mem_frame x l s.
Proof.
        intros (_ & _ & Hm).
        destruct x; cbn [mem_frame];
                first [ intros a Ha; exact (Hm a Ha I) | intros a Hw Ha; exact (Hm a Ha Hw) ].
Qed.

(* ========================================================================== *)
(* The last reset                                                             *)
(* ========================================================================== *)

Lemma t2_last (B : behavior (state * bool)) N :
        exists R,
        (R <= N)%nat
        /\ (R = 0%nat \/ snd (B R) = true)
        /\ (forall k, (R < k <= N)%nat -> snd (B k) = false).
Proof.
        induction N as [| N IH].
        - exists 0%nat. split; [lia |]. split; [left; reflexivity |]. intros k Hk. lia.
        - destruct (snd (B (S N))) eqn:E.
          + exists (S N). split; [lia |]. split; [right; exact E |]. intros k Hk. lia.
          + destruct IH as (R & HR & H0 & H1).
            exists R. split; [lia |]. split; [exact H0 |].
            intros k Hk. destruct (Nat.eq_dec k (S N)) as [-> | Hne]; [exact E |].
            apply H1. lia.
Qed.

(* At the start and at a reset, main is at stage 0. *)
Lemma t2_start code (B : behavior (state * bool)) R :
        exec_linked main_s B ->
        (R = 0%nat \/ snd (B R) = true) ->
        code (fst (B R)) ->
                m_stage code 0 (fst (B R)).
Proof.
        intros (_ & H0 & Ha) [-> | Hr] Hc.
        - destruct H0 as (beh & Hf & Heq).
          assert (E0 : beh 0%nat = fst (B 0%nat)) by (apply Heq; intros j Hj; lia).
          rewrite <- E0 in Hc |- *. exact (m_start_exec code beh Hf Hc).
        - specialize (Ha R). unfold Implication, Lift1, util_suffix in Ha.
          rewrite Nat.add_0_r in Ha. destruct (Ha Hr) as (beh & Hf & Heq).
          assert (E0 : beh 0%nat = fst (B R)).
          { pose proof (Heq 0%nat ltac:(intros j Hj; lia)) as E. rewrite Nat.add_0_r in E. exact E. }
          rewrite <- E0 in Hc |- *. exact (m_start_exec code beh Hf Hc).
Qed.

(* ========================================================================== *)
(* termination_2                                                              *)
(* ========================================================================== *)

Lemma term2_of :
        term_stmt -> thm_2_termination_2_def.
Proof.
        intros Ht. unfold thm_2_termination_2_def, valid. intros beta Hb.
        destruct Hb as (Hspec & Hres).
        pose proof Hspec as (_ & Hlibc & Hmain).
        destruct (glued_linked beta Hspec) as (B & G & Heq & Hg).
        pose proof (stuttering_equivalent_sym B beta Heq) as Heq'.
        assert (HmB : exec_linked main_s B)
                by exact (exec_reset_closed _ (exec_closed _ _ _ _ _) beta B Heq' Hmain).
        assert (HlB : exec_reset (unsafe_libc e_linked) B)
                by exact (exec_reset_closed _ (libc_closed _) beta B Heq' Hlibc).
        assert (HrB : resets_finite B) by exact (resets_finite_closed beta B Heq' Hres).
        apply (exit_closed B beta Heq).
        destruct HrB as (N & HN).
        assert (HN' : forall k, (N <= k)%nat -> snd (B k) = false).
        { intros k Hk. specialize (HN (k - N)%nat). unfold Lift1, util_suffix in HN.
          replace (N + (k - N + 0))%nat with k in HN by lia. exact HN. }
        destruct (t2_last B N) as (R & _ & HR0 & HR1).
        assert (Hb : forall k, (R < k)%nat -> snd (B k) = false).
        { intros k Hk. destruct (Nat.le_gt_cases k N) as [H | H]; [apply HR1; lia | apply HN'; lia]. }
        apply (Ht (fun _ => True) (fun k => L._st_internal (snd (G k)) = None) B R).
        - intros s s' _ _. exact I.
        - exact HmB.
        - exact HlB.
        - exact Hb.
        - exact (t2_start (fun _ => True) B R HmB HR0 I).
        - exact (gl_reset B G R Hg HR0).
        - intros k st Hk Hst Hn Hs Hp _. cbv beta in Hp |- *.
          apply (gl_out B G k Hg Hp); [exact (t2_op_none _ st _ Hst Hn Hs) | apply Hb; lia].
        - intros k st x Hk Hp Hop Hs. cbv beta in Hp.
          destruct (t2_call _ st x _ Hop Hs) as (Hpc & Hpre & Hra).
          destruct (sgl_call B G x k Hg Hpc Hpre Hra (or_introl Hp) (fun k' Hk' => Hb k' ltac:(lia)))
                  as (j & Hkj & _ & Hret & _ & Hnone).
          pose proof (t2_frame x _ _ Hret) as Hfr.
          destruct Hret as (Hrp & Has & _).
          assert (Hc : conf_default (fst (B (S j))))
                  by exact (conf_keep _ _ (proj2 Has) (proj1 (m_prog _ st _ Hs))).
          destruct (m_call_ret (fun _ => True) (fun _ _ _ _ => I) st x _ _ Hop Hs Hrp Has Hc Hfr)
                  as (_ & Hlt & Hst').
          exists j. split; [exact Hkj |]. split; [exact Hnone |]. split; [exact Hst' | exact Hlt].
Qed.
