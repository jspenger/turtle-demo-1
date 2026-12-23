(* SPDX-License-Identifier: NoAssertionLicense *)
(* GENERATED_BY_AI: CLAUDE_FABLE_5_2 OR OPUS_5_5 *)

(* thm_2, stack_ok and non_trivial_1/2, from inv_stmt. *)

Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.micromega.Lia.

Require Import turtle.tla.TLA.
Require Import turtle.gen.a_proof.
Require Import turtle.compat.sail.riscv.prelude_all.
Require Import turtle.compat.sail.riscv.lib.unsafe.extern.prelude_all.
Require Import turtle.compat.sail.riscv.lib.unsafe.libc.prelude_all.
Require Import turtle.demo.log.exec_reset.
Require Import turtle.demo.log.conf_default.
Require turtle.demo.log.tl_file_spec.
Require Import turtle.demo.log.tl_log_impl.
Require Import turtle.demo.log.tl_log_spec.
Require Import turtle.demo.log.thm_def.
Require Import turtle.demo.log.thm_2_def.
Require Import turtle.demo.log.gen.log_if.
Require Import turtle.demo.log.gen.log2_if.
Require Import turtle.demo.log.gen.log2_main.
Require Import turtle.demo.log.gen.log2_inv.
Require turtle.demo.log.gen.log_c_setup.
Require turtle.demo.log.gen.log_c_append.
Require turtle.demo.log.gen.log_c_read.
Require turtle.demo.log.gen.log_c_trunc.
Require turtle.demo.log.gen.log_c_flush.
Require turtle.demo.log.gen.log_c_stat.
Require turtle.demo.log.gen.log2_run.
Require turtle.demo.log.gen.log2_call.
Require turtle.demo.log.gen.log2_indep.
Require turtle.demo.log.gen.log2_nt.
Require turtle.demo.log.gen.log_top.

Module FT := turtle.demo.log.tl_file_spec_tla.
Module WR := turtle.demo.log.gen.log2_run.
Module WC := turtle.demo.log.gen.log2_call.
Module WD := turtle.demo.log.gen.log2_indep.
Module WN := turtle.demo.log.gen.log2_nt.

#[local] Open Scope Z_scope.
#[local] Open Scope tla_scope.

(* The contracts of tl_log. *)
Definition contracts (x : op) : contract x :=
        match x with
        | Osetup  => turtle.demo.log.gen.log_c_setup.contract_setup
        | Oappend => turtle.demo.log.gen.log_c_append.contract_append
        | Oread   => turtle.demo.log.gen.log_c_read.contract_read
        | Otrunc  => turtle.demo.log.gen.log_c_trunc.contract_trunc
        | Oflush  => turtle.demo.log.gen.log_c_flush.contract_flush
        | Ostat   => turtle.demo.log.gen.log_c_stat.contract_stat
        end.

(* An implementation behaviour, as a run of master0 with the facts of E. *)
Lemma run_ok (Hinv : inv_stmt) (sigma : behavior (state * bool)) :
        impl_linked sigma ->
                exists mu,
                run0 mu
                /\ util_stuttering_equivalent (fun n => fst (mu n)) sigma
                /\ (forall K, Inv mu K)
                /\ (forall k, efacts mu k).
Proof.
        intros Himpl.
        destruct (WR.master0 sigma Himpl) as (mu & Hr & Hm & HL & HM).
        destruct Himpl as (HX & _).
        assert (HX0 : exec_static tl_log_impl_s (fun n => fst (mu n))).
        { exact (WR.exec_reset_closed _ (WR.exec_closed _ _ _ _ _) sigma _
                (stuttering_equivalent_sym _ _ Hm) HX). }
        exists mu. split; [exact Hr |]. split; [exact Hm |]. split.
        - intros K. exact (proj1 (Hinv mu Hr HX0 HL HM K)).
        - intros k. exact (proj2 (Hinv mu Hr HX0 HL HM (S k)) k (Nat.lt_succ_diag_r k)).
Qed.

(* ========================================================================== *)
(* thm_2                                                                      *)
(* ========================================================================== *)

Lemma thm2_of :
        inv_stmt -> thm_2_def.
Proof.
        intros Hinv. unfold thm_2_def.
        intros tau (sigma & Hs & Himpl).
        destruct (run_ok Hinv sigma Himpl) as (mu & _ & Hm & _ & He).
        destruct Himpl as (HX & HF & HL & HM).
        pose proof (WR.E_of_efacts mu sigma He Hm) as HE.
        assert (H1 : (\map (rm e_static)
                        (E e_static
                        \land exec_static tl_log_impl_s
                        \land tl_file_spec.unsafe_tl_file e_static)) tau).
        { exists sigma. split; [exact Hs |]. exact (conj HE (conj HX HF)). }
        destruct (turtle.demo.log.gen.log_top.log_thm contracts tau H1) as (sigma' & Hs' & Hspec).
        exists sigma'. split; [exact Hs' |]. split; [exact Hspec |]. split.
        - assert (H2 : (\map (rm e_static) (E e_static \land exec_reset (unsafe_libc e_linked))) tau).
          { exists sigma. split; [exact Hs |]. exact (conj HE HL). }
          exact (WD.indep_1 tau H2 sigma' Hs').
        - assert (H2 : (\map (rm e_static) (E e_static \land exec_linked main_s)) tau).
          { exists sigma. split; [exact Hs |]. exact (conj HE HM). }
          exact (WD.indep_2 tau H2 sigma' Hs').
Qed.

(* ========================================================================== *)
(* stack_ok                                                                   *)
(* ========================================================================== *)

Lemma sp_keep s s' :
        abi_stepcond s s' ->
                abi_sp s' = abi_sp s.
Proof.
        intros ((Hx & _) & _). unfold abi_sp, _state_regs_to_z.
        unfold _state_regs_to_bv in Hx. rewrite Hx. reflexivity.
Qed.

Lemma sp_range s :
        abi_sp s = conf_stack_addr + conf_stack_size
        \/ abi_sp s = conf_stack_addr + conf_stack_size - 48 ->
                conf_stack_addr <= abi_sp s
                /\ abi_sp s <= conf_stack_addr + conf_stack_size.
Proof.
        unfold conf_stack_addr, conf_stack_size. lia.
Qed.

(* sp at a position of the invariant: as at a stage of main. *)
Lemma inv_sp (mu : behavior ((state * bool) * FT.state)) k :
        run mu ->
        Inv mu k ->
                abi_sp (rs mu k) = conf_stack_addr + conf_stack_size
                \/ abi_sp (rs mu k) = conf_stack_addr + conf_stack_size - 48.
Proof.
        intros Hr [(st & _ & _ & Hst) | (x & i & st & _ & _ & Hst & Hen & Hin)].
        - exact (m_sp code_ok st (rs mu k) Hst).
        - destruct (WC.call_inside mu Hr contracts x i k Hen Hin) as (Habi & _).
          rewrite (sp_keep _ _ Habi).
          exact (m_sp code_ok st (rs mu i) Hst).
Qed.

Lemma stack_of :
        inv_stmt -> thm_2_stack_ok_def.
Proof.
        intros Hinv sigma Himpl k.
        unfold stack_ok, Lift1, util_suffix. rewrite Nat.add_0_r.
        destruct (run_ok Hinv sigma Himpl) as (mu & Hr & Hm & HI & He).
        destruct (WD.stutter_point (fun n => fst (mu n)) sigma sigma Hm
                (stuttering_equivalent_refl sigma) k) as (j & Hj).
        rewrite <- Hj.
        exact (sp_range (rs mu j) (inv_sp mu j (WR.run_of mu Hr He) (HI j))).
Qed.

(* ========================================================================== *)
(* non_trivial                                                                *)
(* ========================================================================== *)

Lemma nt1 :
        thm_2_non_trivial_1_def.
Proof.
        split; [exact WN.nt_impl | exact WN.nt_impl_not].
Qed.

Lemma nt2_of :
        thm_2_def -> thm_2_non_trivial_2_def.
Proof.
        intros H2. split; [| exact WN.nt_spec_not].
        destruct WN.nt_impl as (beh & Hb).
        assert (Hm : (\map (rm e_static) impl_linked) (fun n => rm e_static (beh n))).
        { exists beh. split; [apply stuttering_equivalent_refl | exact Hb]. }
        destruct (H2 _ Hm) as (beh' & _ & Hs).
        exists beh'. exact Hs.
Qed.
