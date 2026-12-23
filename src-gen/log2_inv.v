(* SPDX-License-Identifier: NoAssertionLicense *)
(* GENERATED_BY_AI: CLAUDE_FABLE_5_2 OR OPUS_5_5 *)

(* thm_2: the statements shared by the proofs of thm_2, stack_ok and the
        terminations (definitions only). *)

Require Import Stdlib.ZArith.ZArith.

Require Import turtle.tla.TLA.
Require Import turtle.compat.sail.riscv.prelude_all.
Require Import turtle.compat.sail.riscv.lib.unsafe.libc.prelude_all.
Require Import turtle.demo.log.exec_reset.
Require Import turtle.demo.log.tl_log_impl.
Require Import turtle.demo.log.thm_def.
Require Import turtle.demo.log.thm_2_def.
Require Import turtle.demo.log.gen.log_if.
Require Import turtle.demo.log.gen.log2_if.
Require Import turtle.demo.log.gen.log2_main.

Module FT := turtle.demo.log.tl_file_spec_tla.

#[local] Open Scope tla_scope.

(* Position k of an implementation run: at a stage of main other than a
        label, or in a call of tl_log entered at i from the label stage st
        (the label itself too). *)
Definition Inv (mu : behavior ((state * bool) * FT.state)) (k : nat) : Prop :=
        (exists st, (st < 72)%nat
                /\ m_op st = None
                /\ m_stage code_ok st (rs mu k))
        \/ (exists x i st, (st < 72)%nat
                /\ m_op st = Some x
                /\ m_stage code_ok st (rs mu i)
                /\ entry mu x i
                /\ inside mu i k).

(* main and libc give E, and the invariant, at every position. *)
Definition inv_stmt : Prop :=
        forall mu : behavior ((state * bool) * FT.state),
        run0 mu ->
        exec_static tl_log_impl_s (fun n => fst (mu n)) ->
        exec_reset (unsafe_libc e_linked) (fun n => fst (mu n)) ->
        exec_linked main_s (fun n => fst (mu n)) ->
                forall K, Inv mu K /\ (forall k, (k < K)%nat -> efacts mu k).

(* main terminates, after the last reset R, if every call of tl_log
        returns to the next stage. P: the positions reached, kept by the
        steps of main and libc. *)
Definition term_stmt : Prop :=
        forall (code : state -> Prop) (P : nat -> Prop) (B : behavior (state * bool)) (R : nat),
        keeps code ->
        exec_linked main_s B ->
        exec_reset (unsafe_libc e_linked) B ->
        (forall k, (R < k)%nat -> snd (B k) = false) ->
        m_stage code 0 (fst (B R)) ->
        P R ->
        (forall k st,
                (R <= k)%nat ->
                (st < 72)%nat ->
                m_op st = None ->
                m_stage code st (fst (B k)) ->
                P k ->
                (exists st', (st' < 72)%nat /\ m_stage code st' (fst (B (S k)))) ->
                        P (S k)) ->
        (forall k st x,
                (R <= k)%nat ->
                P k ->
                m_op st = Some x ->
                m_stage code st (fst (B k)) ->
                        exists j, (k <= j)%nat
                        /\ P (S j)
                        /\ m_stage code (m_ret st) (fst (B (S j)))
                        /\ (m_meas (m_ret st) (fst (B (S j))) < m_meas st (fst (B k)))%nat) ->
                (<>[] pc_at_exit) B.
