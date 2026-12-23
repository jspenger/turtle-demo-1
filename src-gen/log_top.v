(* SPDX-License-Identifier: NoAssertionLicense *)
(* GENERATED_BY_AI: CLAUDE_FABLE_5_2 OR OPUS_5_5 *)

(* `thm_def` from a run of the implementation (log_master) and the spec along
        a run (log_spec), given the contracts of the six procedures. *)

Require Import Stdlib.ZArith.ZArith.

Require Import turtle.tla.TLA.
Require Import turtle.gen.a_proof.
Require Import turtle.gen.b_proof.
Require Import turtle.compat.sail.riscv.prelude_all.
Require Import turtle.compat.sail.riscv.lib.unsafe.extern.prelude_all.
Require Import turtle.demo.log.exec_reset.
Require Import turtle.demo.log.tl_log_impl.
Require Import turtle.demo.log.tl_log_spec.
Require Import turtle.demo.log.thm_def.
Require Import turtle.demo.log.gen.log_if.
Require Import turtle.demo.log.gen.log_master.
Require Import turtle.demo.log.gen.log_spec.
Require turtle.demo.log.tl_file_spec.

Module FT := turtle.demo.log.tl_file_spec_tla.

Theorem log_thm :
        (forall x, contract x) ->
                thm_def.
Proof.
        intros HC b Hb. destruct Hb as (sigma & Hs & Hi).
        destruct (master sigma Hi) as (mu & Hr & Hm).
        destruct (spec_of_run mu Hr HC) as (beta & Hrm & Hsp).
        exists beta. split; [| exact Hsp].
        refine (stuttering_equivalent_trans _ _ _ _ Hs).
        refine (stuttering_equivalent_trans _ _ _ _ (steq_map (rm e_static) _ _ Hm)).
        apply stuttering_equivalent_pointwise. intros n. exact (Hrm n).
Qed.
