(* SPDX-License-Identifier: NoAssertionLicense *)
(* GENERATED_BY_AI: CLAUDE_FABLE_5_2 OR OPUS_5_5 *)

(* `store_sym` with the frame of each branch of the step on its own. *)

Require Import turtle.compat.sail.riscv.exec.
Require Import turtle.gen.e_proof.
Require Import turtle.gen.f_proof.
Require Import turtle.gen.g_proof.
Require Import turtle.gen.k_proof.
Require Import turtle.demo.log.gen.log_tac.

Ltac store_sym2 :=
        lazymatch goal with |- exists _, outcome _ ?s _ /\ _ => ev_base s end;
        eexists; split; [ eapply outcome_conv; [ ev | reflexivity ] | split ];
        [ only_tac; (apply only_mem; [ f_equal | only_tac ]); cbn [I.WriteReq.value]; store_val
        | val_tac ].
