(* GENERATED_BY_AI: CLAUDE_FABLE_5_2 OR OPUS_5_5 *)

Require Import turtle.demo.log.thm_2_def.
Require Import turtle.demo.log.gen.prelude.

Theorem thm_2_independence_1_proof :
        thm_2_independence_1_def.
Proof.
        exact indep_1.
Qed.

Theorem thm_2_independence_2_proof :
        thm_2_independence_2_def.
Proof.
        exact indep_2.
Qed.

Theorem thm_2_proof :
        thm_2_def.
Proof.
        exact (thm2_of inv_proof).
Qed.

Theorem thm_2_stack_ok_proof :
        thm_2_stack_ok_def.
Proof.
        exact (stack_of inv_proof).
Qed.

Theorem thm_2_termination_1_proof :
        thm_2_termination_1_def.
Proof.
        exact (term1_of inv_proof).
Qed.

Theorem thm_2_termination_2_proof :
        thm_2_termination_2_def.
Proof.
        exact (term2_of term_proof).
Qed.

Theorem thm_2_non_trivial_1_proof :
        thm_2_non_trivial_1_def.
Proof.
        exact nt1.
Qed.

Theorem thm_2_non_trivial_2_proof :
        thm_2_non_trivial_2_def.
Proof.
        exact (nt2_of (thm2_of inv_proof)).
Qed.
