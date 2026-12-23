(* SPDX-License-Identifier: NoAssertionLicense *)
(* GENERATED_BY_AI: CLAUDE_FABLE_5_2 OR OPUS_5_5 *)

Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.micromega.Lia.
Require Import turtle.compat.sail.riscv.source.
Require Import turtle.compat.sail.riscv.exec.
Require Import turtle.gen.e_proof.
Require Import turtle.gen.f_proof.
Require Import turtle.gen.j_proof.
Require Import turtle.gen.g_proof.
Require Import turtle.gen.k_proof.
Require Import turtle.gen.m_proof.
Require Import turtle.demo.log.conf_default.
Require Import turtle.demo.log.gen.log_tac.
Require Import turtle.demo.log.gen.log_tac2.

Module T := rv64d_types.

(* stat + 60: sw t1, 24(a0) *)
Lemma stat_15 n b s a v :
        (conf_default s ->
        reg T.PC 0x1243c s ->
        reg T.x10 a s ->
        reg T.x6 v s ->
        (0x100000 <= a <= 0x100000 + 0x100000 - 32
                \/ 0x3ffffff000 <= a <= 0x3ffffff000 + 4096 - 32) ->
        a mod 4 = 0 ->
        mem_word 0x1243c 6630435 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC))
                        (Build_state (st_regs s)
                                (_mem_write (st_mem s) (definitions.Z_to_bv 64 (a + 24)) 4
                                        (definitions.Z_to_bv 32 v))) s'
                /\ reg T.PC 0x12440 s')%Z.
Proof.
        unfold reg. intros. conf_intro.
        repeat match goal with H : mem_word _ _ _ |- _ => unfold mem_word in H end.
        match goal with H : (0x100000 <= _ <= _)%Z \/ _ |- _ => destruct H end; store_sym2.
Qed.
