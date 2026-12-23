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

Module T := rv64d_types.

(* main + 204: bne a0, zero, 36 (not taken) *)
Lemma main_51_n n b s x :
        (conf_default s ->
        reg T.PC 0x100cc s ->
        reg T.x10 x s ->
        x mod 2 ^ 64 = 0 mod 2 ^ 64 ->
        mem_word 0x100cc 33886819 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x100d0 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* main + 208: jal zero, -156 *)
Lemma main_52 n b s :
        (conf_default s ->
        reg T.PC 0x100d0 s ->
        mem_word 0x100d0 4133482607 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x10034 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* main + 212: addi a0, sp, 16 *)
Lemma main_53 n b s :
        (conf_default s ->
        reg T.PC 0x100d4 s ->
        reg T.x2 0x3fffffffd0 s ->
        mem_word 0x100d4 16844051 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x10)) s s'
                /\ reg T.PC 0x100d8 s'
                /\ reg T.x10 0x3fffffffe0 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* main + 216: lui ra, 18 *)
Lemma main_54 n b s :
        (conf_default s ->
        reg T.PC 0x100d8 s ->
        mem_word 0x100d8 73911 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x1)) s s'
                /\ reg T.PC 0x100dc s'
                /\ reg T.x1 0x12000 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

