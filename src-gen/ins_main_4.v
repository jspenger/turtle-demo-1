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

(* main + 52: beq s1, zero, 176 (not taken) *)
Lemma main_13_n n b s x :
        (conf_default s ->
        reg T.PC 0x10034 s ->
        reg T.x9 x s ->
        x mod 2 ^ 64 <> 0 mod 2 ^ 64 ->
        mem_word 0x10034 168069219 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x10038 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* main + 56: addi s1, s1, -1 *)
Lemma main_14 n b s x :
        (conf_default s ->
        reg T.PC 0x10038 s ->
        reg T.x9 x s ->
        mem_word 0x10038 4294214803 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x9)) s s'
                /\ reg T.PC 0x1003c s'
                /\ reg T.x9 (x - 1) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* main + 60: addi a0, sp, 0 *)
Lemma main_15 n b s :
        (conf_default s ->
        reg T.PC 0x1003c s ->
        reg T.x2 0x3fffffffd0 s ->
        mem_word 0x1003c 66835 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x10)) s s'
                /\ reg T.PC 0x10040 s'
                /\ reg T.x10 0x3fffffffd0 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* main + 64: addi a1, zero, 8 *)
Lemma main_16 n b s :
        (conf_default s ->
        reg T.PC 0x10040 s ->
        mem_word 0x10040 8390035 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x11)) s s'
                /\ reg T.PC 0x10044 s'
                /\ reg T.x11 0x8 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

