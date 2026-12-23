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

(* main + 12: bne a0, zero, 228 (not taken) *)
Lemma main_3_n n b s x :
        (conf_default s ->
        reg T.PC 0x1000c s ->
        reg T.x10 x s ->
        x mod 2 ^ 64 = 0 mod 2 ^ 64 ->
        mem_word 0x1000c 235213411 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x10010 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* main + 16: addi a0, sp, 0 *)
Lemma main_4 n b s :
        (conf_default s ->
        reg T.PC 0x10010 s ->
        reg T.x2 0x3fffffffd0 s ->
        mem_word 0x10010 66835 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x10)) s s'
                /\ reg T.PC 0x10014 s'
                /\ reg T.x10 0x3fffffffd0 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* main + 20: addi a1, zero, 8 *)
Lemma main_5 n b s :
        (conf_default s ->
        reg T.PC 0x10014 s ->
        mem_word 0x10014 8390035 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x11)) s s'
                /\ reg T.PC 0x10018 s'
                /\ reg T.x11 0x8 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* main + 24: addi a2, zero, 0 *)
Lemma main_6 n b s :
        (conf_default s ->
        reg T.PC 0x10018 s ->
        mem_word 0x10018 1555 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x12)) s s'
                /\ reg T.PC 0x1001c s'
                /\ reg T.x12 0x0 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

