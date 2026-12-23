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

(* main + 40: bne a0, t0, 200 (not taken) *)
Lemma main_10_n n b s x y :
        (conf_default s ->
        reg T.PC 0x10028 s ->
        reg T.x10 x s ->
        reg T.x5 y s ->
        x mod 2 ^ 64 = y mod 2 ^ 64 ->
        mem_word 0x10028 206902371 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x1002c s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* main + 44: lw s1, 0(sp) *)
Lemma main_11 n b s w :
        (conf_default s ->
        reg T.PC 0x1002c s ->
        reg T.x2 0x3fffffffd0 s ->
        _mem_read (st_mem s) (definitions.Z_to_bv 64 0x3fffffffd0) 4 = definitions.Z_to_bv 32 w ->
        mem_word 0x1002c 74883 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x9)) s s'
                /\ reg T.PC 0x10030 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* main + 48: andi s1, s1, 1023 *)
Lemma main_12 n b s x :
        (conf_default s ->
        reg T.PC 0x10030 s ->
        reg T.x9 x s ->
        0 <= x < 2 ^ 64 ->
        mem_word 0x10030 1073018003 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x9)) s s'
                /\ reg T.PC 0x10034 s'
                /\ reg T.x9 (Z.land x 1023) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* main + 52: beq s1, zero, 176 (taken) *)
Lemma main_13_t n b s x :
        (conf_default s ->
        reg T.PC 0x10034 s ->
        reg T.x9 x s ->
        x mod 2 ^ 64 = 0 mod 2 ^ 64 ->
        mem_word 0x10034 168069219 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x100e4 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

