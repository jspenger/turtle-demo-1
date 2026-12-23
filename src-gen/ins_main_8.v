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

(* main + 108: beq t0, t1, 68 (taken) *)
Lemma main_27_t n b s x y :
        (conf_default s ->
        reg T.PC 0x1006c s ->
        reg T.x5 x s ->
        reg T.x6 y s ->
        x mod 2 ^ 64 = y mod 2 ^ 64 ->
        mem_word 0x1006c 73564771 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x100b0 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* main + 108: beq t0, t1, 68 (not taken) *)
Lemma main_27_n n b s x y :
        (conf_default s ->
        reg T.PC 0x1006c s ->
        reg T.x5 x s ->
        reg T.x6 y s ->
        x mod 2 ^ 64 <> y mod 2 ^ 64 ->
        mem_word 0x1006c 73564771 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x10070 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* main + 112: addi t1, zero, 3 *)
Lemma main_28 n b s :
        (conf_default s ->
        reg T.PC 0x10070 s ->
        mem_word 0x10070 3146515 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x6)) s s'
                /\ reg T.PC 0x10074 s'
                /\ reg T.x6 0x3 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* main + 116: beq t0, t1, 80 (taken) *)
Lemma main_29_t n b s x y :
        (conf_default s ->
        reg T.PC 0x10074 s ->
        reg T.x5 x s ->
        reg T.x6 y s ->
        x mod 2 ^ 64 = y mod 2 ^ 64 ->
        mem_word 0x10074 73566307 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x100c4 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

