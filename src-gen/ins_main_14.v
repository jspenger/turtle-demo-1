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

(* main + 192: jal zero, -140 *)
Lemma main_48 n b s :
        (conf_default s ->
        reg T.PC 0x100c0 s ->
        mem_word 0x100c0 4150259823 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x10034 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* main + 196: lui ra, 18 *)
Lemma main_49 n b s :
        (conf_default s ->
        reg T.PC 0x100c4 s ->
        mem_word 0x100c4 73911 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x1)) s s'
                /\ reg T.PC 0x100c8 s'
                /\ reg T.x1 0x12000 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* main + 200: jalr ra, 0(ra) *)
Lemma main_50 n b s :
        (conf_default s ->
        reg T.PC 0x100c8 s ->
        reg T.x1 0x12000 s ->
        mem_word 0x100c8 32999 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs_elp (T.R_bitvector_64 T.x1)) s s'
                /\ T.register_lookup (T.R_bitvector_1 T.elp) (st_regs s') = Values.mword_of_int 0
                /\ reg T.PC 0x12000 s'
                /\ reg T.x1 0x100cc s')%Z.
Proof.
        unfold reg. step_tac conf_intro.
Qed.

(* main + 204: bne a0, zero, 36 (taken) *)
Lemma main_51_t n b s x :
        (conf_default s ->
        reg T.PC 0x100cc s ->
        reg T.x10 x s ->
        x mod 2 ^ 64 <> 0 mod 2 ^ 64 ->
        mem_word 0x100cc 33886819 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x100f0 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

