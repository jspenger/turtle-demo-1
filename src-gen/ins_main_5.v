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

(* main + 68: addi a2, zero, 0 *)
Lemma main_17 n b s :
        (conf_default s ->
        reg T.PC 0x10044 s ->
        mem_word 0x10044 1555 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x12)) s s'
                /\ reg T.PC 0x10048 s'
                /\ reg T.x12 0x0 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* main + 72: lui ra, 21 *)
Lemma main_18 n b s :
        (conf_default s ->
        reg T.PC 0x10048 s ->
        mem_word 0x10048 86199 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x1)) s s'
                /\ reg T.PC 0x1004c s'
                /\ reg T.x1 0x15000 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* main + 76: jalr ra, 512(ra) *)
Lemma main_19 n b s :
        (conf_default s ->
        reg T.PC 0x1004c s ->
        reg T.x1 0x15000 s ->
        mem_word 0x1004c 536903911 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs_elp (T.R_bitvector_64 T.x1)) s s'
                /\ T.register_lookup (T.R_bitvector_1 T.elp) (st_regs s') = Values.mword_of_int 0
                /\ reg T.PC 0x15200 s'
                /\ reg T.x1 0x10050 s')%Z.
Proof.
        unfold reg. step_tac conf_intro.
Qed.

(* main + 80: addi t0, zero, 8 *)
Lemma main_20 n b s :
        (conf_default s ->
        reg T.PC 0x10050 s ->
        mem_word 0x10050 8389267 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x5)) s s'
                /\ reg T.PC 0x10054 s'
                /\ reg T.x5 0x8 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

