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

(* main + 128: addi a0, sp, 0 *)
Lemma main_32 n b s :
        (conf_default s ->
        reg T.PC 0x10080 s ->
        reg T.x2 0x3fffffffd0 s ->
        mem_word 0x10080 66835 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x10)) s s'
                /\ reg T.PC 0x10084 s'
                /\ reg T.x10 0x3fffffffd0 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* main + 132: addi a1, zero, 8 *)
Lemma main_33 n b s :
        (conf_default s ->
        reg T.PC 0x10084 s ->
        mem_word 0x10084 8390035 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x11)) s s'
                /\ reg T.PC 0x10088 s'
                /\ reg T.x11 0x8 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* main + 136: lui ra, 17 *)
Lemma main_34 n b s :
        (conf_default s ->
        reg T.PC 0x10088 s ->
        mem_word 0x10088 69815 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x1)) s s'
                /\ reg T.PC 0x1008c s'
                /\ reg T.x1 0x11000 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* main + 140: jalr ra, 1024(ra) *)
Lemma main_35 n b s :
        (conf_default s ->
        reg T.PC 0x1008c s ->
        reg T.x1 0x11000 s ->
        mem_word 0x1008c 1073774823 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs_elp (T.R_bitvector_64 T.x1)) s s'
                /\ T.register_lookup (T.R_bitvector_1 T.elp) (st_regs s') = Values.mword_of_int 0
                /\ reg T.PC 0x11400 s'
                /\ reg T.x1 0x10090 s')%Z.
Proof.
        unfold reg. step_tac conf_intro.
Qed.

