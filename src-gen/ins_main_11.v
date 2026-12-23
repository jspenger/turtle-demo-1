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

(* main + 144: jal zero, -92 *)
Lemma main_36 n b s :
        (conf_default s ->
        reg T.PC 0x10090 s ->
        mem_word 0x10090 4200591471 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x10034 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* main + 148: addi a0, sp, 8 *)
Lemma main_37 n b s :
        (conf_default s ->
        reg T.PC 0x10094 s ->
        reg T.x2 0x3fffffffd0 s ->
        mem_word 0x10094 8455443 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x10)) s s'
                /\ reg T.PC 0x10098 s'
                /\ reg T.x10 0x3fffffffd8 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* main + 152: addi a1, zero, 8 *)
Lemma main_38 n b s :
        (conf_default s ->
        reg T.PC 0x10098 s ->
        mem_word 0x10098 8390035 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x11)) s s'
                /\ reg T.PC 0x1009c s'
                /\ reg T.x11 0x8 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* main + 156: lw a2, 4(sp) *)
Lemma main_39 n b s w :
        (conf_default s ->
        reg T.PC 0x1009c s ->
        reg T.x2 0x3fffffffd0 s ->
        _mem_read (st_mem s) (definitions.Z_to_bv 64 0x3fffffffd4) 4 = definitions.Z_to_bv 32 w ->
        mem_word 0x1009c 4269571 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x12)) s s'
                /\ reg T.PC 0x100a0 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

