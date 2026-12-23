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

(* main + 220: jalr ra, 1024(ra) *)
Lemma main_55 n b s :
        (conf_default s ->
        reg T.PC 0x100dc s ->
        reg T.x1 0x12000 s ->
        mem_word 0x100dc 1073774823 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs_elp (T.R_bitvector_64 T.x1)) s s'
                /\ T.register_lookup (T.R_bitvector_1 T.elp) (st_regs s') = Values.mword_of_int 0
                /\ reg T.PC 0x12400 s'
                /\ reg T.x1 0x100e0 s')%Z.
Proof.
        unfold reg. step_tac conf_intro.
Qed.

(* main + 224: jal zero, -172 *)
Lemma main_56 n b s :
        (conf_default s ->
        reg T.PC 0x100e0 s ->
        mem_word 0x100e0 4116705391 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x10034 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* main + 228: addi a0, zero, 0 *)
Lemma main_57 n b s :
        (conf_default s ->
        reg T.PC 0x100e4 s ->
        mem_word 0x100e4 1299 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x10)) s s'
                /\ reg T.PC 0x100e8 s'
                /\ reg T.x10 0x0 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* main + 232: lui ra, 21 *)
Lemma main_58 n b s :
        (conf_default s ->
        reg T.PC 0x100e8 s ->
        mem_word 0x100e8 86199 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x1)) s s'
                /\ reg T.PC 0x100ec s'
                /\ reg T.x1 0x15000 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

