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

(* main + 236: jalr ra, 256(ra) *)
Lemma main_59 n b s :
        (conf_default s ->
        reg T.PC 0x100ec s ->
        reg T.x1 0x15000 s ->
        mem_word 0x100ec 268468455 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs_elp (T.R_bitvector_64 T.x1)) s s'
                /\ T.register_lookup (T.R_bitvector_1 T.elp) (st_regs s') = Values.mword_of_int 0
                /\ reg T.PC 0x15100 s'
                /\ reg T.x1 0x100f0 s')%Z.
Proof.
        unfold reg. step_tac conf_intro.
Qed.

(* main + 240: addi a0, zero, 1 *)
Lemma main_60 n b s :
        (conf_default s ->
        reg T.PC 0x100f0 s ->
        mem_word 0x100f0 1049875 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x10)) s s'
                /\ reg T.PC 0x100f4 s'
                /\ reg T.x10 0x1 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* main + 244: lui ra, 21 *)
Lemma main_61 n b s :
        (conf_default s ->
        reg T.PC 0x100f4 s ->
        mem_word 0x100f4 86199 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x1)) s s'
                /\ reg T.PC 0x100f8 s'
                /\ reg T.x1 0x15000 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* main + 248: jalr ra, 256(ra) *)
Lemma main_62 n b s :
        (conf_default s ->
        reg T.PC 0x100f8 s ->
        reg T.x1 0x15000 s ->
        mem_word 0x100f8 268468455 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs_elp (T.R_bitvector_64 T.x1)) s s'
                /\ T.register_lookup (T.R_bitvector_1 T.elp) (st_regs s') = Values.mword_of_int 0
                /\ reg T.PC 0x15100 s'
                /\ reg T.x1 0x100fc s')%Z.
Proof.
        unfold reg. step_tac conf_intro.
Qed.

