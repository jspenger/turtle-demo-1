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

(* main + 160: andi a2, a2, 1023 *)
Lemma main_40 n b s x :
        (conf_default s ->
        reg T.PC 0x100a0 s ->
        reg T.x12 x s ->
        0 <= x < 2 ^ 64 ->
        mem_word 0x100a0 1073116691 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x12)) s s'
                /\ reg T.PC 0x100a4 s'
                /\ reg T.x12 (Z.land x 1023) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* main + 164: lui ra, 18 *)
Lemma main_41 n b s :
        (conf_default s ->
        reg T.PC 0x100a4 s ->
        mem_word 0x100a4 73911 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x1)) s s'
                /\ reg T.PC 0x100a8 s'
                /\ reg T.x1 0x12000 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* main + 168: jalr ra, -2048(ra) *)
Lemma main_42 n b s :
        (conf_default s ->
        reg T.PC 0x100a8 s ->
        reg T.x1 0x12000 s ->
        mem_word 0x100a8 2147516647 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs_elp (T.R_bitvector_64 T.x1)) s s'
                /\ T.register_lookup (T.R_bitvector_1 T.elp) (st_regs s') = Values.mword_of_int 0
                /\ reg T.PC 0x11800 s'
                /\ reg T.x1 0x100ac s')%Z.
Proof.
        unfold reg. step_tac conf_intro.
Qed.

(* main + 172: jal zero, -120 *)
Lemma main_43 n b s :
        (conf_default s ->
        reg T.PC 0x100ac s ->
        mem_word 0x100ac 4171231343 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x10034 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

