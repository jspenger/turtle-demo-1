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

(* setup + 64: addi a0, a0, 0 *)
Lemma setup_16 n b s x :
        (conf_default s ->
        reg T.PC 0x11040 s ->
        reg T.x10 x s ->
        mem_word 0x11040 328979 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x10)) s s'
                /\ reg T.PC 0x11044 s'
                /\ reg T.x10 x s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* setup + 68: addi a0, a0, 4 *)
Lemma setup_17 n b s x :
        (conf_default s ->
        reg T.PC 0x11044 s ->
        reg T.x10 x s ->
        mem_word 0x11044 4523283 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x10)) s s'
                /\ reg T.PC 0x11048 s'
                /\ reg T.x10 (x + 4) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* setup + 72: addi a1, zero, 1 *)
Lemma setup_18 n b s :
        (conf_default s ->
        reg T.PC 0x11048 s ->
        mem_word 0x11048 1050003 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x11)) s s'
                /\ reg T.PC 0x1104c s'
                /\ reg T.x11 1 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* setup + 76: addi a2, zero, 0 *)
Lemma setup_19 n b s :
        (conf_default s ->
        reg T.PC 0x1104c s ->
        mem_word 0x1104c 1555 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x12)) s s'
                /\ reg T.PC 0x11050 s'
                /\ reg T.x12 0 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* setup + 80: lui ra, 20 *)
Lemma setup_20 n b s :
        (conf_default s ->
        reg T.PC 0x11050 s ->
        mem_word 0x11050 82103 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x1)) s s'
                /\ reg T.PC 0x11054 s'
                /\ reg T.x1 0x14000 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* setup + 84: jalr ra, 256(ra) *)
Lemma setup_21 n b s :
        (conf_default s ->
        reg T.PC 0x11054 s ->
        reg T.x1 0x14000 s ->
        mem_word 0x11054 268468455 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs_elp (T.R_bitvector_64 T.x1)) s s'
                /\ T.register_lookup (T.R_bitvector_1 T.elp) (st_regs s') = Values.mword_of_int 0
                /\ reg T.PC 0x14100 s'
                /\ reg T.x1 0x11058 s')%Z.
Proof.
        unfold reg. step_tac conf_intro.
Qed.

(* setup + 88: addi t1, zero, 1 *)
Lemma setup_22 n b s :
        (conf_default s ->
        reg T.PC 0x11058 s ->
        mem_word 0x11058 1049363 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x6)) s s'
                /\ reg T.PC 0x1105c s'
                /\ reg T.x6 1 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* setup + 92: bne a0, t1, 88 (taken) *)
Lemma setup_23_t n b s x y :
        (conf_default s ->
        reg T.PC 0x1105c s ->
        reg T.x10 x s ->
        reg T.x6 y s ->
        x mod 2 ^ 64 <> y mod 2 ^ 64 ->
        mem_word 0x1105c 73735267 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x110b4 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* setup + 92: bne a0, t1, 88 (not taken) *)
Lemma setup_23_n n b s x y :
        (conf_default s ->
        reg T.PC 0x1105c s ->
        reg T.x10 x s ->
        reg T.x6 y s ->
        x mod 2 ^ 64 = y mod 2 ^ 64 ->
        mem_word 0x1105c 73735267 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x11060 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

