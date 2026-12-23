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

(* flush + 64: lui ra, 20 *)
Lemma flush_16 n b s :
        (conf_default s ->
        reg T.PC 0x12040 s ->
        mem_word 0x12040 82103 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x1)) s s'
                /\ reg T.PC 0x12044 s'
                /\ reg T.x1 0x14000 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* flush + 68: jalr ra, 512(ra) *)
Lemma flush_17 n b s :
        (conf_default s ->
        reg T.PC 0x12044 s ->
        reg T.x1 0x14000 s ->
        mem_word 0x12044 536903911 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs_elp (T.R_bitvector_64 T.x1)) s s'
                /\ T.register_lookup (T.R_bitvector_1 T.elp) (st_regs s') = Values.mword_of_int 0
                /\ reg T.PC 0x14200 s'
                /\ reg T.x1 0x12048 s')%Z.
Proof.
        unfold reg. step_tac conf_intro.
Qed.

(* flush + 72: addi t1, zero, 8 *)
Lemma flush_18 n b s :
        (conf_default s ->
        reg T.PC 0x12048 s ->
        mem_word 0x12048 8389395 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x6)) s s'
                /\ reg T.PC 0x1204c s'
                /\ reg T.x6 8 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* flush + 76: bne a0, t1, 116 (taken) *)
Lemma flush_19_t n b s x y :
        (conf_default s ->
        reg T.PC 0x1204c s ->
        reg T.x10 x s ->
        reg T.x6 y s ->
        x mod 2 ^ 64 <> y mod 2 ^ 64 ->
        mem_word 0x1204c 107289187 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x120c0 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* flush + 76: bne a0, t1, 116 (not taken) *)
Lemma flush_19_n n b s x y :
        (conf_default s ->
        reg T.PC 0x1204c s ->
        reg T.x10 x s ->
        reg T.x6 y s ->
        x mod 2 ^ 64 = y mod 2 ^ 64 ->
        mem_word 0x1204c 107289187 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x12050 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* flush + 80: lui ra, 20 *)
Lemma flush_20 n b s :
        (conf_default s ->
        reg T.PC 0x12050 s ->
        mem_word 0x12050 82103 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x1)) s s'
                /\ reg T.PC 0x12054 s'
                /\ reg T.x1 0x14000 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* flush + 84: jalr ra, 768(ra) *)
Lemma flush_21 n b s :
        (conf_default s ->
        reg T.PC 0x12054 s ->
        reg T.x1 0x14000 s ->
        mem_word 0x12054 805339367 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs_elp (T.R_bitvector_64 T.x1)) s s'
                /\ T.register_lookup (T.R_bitvector_1 T.elp) (st_regs s') = Values.mword_of_int 0
                /\ reg T.PC 0x14300 s'
                /\ reg T.x1 0x12058 s')%Z.
Proof.
        unfold reg. step_tac conf_intro.
Qed.

(* flush + 88: bne a0, zero, 104 (taken) *)
Lemma flush_22_t n b s x :
        (conf_default s ->
        reg T.PC 0x12058 s ->
        reg T.x10 x s ->
        x mod 2 ^ 64 <> 0 mod 2 ^ 64 ->
        mem_word 0x12058 100996195 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x120c0 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* flush + 88: bne a0, zero, 104 (not taken) *)
Lemma flush_22_n n b s x :
        (conf_default s ->
        reg T.PC 0x12058 s ->
        reg T.x10 x s ->
        x mod 2 ^ 64 = 0 mod 2 ^ 64 ->
        mem_word 0x12058 100996195 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x1205c s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* flush + 92: lui t0, 256 *)
Lemma flush_23 n b s :
        (conf_default s ->
        reg T.PC 0x1205c s ->
        mem_word 0x1205c 1049271 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x5)) s s'
                /\ reg T.PC 0x12060 s'
                /\ reg T.x5 0x100000 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

