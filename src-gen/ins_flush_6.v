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

(* flush + 192: addi a0, zero, -1 *)
Lemma flush_48 n b s :
        (conf_default s ->
        reg T.PC 0x120c0 s ->
        mem_word 0x120c0 4293920019 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x10)) s s'
                /\ reg T.PC 0x120c4 s'
                /\ reg T.x10 (-1) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* flush + 196: lui t0, 256 *)
Lemma flush_49 n b s :
        (conf_default s ->
        reg T.PC 0x120c4 s ->
        mem_word 0x120c4 1049271 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x5)) s s'
                /\ reg T.PC 0x120c8 s'
                /\ reg T.x5 0x100000 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* flush + 200: addi t0, t0, 0 *)
Lemma flush_50 n b s x :
        (conf_default s ->
        reg T.PC 0x120c8 s ->
        reg T.x5 x s ->
        mem_word 0x120c8 164499 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x5)) s s'
                /\ reg T.PC 0x120cc s'
                /\ reg T.x5 x s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* flush + 204: lw t1, 28(t0) *)
Lemma flush_51 n b s w :
        (conf_default s ->
        reg T.PC 0x120cc s ->
        reg T.x5 0x100000 s ->
        _mem_read (st_mem s) (definitions.Z_to_bv 64 0x10001c) 4 = definitions.Z_to_bv 32 w ->
        0 <= w < 2 ^ 32 ->
        mem_word 0x120cc 29532931 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x6)) s s'
                /\ reg T.PC 0x120d0 s'
                /\ reg T.x6 (if w <? 2 ^ 31 then w else w - 2 ^ 32) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* flush + 208: slli t1, t1, 32 *)
Lemma flush_52 n b s x :
        (conf_default s ->
        reg T.PC 0x120d0 s ->
        reg T.x6 x s ->
        0 <= x < 2 ^ 64 ->
        mem_word 0x120d0 33755923 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x6)) s s'
                /\ reg T.PC 0x120d4 s'
                /\ reg T.x6 (x * 2 ^ 32) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* flush + 212: lw ra, 24(t0) *)
Lemma flush_53 n b s w :
        (conf_default s ->
        reg T.PC 0x120d4 s ->
        reg T.x5 0x100000 s ->
        _mem_read (st_mem s) (definitions.Z_to_bv 64 0x100018) 4 = definitions.Z_to_bv 32 w ->
        0 <= w < 2 ^ 32 ->
        mem_word 0x120d4 25337987 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x1)) s s'
                /\ reg T.PC 0x120d8 s'
                /\ reg T.x1 (if w <? 2 ^ 31 then w else w - 2 ^ 32) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* flush + 216: slli ra, ra, 32 *)
Lemma flush_54 n b s x :
        (conf_default s ->
        reg T.PC 0x120d8 s ->
        reg T.x1 x s ->
        0 <= x < 2 ^ 64 ->
        mem_word 0x120d8 33591443 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x1)) s s'
                /\ reg T.PC 0x120dc s'
                /\ reg T.x1 (x * 2 ^ 32) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* flush + 220: srli ra, ra, 32 *)
Lemma flush_55 n b s x :
        (conf_default s ->
        reg T.PC 0x120dc s ->
        reg T.x1 x s ->
        0 <= x < 2 ^ 64 ->
        mem_word 0x120dc 33607827 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x1)) s s'
                /\ reg T.PC 0x120e0 s'
                /\ reg T.x1 (x / 2 ^ 32) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

