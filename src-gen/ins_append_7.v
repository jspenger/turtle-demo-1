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

(* append + 224: lui t0, 256 *)
Lemma append_56 n b s :
        (conf_default s ->
        reg T.PC 0x114e0 s ->
        mem_word 0x114e0 1049271 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x5)) s s'
                /\ reg T.PC 0x114e4 s'
                /\ reg T.x5 0x100000 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 228: addi t0, t0, 0 *)
Lemma append_57 n b s x :
        (conf_default s ->
        reg T.PC 0x114e4 s ->
        reg T.x5 x s ->
        mem_word 0x114e4 164499 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x5)) s s'
                /\ reg T.PC 0x114e8 s'
                /\ reg T.x5 x s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 232: lw t1, 28(t0) *)
Lemma append_58 n b s w :
        (conf_default s ->
        reg T.PC 0x114e8 s ->
        reg T.x5 0x100000 s ->
        _mem_read (st_mem s) (definitions.Z_to_bv 64 0x10001c) 4 = definitions.Z_to_bv 32 w ->
        0 <= w < 2 ^ 32 ->
        mem_word 0x114e8 29532931 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x6)) s s'
                /\ reg T.PC 0x114ec s'
                /\ reg T.x6 (if w <? 2 ^ 31 then w else w - 2 ^ 32) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 236: slli t1, t1, 32 *)
Lemma append_59 n b s x :
        (conf_default s ->
        reg T.PC 0x114ec s ->
        reg T.x6 x s ->
        0 <= x < 2 ^ 64 ->
        mem_word 0x114ec 33755923 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x6)) s s'
                /\ reg T.PC 0x114f0 s'
                /\ reg T.x6 (x * 2 ^ 32) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 240: lw ra, 24(t0) *)
Lemma append_60 n b s w :
        (conf_default s ->
        reg T.PC 0x114f0 s ->
        reg T.x5 0x100000 s ->
        _mem_read (st_mem s) (definitions.Z_to_bv 64 0x100018) 4 = definitions.Z_to_bv 32 w ->
        0 <= w < 2 ^ 32 ->
        mem_word 0x114f0 25337987 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x1)) s s'
                /\ reg T.PC 0x114f4 s'
                /\ reg T.x1 (if w <? 2 ^ 31 then w else w - 2 ^ 32) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 244: slli ra, ra, 32 *)
Lemma append_61 n b s x :
        (conf_default s ->
        reg T.PC 0x114f4 s ->
        reg T.x1 x s ->
        0 <= x < 2 ^ 64 ->
        mem_word 0x114f4 33591443 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x1)) s s'
                /\ reg T.PC 0x114f8 s'
                /\ reg T.x1 (x * 2 ^ 32) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 248: srli ra, ra, 32 *)
Lemma append_62 n b s x :
        (conf_default s ->
        reg T.PC 0x114f8 s ->
        reg T.x1 x s ->
        0 <= x < 2 ^ 64 ->
        mem_word 0x114f8 33607827 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x1)) s s'
                /\ reg T.PC 0x114fc s'
                /\ reg T.x1 (x / 2 ^ 32) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 252: or ra, ra, t1 *)
Lemma append_63 n b s x y :
        (conf_default s ->
        reg T.PC 0x114fc s ->
        reg T.x1 x s ->
        0 <= x < 2 ^ 64 ->
        reg T.x6 y s ->
        0 <= y < 2 ^ 64 ->
        mem_word 0x114fc 6348979 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x1)) s s'
                /\ reg T.PC 0x11500 s'
                /\ reg T.x1 (Z.lor x y) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

