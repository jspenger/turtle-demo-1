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

(* append + 128: bgeu t2, a1, 8 (taken) *)
Lemma append_32_t n b s x y :
        (conf_default s ->
        reg T.PC 0x11480 s ->
        reg T.x7 x s ->
        0 <= x < 2 ^ 64 ->
        reg T.x11 y s ->
        0 <= y < 2 ^ 64 ->
        y <= x ->
        mem_word 0x11480 11793507 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x11488 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 128: bgeu t2, a1, 8 (not taken) *)
Lemma append_32_n n b s x y :
        (conf_default s ->
        reg T.PC 0x11480 s ->
        reg T.x7 x s ->
        0 <= x < 2 ^ 64 ->
        reg T.x11 y s ->
        0 <= y < 2 ^ 64 ->
        x < y ->
        mem_word 0x11480 11793507 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x11484 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 132: addi a1, t2, 0 *)
Lemma append_33 n b s x :
        (conf_default s ->
        reg T.PC 0x11484 s ->
        reg T.x7 x s ->
        mem_word 0x11484 230803 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x11)) s s'
                /\ reg T.PC 0x11488 s'
                /\ reg T.x11 x s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 136: add a2, t3, t1 *)
Lemma append_34 n b s x y :
        (conf_default s ->
        reg T.PC 0x11488 s ->
        reg T.x28 x s ->
        reg T.x6 y s ->
        mem_word 0x11488 7210547 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x12)) s s'
                /\ reg T.PC 0x1148c s'
                /\ reg T.x12 (x + y) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 140: lw a0, 32(t0) *)
Lemma append_35 n b s w :
        (conf_default s ->
        reg T.PC 0x1148c s ->
        reg T.x5 0x100000 s ->
        _mem_read (st_mem s) (definitions.Z_to_bv 64 0x100020) 4 = definitions.Z_to_bv 32 w ->
        0 <= w < 2 ^ 32 ->
        mem_word 0x1148c 33727747 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x10)) s s'
                /\ reg T.PC 0x11490 s'
                /\ reg T.x10 (if w <? 2 ^ 31 then w else w - 2 ^ 32) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 144: slli a0, a0, 32 *)
Lemma append_36 n b s x :
        (conf_default s ->
        reg T.PC 0x11490 s ->
        reg T.x10 x s ->
        0 <= x < 2 ^ 64 ->
        mem_word 0x11490 33887507 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x10)) s s'
                /\ reg T.PC 0x11494 s'
                /\ reg T.x10 (x * 2 ^ 32) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 148: srli a0, a0, 32 *)
Lemma append_37 n b s x :
        (conf_default s ->
        reg T.PC 0x11494 s ->
        reg T.x10 x s ->
        0 <= x < 2 ^ 64 ->
        mem_word 0x11494 33903891 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x10)) s s'
                /\ reg T.PC 0x11498 s'
                /\ reg T.x10 (x / 2 ^ 32) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 152: lw t2, 36(t0) *)
Lemma append_38 n b s w :
        (conf_default s ->
        reg T.PC 0x11498 s ->
        reg T.x5 0x100000 s ->
        _mem_read (st_mem s) (definitions.Z_to_bv 64 0x100024) 4 = definitions.Z_to_bv 32 w ->
        0 <= w < 2 ^ 32 ->
        mem_word 0x11498 37921667 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x7)) s s'
                /\ reg T.PC 0x1149c s'
                /\ reg T.x7 (if w <? 2 ^ 31 then w else w - 2 ^ 32) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 156: slli t2, t2, 32 *)
Lemma append_39 n b s x :
        (conf_default s ->
        reg T.PC 0x1149c s ->
        reg T.x7 x s ->
        0 <= x < 2 ^ 64 ->
        mem_word 0x1149c 33788819 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x7)) s s'
                /\ reg T.PC 0x114a0 s'
                /\ reg T.x7 (x * 2 ^ 32) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

