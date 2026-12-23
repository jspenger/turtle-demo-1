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

(* append + 32: lw t1, 12(t0) *)
Lemma append_8 n b s w :
        (conf_default s ->
        reg T.PC 0x11420 s ->
        reg T.x5 0x100000 s ->
        _mem_read (st_mem s) (definitions.Z_to_bv 64 0x10000c) 4 = definitions.Z_to_bv 32 w ->
        0 <= w < 2 ^ 32 ->
        mem_word 0x11420 12755715 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x6)) s s'
                /\ reg T.PC 0x11424 s'
                /\ reg T.x6 (if w <? 2 ^ 31 then w else w - 2 ^ 32) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 36: lw t2, 16(t0) *)
Lemma append_9 n b s w :
        (conf_default s ->
        reg T.PC 0x11424 s ->
        reg T.x5 0x100000 s ->
        _mem_read (st_mem s) (definitions.Z_to_bv 64 0x100010) 4 = definitions.Z_to_bv 32 w ->
        0 <= w < 2 ^ 32 ->
        mem_word 0x11424 16950147 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x7)) s s'
                /\ reg T.PC 0x11428 s'
                /\ reg T.x7 (if w <? 2 ^ 31 then w else w - 2 ^ 32) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 40: sub t2, t1, t2 *)
Lemma append_10 n b s x y :
        (conf_default s ->
        reg T.PC 0x11428 s ->
        reg T.x6 x s ->
        reg T.x7 y s ->
        mem_word 0x11428 1081279411 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x7)) s s'
                /\ reg T.PC 0x1142c s'
                /\ reg T.x7 (x - y) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 44: lui t3, 128 *)
Lemma append_11 n b s :
        (conf_default s ->
        reg T.PC 0x1142c s ->
        mem_word 0x1142c 527927 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x28)) s s'
                /\ reg T.PC 0x11430 s'
                /\ reg T.x28 0x80000 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 48: sub t2, t3, t2 *)
Lemma append_12 n b s x y :
        (conf_default s ->
        reg T.PC 0x11430 s ->
        reg T.x28 x s ->
        reg T.x7 y s ->
        mem_word 0x11430 1082000307 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x7)) s s'
                /\ reg T.PC 0x11434 s'
                /\ reg T.x7 (x - y) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 52: bltu t2, a1, 168 (taken) *)
Lemma append_13_t n b s x y :
        (conf_default s ->
        reg T.PC 0x11434 s ->
        reg T.x7 x s ->
        0 <= x < 2 ^ 64 ->
        reg T.x11 y s ->
        0 <= y < 2 ^ 64 ->
        x < y ->
        mem_word 0x11434 179561571 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x114dc s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 52: bltu t2, a1, 168 (not taken) *)
Lemma append_13_n n b s x y :
        (conf_default s ->
        reg T.PC 0x11434 s ->
        reg T.x7 x s ->
        0 <= x < 2 ^ 64 ->
        reg T.x11 y s ->
        0 <= y < 2 ^ 64 ->
        y <= x ->
        mem_word 0x11434 179561571 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x11438 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 56: add t2, t1, a1 *)
Lemma append_14 n b s x y :
        (conf_default s ->
        reg T.PC 0x11438 s ->
        reg T.x6 x s ->
        reg T.x11 y s ->
        mem_word 0x11438 11731891 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x7)) s s'
                /\ reg T.PC 0x1143c s'
                /\ reg T.x7 (x + y) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 60: lui t3, 262144 *)
Lemma append_15 n b s :
        (conf_default s ->
        reg T.PC 0x1143c s ->
        mem_word 0x1143c 1073745463 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x28)) s s'
                /\ reg T.PC 0x11440 s'
                /\ reg T.x28 0x40000000 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

