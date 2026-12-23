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

(* append + 96: sub a1, a1, t4 *)
Lemma append_24 n b s x y :
        (conf_default s ->
        reg T.PC 0x11460 s ->
        reg T.x11 x s ->
        reg T.x29 y s ->
        mem_word 0x11460 1104512435 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x11)) s s'
                /\ reg T.PC 0x11464 s'
                /\ reg T.x11 (x - y) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 100: beq a1, zero, 104 (taken) *)
Lemma append_25_t n b s x :
        (conf_default s ->
        reg T.PC 0x11464 s ->
        reg T.x11 x s ->
        x mod 2 ^ 64 = 0 mod 2 ^ 64 ->
        mem_word 0x11464 101024867 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x114cc s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 100: beq a1, zero, 104 (not taken) *)
Lemma append_25_n n b s x :
        (conf_default s ->
        reg T.PC 0x11464 s ->
        reg T.x11 x s ->
        x mod 2 ^ 64 <> 0 mod 2 ^ 64 ->
        mem_word 0x11464 101024867 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x11468 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 104: lw t1, 12(t0) *)
Lemma append_26 n b s w :
        (conf_default s ->
        reg T.PC 0x11468 s ->
        reg T.x5 0x100000 s ->
        _mem_read (st_mem s) (definitions.Z_to_bv 64 0x10000c) 4 = definitions.Z_to_bv 32 w ->
        0 <= w < 2 ^ 32 ->
        mem_word 0x11468 12755715 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x6)) s s'
                /\ reg T.PC 0x1146c s'
                /\ reg T.x6 (if w <? 2 ^ 31 then w else w - 2 ^ 32) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 108: add t1, t1, t4 *)
Lemma append_27 n b s x y :
        (conf_default s ->
        reg T.PC 0x1146c s ->
        reg T.x6 x s ->
        reg T.x29 y s ->
        mem_word 0x1146c 30606131 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x6)) s s'
                /\ reg T.PC 0x11470 s'
                /\ reg T.x6 (x + y) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 112: lui t3, 128 *)
Lemma append_28 n b s :
        (conf_default s ->
        reg T.PC 0x11470 s ->
        mem_word 0x11470 527927 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x28)) s s'
                /\ reg T.PC 0x11474 s'
                /\ reg T.x28 0x80000 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 116: addi t2, t3, -1 *)
Lemma append_29 n b s x :
        (conf_default s ->
        reg T.PC 0x11474 s ->
        reg T.x28 x s ->
        mem_word 0x11474 4294837139 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x7)) s s'
                /\ reg T.PC 0x11478 s'
                /\ reg T.x7 (x - 1) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 120: and t1, t1, t2 *)
Lemma append_30 n b s x y :
        (conf_default s ->
        reg T.PC 0x11478 s ->
        reg T.x6 x s ->
        0 <= x < 2 ^ 64 ->
        reg T.x7 y s ->
        0 <= y < 2 ^ 64 ->
        mem_word 0x11478 7566131 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x6)) s s'
                /\ reg T.PC 0x1147c s'
                /\ reg T.x6 (Z.land x y) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 124: sub t2, t3, t1 *)
Lemma append_31 n b s x y :
        (conf_default s ->
        reg T.PC 0x1147c s ->
        reg T.x28 x s ->
        reg T.x6 y s ->
        mem_word 0x1147c 1080951731 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x7)) s s'
                /\ reg T.PC 0x11480 s'
                /\ reg T.x7 (x - y) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

