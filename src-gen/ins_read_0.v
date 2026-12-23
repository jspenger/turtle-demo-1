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

(* read + 0: lui t0, 256 *)
Lemma read_0 n b s :
        (conf_default s ->
        reg T.PC 0x11800 s ->
        mem_word 0x11800 1049271 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x5)) s s'
                /\ reg T.PC 0x11804 s'
                /\ reg T.x5 0x100000 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* read + 4: addi t0, t0, 0 *)
Lemma read_1 n b s x :
        (conf_default s ->
        reg T.PC 0x11804 s ->
        reg T.x5 x s ->
        mem_word 0x11804 164499 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x5)) s s'
                /\ reg T.PC 0x11808 s'
                /\ reg T.x5 x s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* read + 8: lw t1, 0(t0) *)
Lemma read_2 n b s w :
        (conf_default s ->
        reg T.PC 0x11808 s ->
        reg T.x5 0x100000 s ->
        _mem_read (st_mem s) (definitions.Z_to_bv 64 0x100000) 4 = definitions.Z_to_bv 32 w ->
        0 <= w < 2 ^ 32 ->
        mem_word 0x11808 172803 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x6)) s s'
                /\ reg T.PC 0x1180c s'
                /\ reg T.x6 (if w <? 2 ^ 31 then w else w - 2 ^ 32) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* read + 12: addi t2, zero, 1 *)
Lemma read_3 n b s :
        (conf_default s ->
        reg T.PC 0x1180c s ->
        mem_word 0x1180c 1049491 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x7)) s s'
                /\ reg T.PC 0x11810 s'
                /\ reg T.x7 1 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* read + 16: bne t1, t2, 72 (taken) *)
Lemma read_4_t n b s x y :
        (conf_default s ->
        reg T.PC 0x11810 s ->
        reg T.x6 x s ->
        reg T.x7 y s ->
        x mod 2 ^ 64 <> y mod 2 ^ 64 ->
        mem_word 0x11810 74650723 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x11858 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* read + 16: bne t1, t2, 72 (not taken) *)
Lemma read_4_n n b s x y :
        (conf_default s ->
        reg T.PC 0x11810 s ->
        reg T.x6 x s ->
        reg T.x7 y s ->
        x mod 2 ^ 64 = y mod 2 ^ 64 ->
        mem_word 0x11810 74650723 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x11814 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* read + 20: beq a1, zero, 68 (taken) *)
Lemma read_5_t n b s x :
        (conf_default s ->
        reg T.PC 0x11814 s ->
        reg T.x11 x s ->
        x mod 2 ^ 64 = 0 mod 2 ^ 64 ->
        mem_word 0x11814 67469923 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x11858 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* read + 20: beq a1, zero, 68 (not taken) *)
Lemma read_5_n n b s x :
        (conf_default s ->
        reg T.PC 0x11814 s ->
        reg T.x11 x s ->
        x mod 2 ^ 64 <> 0 mod 2 ^ 64 ->
        mem_word 0x11814 67469923 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x11818 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* read + 24: lw t1, 16(t0) *)
Lemma read_6 n b s w :
        (conf_default s ->
        reg T.PC 0x11818 s ->
        reg T.x5 0x100000 s ->
        _mem_read (st_mem s) (definitions.Z_to_bv 64 0x100010) 4 = definitions.Z_to_bv 32 w ->
        0 <= w < 2 ^ 32 ->
        mem_word 0x11818 16950019 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x6)) s s'
                /\ reg T.PC 0x1181c s'
                /\ reg T.x6 (if w <? 2 ^ 31 then w else w - 2 ^ 32) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* read + 28: blt a2, t1, 60 (taken) *)
Lemma read_7_t n b s x y :
        (conf_default s ->
        reg T.PC 0x1181c s ->
        reg T.x12 x s ->
        - 2 ^ 63 <= x < 2 ^ 63 ->
        reg T.x6 y s ->
        - 2 ^ 63 <= y < 2 ^ 63 ->
        x < y ->
        mem_word 0x1181c 40259171 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x11858 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* read + 28: blt a2, t1, 60 (not taken) *)
Lemma read_7_n n b s x y :
        (conf_default s ->
        reg T.PC 0x1181c s ->
        reg T.x12 x s ->
        - 2 ^ 63 <= x < 2 ^ 63 ->
        reg T.x6 y s ->
        - 2 ^ 63 <= y < 2 ^ 63 ->
        y <= x ->
        mem_word 0x1181c 40259171 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x11820 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

