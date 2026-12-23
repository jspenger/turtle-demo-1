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

(* read + 32: lw t1, 20(t0) *)
Lemma read_8 n b s w :
        (conf_default s ->
        reg T.PC 0x11820 s ->
        reg T.x5 0x100000 s ->
        _mem_read (st_mem s) (definitions.Z_to_bv 64 0x100014) 4 = definitions.Z_to_bv 32 w ->
        0 <= w < 2 ^ 32 ->
        mem_word 0x11820 21144323 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x6)) s s'
                /\ reg T.PC 0x11824 s'
                /\ reg T.x6 (if w <? 2 ^ 31 then w else w - 2 ^ 32) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* read + 36: bge a2, t1, 52 (taken) *)
Lemma read_9_t n b s x y :
        (conf_default s ->
        reg T.PC 0x11824 s ->
        reg T.x12 x s ->
        - 2 ^ 63 <= x < 2 ^ 63 ->
        reg T.x6 y s ->
        - 2 ^ 63 <= y < 2 ^ 63 ->
        y <= x ->
        mem_word 0x11824 40262243 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x11858 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* read + 36: bge a2, t1, 52 (not taken) *)
Lemma read_9_n n b s x y :
        (conf_default s ->
        reg T.PC 0x11824 s ->
        reg T.x12 x s ->
        - 2 ^ 63 <= x < 2 ^ 63 ->
        reg T.x6 y s ->
        - 2 ^ 63 <= y < 2 ^ 63 ->
        x < y ->
        mem_word 0x11824 40262243 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x11828 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* read + 40: sub t1, t1, a2 *)
Lemma read_10 n b s x y :
        (conf_default s ->
        reg T.PC 0x11828 s ->
        reg T.x6 x s ->
        reg T.x12 y s ->
        mem_word 0x11828 1086522163 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x6)) s s'
                /\ reg T.PC 0x1182c s'
                /\ reg T.x6 (x - y) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* read + 44: bgeu t1, a1, 8 (taken) *)
Lemma read_11_t n b s x y :
        (conf_default s ->
        reg T.PC 0x1182c s ->
        reg T.x6 x s ->
        0 <= x < 2 ^ 64 ->
        reg T.x11 y s ->
        0 <= y < 2 ^ 64 ->
        y <= x ->
        mem_word 0x1182c 11760739 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x11834 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* read + 44: bgeu t1, a1, 8 (not taken) *)
Lemma read_11_n n b s x y :
        (conf_default s ->
        reg T.PC 0x1182c s ->
        reg T.x6 x s ->
        0 <= x < 2 ^ 64 ->
        reg T.x11 y s ->
        0 <= y < 2 ^ 64 ->
        x < y ->
        mem_word 0x1182c 11760739 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x11830 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* read + 48: addi a1, t1, 0 *)
Lemma read_12 n b s x :
        (conf_default s ->
        reg T.PC 0x11830 s ->
        reg T.x6 x s ->
        mem_word 0x11830 198035 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x11)) s s'
                /\ reg T.PC 0x11834 s'
                /\ reg T.x11 x s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* read + 52: lui t3, 128 *)
Lemma read_13 n b s :
        (conf_default s ->
        reg T.PC 0x11834 s ->
        mem_word 0x11834 527927 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x28)) s s'
                /\ reg T.PC 0x11838 s'
                /\ reg T.x28 0x80000 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* read + 56: addi t2, t3, -1 *)
Lemma read_14 n b s x :
        (conf_default s ->
        reg T.PC 0x11838 s ->
        reg T.x28 x s ->
        mem_word 0x11838 4294837139 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x7)) s s'
                /\ reg T.PC 0x1183c s'
                /\ reg T.x7 (x - 1) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* read + 60: and t1, a2, t2 *)
Lemma read_15 n b s x y :
        (conf_default s ->
        reg T.PC 0x1183c s ->
        reg T.x12 x s ->
        0 <= x < 2 ^ 64 ->
        reg T.x7 y s ->
        0 <= y < 2 ^ 64 ->
        mem_word 0x1183c 7762739 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x6)) s s'
                /\ reg T.PC 0x11840 s'
                /\ reg T.x6 (Z.land x y) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

