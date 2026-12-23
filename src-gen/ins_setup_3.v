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

(* setup + 96: lui t0, 256 *)
Lemma setup_24 n b s :
        (conf_default s ->
        reg T.PC 0x11060 s ->
        mem_word 0x11060 1049271 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x5)) s s'
                /\ reg T.PC 0x11064 s'
                /\ reg T.x5 0x100000 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* setup + 100: addi t0, t0, 0 *)
Lemma setup_25 n b s x :
        (conf_default s ->
        reg T.PC 0x11064 s ->
        reg T.x5 x s ->
        mem_word 0x11064 164499 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x5)) s s'
                /\ reg T.PC 0x11068 s'
                /\ reg T.x5 x s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* setup + 104: lw t1, 4(t0) *)
Lemma setup_26 n b s w :
        (conf_default s ->
        reg T.PC 0x11068 s ->
        reg T.x5 0x100000 s ->
        _mem_read (st_mem s) (definitions.Z_to_bv 64 0x100004) 4 = definitions.Z_to_bv 32 w ->
        0 <= w < 2 ^ 32 ->
        mem_word 0x11068 4367107 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x6)) s s'
                /\ reg T.PC 0x1106c s'
                /\ reg T.x6 (if w <? 2 ^ 31 then w else w - 2 ^ 32) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* setup + 108: slli a2, t1, 3 *)
Lemma setup_27 n b s x :
        (conf_default s ->
        reg T.PC 0x1106c s ->
        reg T.x6 x s ->
        0 <= x < 2 ^ 64 ->
        mem_word 0x1106c 3347987 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x12)) s s'
                /\ reg T.PC 0x11070 s'
                /\ reg T.x12 (x * 2 ^ 3) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* setup + 112: addi a2, a2, 8 *)
Lemma setup_28 n b s x :
        (conf_default s ->
        reg T.PC 0x11070 s ->
        reg T.x12 x s ->
        mem_word 0x11070 8783379 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x12)) s s'
                /\ reg T.PC 0x11074 s'
                /\ reg T.x12 (x + 8) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* setup + 116: addi a0, t0, 16 *)
Lemma setup_29 n b s x :
        (conf_default s ->
        reg T.PC 0x11074 s ->
        reg T.x5 x s ->
        mem_word 0x11074 16942355 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x10)) s s'
                /\ reg T.PC 0x11078 s'
                /\ reg T.x10 (x + 16) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* setup + 120: addi a1, zero, 8 *)
Lemma setup_30 n b s :
        (conf_default s ->
        reg T.PC 0x11078 s ->
        mem_word 0x11078 8390035 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x11)) s s'
                /\ reg T.PC 0x1107c s'
                /\ reg T.x11 8 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* setup + 124: lui ra, 20 *)
Lemma setup_31 n b s :
        (conf_default s ->
        reg T.PC 0x1107c s ->
        mem_word 0x1107c 82103 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x1)) s s'
                /\ reg T.PC 0x11080 s'
                /\ reg T.x1 0x14000 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

