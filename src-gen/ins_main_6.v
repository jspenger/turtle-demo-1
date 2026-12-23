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

(* main + 84: bne a0, t0, 156 (taken) *)
Lemma main_21_t n b s x y :
        (conf_default s ->
        reg T.PC 0x10054 s ->
        reg T.x10 x s ->
        reg T.x5 y s ->
        x mod 2 ^ 64 <> y mod 2 ^ 64 ->
        mem_word 0x10054 139796067 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x100f0 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* main + 84: bne a0, t0, 156 (not taken) *)
Lemma main_21_n n b s x y :
        (conf_default s ->
        reg T.PC 0x10054 s ->
        reg T.x10 x s ->
        reg T.x5 y s ->
        x mod 2 ^ 64 = y mod 2 ^ 64 ->
        mem_word 0x10054 139796067 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x10058 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* main + 88: lw t0, 0(sp) *)
Lemma main_22 n b s w :
        (conf_default s ->
        reg T.PC 0x10058 s ->
        reg T.x2 0x3fffffffd0 s ->
        _mem_read (st_mem s) (definitions.Z_to_bv 64 0x3fffffffd0) 4 = definitions.Z_to_bv 32 w ->
        mem_word 0x10058 74371 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x5)) s s'
                /\ reg T.PC 0x1005c s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* main + 92: andi t0, t0, 7 *)
Lemma main_23 n b s x :
        (conf_default s ->
        reg T.PC 0x1005c s ->
        reg T.x5 x s ->
        0 <= x < 2 ^ 64 ->
        mem_word 0x1005c 7533203 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x5)) s s'
                /\ reg T.PC 0x10060 s'
                /\ reg T.x5 (Z.land x 7) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

