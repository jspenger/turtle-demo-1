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
Require Import turtle.demo.log.gen.log_tac2.

Module T := rv64d_types.

(* stat + 16: bne t1, t2, 60 (not taken) *)
Lemma stat_4_n n b s x y :
        (conf_default s ->
        reg T.PC 0x12410 s ->
        reg T.x6 x s ->
        reg T.x7 y s ->
        x mod 2 ^ 64 = y mod 2 ^ 64 ->
        mem_word 0x12410 41098851 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x12414 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.
