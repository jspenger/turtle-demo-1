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

(* stat + 20: lui t1, 128 *)
Lemma stat_5 n b s :
        (conf_default s ->
        reg T.PC 0x12414 s ->
        mem_word 0x12414 525111 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x6)) s s'
                /\ reg T.PC 0x12418 s'
                /\ reg T.x6 0x80000 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.
