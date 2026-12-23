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

(* stat + 56: lw t1, 12(t0) *)
Lemma stat_14 n b s w :
        (conf_default s ->
        reg T.PC 0x12438 s ->
        reg T.x5 0x100000 s ->
        _mem_read (st_mem s) (definitions.Z_to_bv 64 0x10000c) 4 = definitions.Z_to_bv 32 w ->
        0 <= w < 2 ^ 32 ->
        mem_word 0x12438 12755715 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x6)) s s'
                /\ reg T.PC 0x1243c s'
                /\ reg T.x6 (if w <? 2 ^ 31 then w else w - 2 ^ 32) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.
