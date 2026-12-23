(* SPDX-License-Identifier: NoAssertionLicense *)
(* GENERATED_BY_AI: CLAUDE_FABLE_5_2 OR OPUS_5_5 *)

(* The steps of main into tl_log_setup and back (copies of ins_main_0). *)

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

(* main + 0: addi sp, sp, -48 *)
Lemma ntm_0 n b s :
        (conf_default s ->
        reg T.PC 0x10000 s ->
        reg T.x2 0x4000000000 s ->
        mem_word 0x10000 4244701459 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x2)) s s'
                /\ reg T.PC 0x10004 s'
                /\ reg T.x2 0x3fffffffd0 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* main + 4: lui ra, 17 *)
Lemma ntm_1 n b s :
        (conf_default s ->
        reg T.PC 0x10004 s ->
        mem_word 0x10004 69815 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x1)) s s'
                /\ reg T.PC 0x10008 s'
                /\ reg T.x1 0x11000 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* main + 8: jalr ra, 0(ra) *)
Lemma ntm_2 n b s :
        (conf_default s ->
        reg T.PC 0x10008 s ->
        reg T.x1 0x11000 s ->
        mem_word 0x10008 32999 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs_elp (T.R_bitvector_64 T.x1)) s s'
                /\ T.register_lookup (T.R_bitvector_1 T.elp) (st_regs s') = Values.mword_of_int 0
                /\ reg T.PC 0x11000 s'
                /\ reg T.x1 0x1000c s')%Z.
Proof.
        unfold reg. step_tac conf_intro.
Qed.

(* main + 12: bne a0, zero, 228 (taken) *)
Lemma ntm_3_t n b s x :
        (conf_default s ->
        reg T.PC 0x1000c s ->
        reg T.x10 x s ->
        x mod 2 ^ 64 <> 0 mod 2 ^ 64 ->
        mem_word 0x1000c 235213411 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x100f0 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.
