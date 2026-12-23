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

(* main + 28: lui ra, 21 *)
Lemma main_7 n b s :
        (conf_default s ->
        reg T.PC 0x1001c s ->
        mem_word 0x1001c 86199 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x1)) s s'
                /\ reg T.PC 0x10020 s'
                /\ reg T.x1 0x15000 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* main + 32: jalr ra, 512(ra) *)
Lemma main_8 n b s :
        (conf_default s ->
        reg T.PC 0x10020 s ->
        reg T.x1 0x15000 s ->
        mem_word 0x10020 536903911 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs_elp (T.R_bitvector_64 T.x1)) s s'
                /\ T.register_lookup (T.R_bitvector_1 T.elp) (st_regs s') = Values.mword_of_int 0
                /\ reg T.PC 0x15200 s'
                /\ reg T.x1 0x10024 s')%Z.
Proof.
        unfold reg. step_tac conf_intro.
Qed.

(* main + 36: addi t0, zero, 8 *)
Lemma main_9 n b s :
        (conf_default s ->
        reg T.PC 0x10024 s ->
        mem_word 0x10024 8389267 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x5)) s s'
                /\ reg T.PC 0x10028 s'
                /\ reg T.x5 0x8 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* main + 40: bne a0, t0, 200 (taken) *)
Lemma main_10_t n b s x y :
        (conf_default s ->
        reg T.PC 0x10028 s ->
        reg T.x10 x s ->
        reg T.x5 y s ->
        x mod 2 ^ 64 <> y mod 2 ^ 64 ->
        mem_word 0x10028 206902371 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x100f0 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

