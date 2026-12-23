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

(* read + 64: sub t2, t3, t1 *)
Lemma read_16 n b s x y :
        (conf_default s ->
        reg T.PC 0x11840 s ->
        reg T.x28 x s ->
        reg T.x6 y s ->
        mem_word 0x11840 1080951731 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x7)) s s'
                /\ reg T.PC 0x11844 s'
                /\ reg T.x7 (x - y) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* read + 68: bgeu t2, a1, 8 (taken) *)
Lemma read_17_t n b s x y :
        (conf_default s ->
        reg T.PC 0x11844 s ->
        reg T.x7 x s ->
        0 <= x < 2 ^ 64 ->
        reg T.x11 y s ->
        0 <= y < 2 ^ 64 ->
        y <= x ->
        mem_word 0x11844 11793507 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x1184c s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* read + 68: bgeu t2, a1, 8 (not taken) *)
Lemma read_17_n n b s x y :
        (conf_default s ->
        reg T.PC 0x11844 s ->
        reg T.x7 x s ->
        0 <= x < 2 ^ 64 ->
        reg T.x11 y s ->
        0 <= y < 2 ^ 64 ->
        x < y ->
        mem_word 0x11844 11793507 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x11848 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* read + 72: addi a1, t2, 0 *)
Lemma read_18 n b s x :
        (conf_default s ->
        reg T.PC 0x11848 s ->
        reg T.x7 x s ->
        mem_word 0x11848 230803 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x11)) s s'
                /\ reg T.PC 0x1184c s'
                /\ reg T.x11 x s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* read + 76: add a2, t3, t1 *)
Lemma read_19 n b s x y :
        (conf_default s ->
        reg T.PC 0x1184c s ->
        reg T.x28 x s ->
        reg T.x6 y s ->
        mem_word 0x1184c 7210547 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x12)) s s'
                /\ reg T.PC 0x11850 s'
                /\ reg T.x12 (x + y) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* read + 80: lui t0, 20 *)
Lemma read_20 n b s :
        (conf_default s ->
        reg T.PC 0x11850 s ->
        mem_word 0x11850 82615 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x5)) s s'
                /\ reg T.PC 0x11854 s'
                /\ reg T.x5 0x14000 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* read + 84: jalr zero, 256(t0) *)
Lemma read_21 n b s :
        (conf_default s ->
        reg T.PC 0x11854 s ->
        reg T.x5 0x14000 s ->
        mem_word 0x11854 268599399 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs_elp (T.R_bitvector_64 T.PC)) s s'
                /\ T.register_lookup (T.R_bitvector_1 T.elp) (st_regs s') = Values.mword_of_int 0
                /\ reg T.PC 0x14100 s')%Z.
Proof.
        unfold reg. step_tac conf_intro.
Qed.

(* read + 88: addi a0, zero, -1 *)
Lemma read_22 n b s :
        (conf_default s ->
        reg T.PC 0x11858 s ->
        mem_word 0x11858 4293920019 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x10)) s s'
                /\ reg T.PC 0x1185c s'
                /\ reg T.x10 (-1) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* read + 92: jalr zero, 0(ra) *)
Lemma read_23 n b s r :
        (conf_default s ->
        reg T.PC 0x1185c s ->
        reg T.x1 r s ->
        r mod 2 = 0 ->
        mem_word 0x1185c 32871 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs_elp (T.R_bitvector_64 T.PC)) s s'
                /\ T.register_lookup (T.R_bitvector_1 T.elp) (st_regs s') = Values.mword_of_int 0
                /\ reg T.PC r s')%Z.
Proof.
        intros Hi Hpc Hra Hr Hm. unfold reg in *. conf_intro. unfold mem_word in Hm.
        ev_base s. eexists; split.
        - eapply outcome_conv; [ev | reflexivity].
        - split; [only_tac |]. split; [step_value | ret_pc Hr].
Qed.

