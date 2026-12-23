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

(* setup + 192: lw t1, 28(t0) *)
Lemma setup_48 n b s w :
        (conf_default s ->
        reg T.PC 0x110c0 s ->
        reg T.x5 0x100000 s ->
        _mem_read (st_mem s) (definitions.Z_to_bv 64 0x10001c) 4 = definitions.Z_to_bv 32 w ->
        0 <= w < 2 ^ 32 ->
        mem_word 0x110c0 29532931 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x6)) s s'
                /\ reg T.PC 0x110c4 s'
                /\ reg T.x6 (if w <? 2 ^ 31 then w else w - 2 ^ 32) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* setup + 196: slli t1, t1, 32 *)
Lemma setup_49 n b s x :
        (conf_default s ->
        reg T.PC 0x110c4 s ->
        reg T.x6 x s ->
        0 <= x < 2 ^ 64 ->
        mem_word 0x110c4 33755923 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x6)) s s'
                /\ reg T.PC 0x110c8 s'
                /\ reg T.x6 (x * 2 ^ 32) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* setup + 200: lw ra, 24(t0) *)
Lemma setup_50 n b s w :
        (conf_default s ->
        reg T.PC 0x110c8 s ->
        reg T.x5 0x100000 s ->
        _mem_read (st_mem s) (definitions.Z_to_bv 64 0x100018) 4 = definitions.Z_to_bv 32 w ->
        0 <= w < 2 ^ 32 ->
        mem_word 0x110c8 25337987 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x1)) s s'
                /\ reg T.PC 0x110cc s'
                /\ reg T.x1 (if w <? 2 ^ 31 then w else w - 2 ^ 32) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* setup + 204: slli ra, ra, 32 *)
Lemma setup_51 n b s x :
        (conf_default s ->
        reg T.PC 0x110cc s ->
        reg T.x1 x s ->
        0 <= x < 2 ^ 64 ->
        mem_word 0x110cc 33591443 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x1)) s s'
                /\ reg T.PC 0x110d0 s'
                /\ reg T.x1 (x * 2 ^ 32) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* setup + 208: srli ra, ra, 32 *)
Lemma setup_52 n b s x :
        (conf_default s ->
        reg T.PC 0x110d0 s ->
        reg T.x1 x s ->
        0 <= x < 2 ^ 64 ->
        mem_word 0x110d0 33607827 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x1)) s s'
                /\ reg T.PC 0x110d4 s'
                /\ reg T.x1 (x / 2 ^ 32) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* setup + 212: or ra, ra, t1 *)
Lemma setup_53 n b s x y :
        (conf_default s ->
        reg T.PC 0x110d4 s ->
        reg T.x1 x s ->
        0 <= x < 2 ^ 64 ->
        reg T.x6 y s ->
        0 <= y < 2 ^ 64 ->
        mem_word 0x110d4 6348979 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x1)) s s'
                /\ reg T.PC 0x110d8 s'
                /\ reg T.x1 (Z.lor x y) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* setup + 216: jalr zero, 0(ra) *)
Lemma setup_54 n b s r :
        (conf_default s ->
        reg T.PC 0x110d8 s ->
        reg T.x1 r s ->
        r mod 2 = 0 ->
        mem_word 0x110d8 32871 s ->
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

