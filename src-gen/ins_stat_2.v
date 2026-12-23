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

(* stat + 64: sw zero, 28(a0) *)
Lemma stat_16 n b s a :
        (conf_default s ->
        reg T.PC 0x12440 s ->
        reg T.x10 a s ->
        (0x100000 <= a <= 0x100000 + 0x100000 - 32
                \/ 0x3ffffff000 <= a <= 0x3ffffff000 + 4096 - 32) ->
        a mod 4 = 0 ->
        mem_word 0x12440 339491 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC))
                        (Build_state (st_regs s)
                                (_mem_write (st_mem s) (definitions.Z_to_bv 64 (a + 28)) 4
                                        (definitions.Z_to_bv 32 0))) s'
                /\ reg T.PC 0x12444 s')%Z.
Proof.
        unfold reg. intros. conf_intro.
        repeat match goal with H : mem_word _ _ _ |- _ => unfold mem_word in H end.
        match goal with H : (0x100000 <= _ <= _)%Z \/ _ |- _ => destruct H end; store_sym2.
Qed.

(* stat + 68: addi a0, zero, 0 *)
Lemma stat_17 n b s :
        (conf_default s ->
        reg T.PC 0x12444 s ->
        mem_word 0x12444 1299 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x10)) s s'
                /\ reg T.PC 0x12448 s'
                /\ reg T.x10 0 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* stat + 72: jalr zero, 0(ra) *)
Lemma stat_18 n b s r :
        (conf_default s ->
        reg T.PC 0x12448 s ->
        reg T.x1 r s ->
        r mod 2 = 0 ->
        mem_word 0x12448 32871 s ->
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

(* stat + 76: addi a0, zero, -1 *)
Lemma stat_19 n b s :
        (conf_default s ->
        reg T.PC 0x1244c s ->
        mem_word 0x1244c 4293920019 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x10)) s s'
                /\ reg T.PC 0x12450 s'
                /\ reg T.x10 (-1) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* stat + 80: jalr zero, 0(ra) *)
Lemma stat_20 n b s r :
        (conf_default s ->
        reg T.PC 0x12450 s ->
        reg T.x1 r s ->
        r mod 2 = 0 ->
        mem_word 0x12450 32871 s ->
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

