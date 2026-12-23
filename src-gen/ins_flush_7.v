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

(* flush + 224: or ra, ra, t1 *)
Lemma flush_56 n b s x y :
        (conf_default s ->
        reg T.PC 0x120e0 s ->
        reg T.x1 x s ->
        0 <= x < 2 ^ 64 ->
        reg T.x6 y s ->
        0 <= y < 2 ^ 64 ->
        mem_word 0x120e0 6348979 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x1)) s s'
                /\ reg T.PC 0x120e4 s'
                /\ reg T.x1 (Z.lor x y) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* flush + 228: jalr zero, 0(ra) *)
Lemma flush_57 n b s r :
        (conf_default s ->
        reg T.PC 0x120e4 s ->
        reg T.x1 r s ->
        r mod 2 = 0 ->
        mem_word 0x120e4 32871 s ->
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

