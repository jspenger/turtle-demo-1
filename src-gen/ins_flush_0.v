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

(* flush + 0: lui t0, 256 *)
Lemma flush_0 n b s :
        (conf_default s ->
        reg T.PC 0x12000 s ->
        mem_word 0x12000 1049271 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x5)) s s'
                /\ reg T.PC 0x12004 s'
                /\ reg T.x5 0x100000 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* flush + 4: addi t0, t0, 0 *)
Lemma flush_1 n b s x :
        (conf_default s ->
        reg T.PC 0x12004 s ->
        reg T.x5 x s ->
        mem_word 0x12004 164499 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x5)) s s'
                /\ reg T.PC 0x12008 s'
                /\ reg T.x5 x s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* flush + 8: sw ra, 24(t0) *)
Lemma flush_2 n b s v :
        (conf_default s ->
        reg T.PC 0x12008 s ->
        reg T.x5 0x100000 s ->
        reg T.x1 v s ->
        mem_word 0x12008 1223715 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC))
                        (Build_state (st_regs s)
                                (_mem_write (st_mem s) (definitions.Z_to_bv 64 0x100018) 4
                                        (definitions.Z_to_bv 32 v))) s'
                /\ reg T.PC 0x1200c s')%Z.
Proof.
        unfold reg. intros. conf_intro.
        repeat match goal with H : mem_word _ _ _ |- _ => unfold mem_word in H end.
        lazymatch goal with |- exists _, outcome _ ?s _ /\ _ => ev_base s end.
        eexists; split; [ eapply outcome_conv; [ ev | reflexivity ] | split ].
        - only_tac. all: apply only_mem; [ f_equal | only_tac ].
          all: cbn [I.WriteReq.value]. all: store_val.
        - val_tac.
Qed.

(* flush + 12: srli t1, ra, 32 *)
Lemma flush_3 n b s x :
        (conf_default s ->
        reg T.PC 0x1200c s ->
        reg T.x1 x s ->
        0 <= x < 2 ^ 64 ->
        mem_word 0x1200c 33608467 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x6)) s s'
                /\ reg T.PC 0x12010 s'
                /\ reg T.x6 (x / 2 ^ 32) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* flush + 16: sw t1, 28(t0) *)
Lemma flush_4 n b s v :
        (conf_default s ->
        reg T.PC 0x12010 s ->
        reg T.x5 0x100000 s ->
        reg T.x6 v s ->
        mem_word 0x12010 6467107 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC))
                        (Build_state (st_regs s)
                                (_mem_write (st_mem s) (definitions.Z_to_bv 64 0x10001c) 4
                                        (definitions.Z_to_bv 32 v))) s'
                /\ reg T.PC 0x12014 s')%Z.
Proof.
        unfold reg. intros. conf_intro.
        repeat match goal with H : mem_word _ _ _ |- _ => unfold mem_word in H end.
        lazymatch goal with |- exists _, outcome _ ?s _ /\ _ => ev_base s end.
        eexists; split; [ eapply outcome_conv; [ ev | reflexivity ] | split ].
        - only_tac. all: apply only_mem; [ f_equal | only_tac ].
          all: cbn [I.WriteReq.value]. all: store_val.
        - val_tac.
Qed.

(* flush + 20: lw t1, 0(t0) *)
Lemma flush_5 n b s w :
        (conf_default s ->
        reg T.PC 0x12014 s ->
        reg T.x5 0x100000 s ->
        _mem_read (st_mem s) (definitions.Z_to_bv 64 0x100000) 4 = definitions.Z_to_bv 32 w ->
        0 <= w < 2 ^ 32 ->
        mem_word 0x12014 172803 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x6)) s s'
                /\ reg T.PC 0x12018 s'
                /\ reg T.x6 (if w <? 2 ^ 31 then w else w - 2 ^ 32) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* flush + 24: addi t2, zero, 1 *)
Lemma flush_6 n b s :
        (conf_default s ->
        reg T.PC 0x12018 s ->
        mem_word 0x12018 1049491 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x7)) s s'
                /\ reg T.PC 0x1201c s'
                /\ reg T.x7 1 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* flush + 28: bne t1, t2, 164 (taken) *)
Lemma flush_7_t n b s x y :
        (conf_default s ->
        reg T.PC 0x1201c s ->
        reg T.x6 x s ->
        reg T.x7 y s ->
        x mod 2 ^ 64 <> y mod 2 ^ 64 ->
        mem_word 0x1201c 175313507 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x120c0 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* flush + 28: bne t1, t2, 164 (not taken) *)
Lemma flush_7_n n b s x y :
        (conf_default s ->
        reg T.PC 0x1201c s ->
        reg T.x6 x s ->
        reg T.x7 y s ->
        x mod 2 ^ 64 = y mod 2 ^ 64 ->
        mem_word 0x1201c 175313507 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x12020 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

