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

(* flush + 32: addi t1, zero, 2 *)
Lemma flush_8 n b s :
        (conf_default s ->
        reg T.PC 0x12020 s ->
        mem_word 0x12020 2097939 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x6)) s s'
                /\ reg T.PC 0x12024 s'
                /\ reg T.x6 2 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* flush + 36: sw t1, 0(t0) *)
Lemma flush_9 n b s v :
        (conf_default s ->
        reg T.PC 0x12024 s ->
        reg T.x5 0x100000 s ->
        reg T.x6 v s ->
        mem_word 0x12024 6463523 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC))
                        (Build_state (st_regs s)
                                (_mem_write (st_mem s) (definitions.Z_to_bv 64 0x100000) 4
                                        (definitions.Z_to_bv 32 v))) s'
                /\ reg T.PC 0x12028 s')%Z.
Proof.
        unfold reg. intros. conf_intro.
        repeat match goal with H : mem_word _ _ _ |- _ => unfold mem_word in H end.
        lazymatch goal with |- exists _, outcome _ ?s _ /\ _ => ev_base s end.
        eexists; split; [ eapply outcome_conv; [ ev | reflexivity ] | split ].
        - only_tac. all: apply only_mem; [ f_equal | only_tac ].
          all: cbn [I.WriteReq.value]. all: store_val.
        - val_tac.
Qed.

(* flush + 40: lw t1, 4(t0) *)
Lemma flush_10 n b s w :
        (conf_default s ->
        reg T.PC 0x12028 s ->
        reg T.x5 0x100000 s ->
        _mem_read (st_mem s) (definitions.Z_to_bv 64 0x100004) 4 = definitions.Z_to_bv 32 w ->
        0 <= w < 2 ^ 32 ->
        mem_word 0x12028 4367107 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x6)) s s'
                /\ reg T.PC 0x1202c s'
                /\ reg T.x6 (if w <? 2 ^ 31 then w else w - 2 ^ 32) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* flush + 44: slli t1, t1, 3 *)
Lemma flush_11 n b s x :
        (conf_default s ->
        reg T.PC 0x1202c s ->
        reg T.x6 x s ->
        0 <= x < 2 ^ 64 ->
        mem_word 0x1202c 3347219 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x6)) s s'
                /\ reg T.PC 0x12030 s'
                /\ reg T.x6 (x * 2 ^ 3) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* flush + 48: addi a2, zero, 16 *)
Lemma flush_12 n b s :
        (conf_default s ->
        reg T.PC 0x12030 s ->
        mem_word 0x12030 16778771 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x12)) s s'
                /\ reg T.PC 0x12034 s'
                /\ reg T.x12 16 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* flush + 52: sub a2, a2, t1 *)
Lemma flush_13 n b s x y :
        (conf_default s ->
        reg T.PC 0x12034 s ->
        reg T.x12 x s ->
        reg T.x6 y s ->
        mem_word 0x12034 1080428083 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x12)) s s'
                /\ reg T.PC 0x12038 s'
                /\ reg T.x12 (x - y) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* flush + 56: addi a0, t0, 8 *)
Lemma flush_14 n b s x :
        (conf_default s ->
        reg T.PC 0x12038 s ->
        reg T.x5 x s ->
        mem_word 0x12038 8553747 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x10)) s s'
                /\ reg T.PC 0x1203c s'
                /\ reg T.x10 (x + 8) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* flush + 60: addi a1, zero, 8 *)
Lemma flush_15 n b s :
        (conf_default s ->
        reg T.PC 0x1203c s ->
        mem_word 0x1203c 8390035 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x11)) s s'
                /\ reg T.PC 0x12040 s'
                /\ reg T.x11 8 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

