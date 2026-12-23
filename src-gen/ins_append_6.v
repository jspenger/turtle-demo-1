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

(* append + 192: add t4, t4, a0 *)
Lemma append_48 n b s x y :
        (conf_default s ->
        reg T.PC 0x114c0 s ->
        reg T.x29 x s ->
        reg T.x10 y s ->
        mem_word 0x114c0 11439795 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x29)) s s'
                /\ reg T.PC 0x114c4 s'
                /\ reg T.x29 (x + y) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 196: sw t4, 44(t0) *)
Lemma append_49 n b s v :
        (conf_default s ->
        reg T.PC 0x114c4 s ->
        reg T.x5 0x100000 s ->
        reg T.x29 v s ->
        mem_word 0x114c4 64136739 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC))
                        (Build_state (st_regs s)
                                (_mem_write (st_mem s) (definitions.Z_to_bv 64 0x10002c) 4
                                        (definitions.Z_to_bv 32 v))) s'
                /\ reg T.PC 0x114c8 s')%Z.
Proof.
        unfold reg. intros. conf_intro.
        repeat match goal with H : mem_word _ _ _ |- _ => unfold mem_word in H end.
        lazymatch goal with |- exists _, outcome _ ?s _ /\ _ => ev_base s end.
        eexists; split; [ eapply outcome_conv; [ ev | reflexivity ] | split ].
        - only_tac. all: apply only_mem; [ f_equal | only_tac ].
          all: cbn [I.WriteReq.value]. all: store_val.
        - val_tac.
Qed.

(* append + 200: jal zero, -112 *)
Lemma append_50 n b s :
        (conf_default s ->
        reg T.PC 0x114c8 s ->
        mem_word 0x114c8 4179619951 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x11458 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 204: lw a0, 12(t0) *)
Lemma append_51 n b s w :
        (conf_default s ->
        reg T.PC 0x114cc s ->
        reg T.x5 0x100000 s ->
        _mem_read (st_mem s) (definitions.Z_to_bv 64 0x10000c) 4 = definitions.Z_to_bv 32 w ->
        0 <= w < 2 ^ 32 ->
        mem_word 0x114cc 12756227 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x10)) s s'
                /\ reg T.PC 0x114d0 s'
                /\ reg T.x10 (if w <? 2 ^ 31 then w else w - 2 ^ 32) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 208: add a0, a0, t4 *)
Lemma append_52 n b s x y :
        (conf_default s ->
        reg T.PC 0x114d0 s ->
        reg T.x10 x s ->
        reg T.x29 y s ->
        mem_word 0x114d0 30737715 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x10)) s s'
                /\ reg T.PC 0x114d4 s'
                /\ reg T.x10 (x + y) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 212: sw a0, 12(t0) *)
Lemma append_53 n b s v :
        (conf_default s ->
        reg T.PC 0x114d4 s ->
        reg T.x5 0x100000 s ->
        reg T.x10 v s ->
        mem_word 0x114d4 10659363 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC))
                        (Build_state (st_regs s)
                                (_mem_write (st_mem s) (definitions.Z_to_bv 64 0x10000c) 4
                                        (definitions.Z_to_bv 32 v))) s'
                /\ reg T.PC 0x114d8 s')%Z.
Proof.
        unfold reg. intros. conf_intro.
        repeat match goal with H : mem_word _ _ _ |- _ => unfold mem_word in H end.
        lazymatch goal with |- exists _, outcome _ ?s _ /\ _ => ev_base s end.
        eexists; split; [ eapply outcome_conv; [ ev | reflexivity ] | split ].
        - only_tac. all: apply only_mem; [ f_equal | only_tac ].
          all: cbn [I.WriteReq.value]. all: store_val.
        - val_tac.
Qed.

(* append + 216: jal zero, 8 *)
Lemma append_54 n b s :
        (conf_default s ->
        reg T.PC 0x114d8 s ->
        mem_word 0x114d8 8388719 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x114e0 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 220: addi a0, zero, -1 *)
Lemma append_55 n b s :
        (conf_default s ->
        reg T.PC 0x114dc s ->
        mem_word 0x114dc 4293920019 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x10)) s s'
                /\ reg T.PC 0x114e0 s'
                /\ reg T.x10 (-1) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

