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

(* setup + 160: sw t1, 12(t0) *)
Lemma setup_40 n b s v :
        (conf_default s ->
        reg T.PC 0x110a0 s ->
        reg T.x5 0x100000 s ->
        reg T.x6 v s ->
        mem_word 0x110a0 6465059 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC))
                        (Build_state (st_regs s)
                                (_mem_write (st_mem s) (definitions.Z_to_bv 64 0x10000c) 4
                                        (definitions.Z_to_bv 32 v))) s'
                /\ reg T.PC 0x110a4 s')%Z.
Proof.
        unfold reg. intros. conf_intro.
        repeat match goal with H : mem_word _ _ _ |- _ => unfold mem_word in H end.
        lazymatch goal with |- exists _, outcome _ ?s _ /\ _ => ev_base s end.
        eexists; split; [ eapply outcome_conv; [ ev | reflexivity ] | split ].
        - only_tac. all: apply only_mem; [ f_equal | only_tac ].
          all: cbn [I.WriteReq.value]. all: store_val.
        - val_tac.
Qed.

(* setup + 164: addi t1, zero, 1 *)
Lemma setup_41 n b s :
        (conf_default s ->
        reg T.PC 0x110a4 s ->
        mem_word 0x110a4 1049363 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x6)) s s'
                /\ reg T.PC 0x110a8 s'
                /\ reg T.x6 1 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* setup + 168: sw t1, 0(t0) *)
Lemma setup_42 n b s v :
        (conf_default s ->
        reg T.PC 0x110a8 s ->
        reg T.x5 0x100000 s ->
        reg T.x6 v s ->
        mem_word 0x110a8 6463523 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC))
                        (Build_state (st_regs s)
                                (_mem_write (st_mem s) (definitions.Z_to_bv 64 0x100000) 4
                                        (definitions.Z_to_bv 32 v))) s'
                /\ reg T.PC 0x110ac s')%Z.
Proof.
        unfold reg. intros. conf_intro.
        repeat match goal with H : mem_word _ _ _ |- _ => unfold mem_word in H end.
        lazymatch goal with |- exists _, outcome _ ?s _ /\ _ => ev_base s end.
        eexists; split; [ eapply outcome_conv; [ ev | reflexivity ] | split ].
        - only_tac. all: apply only_mem; [ f_equal | only_tac ].
          all: cbn [I.WriteReq.value]. all: store_val.
        - val_tac.
Qed.

(* setup + 172: addi a0, zero, 0 *)
Lemma setup_43 n b s :
        (conf_default s ->
        reg T.PC 0x110ac s ->
        mem_word 0x110ac 1299 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x10)) s s'
                /\ reg T.PC 0x110b0 s'
                /\ reg T.x10 0 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* setup + 176: jal zero, 8 *)
Lemma setup_44 n b s :
        (conf_default s ->
        reg T.PC 0x110b0 s ->
        mem_word 0x110b0 8388719 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x110b8 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* setup + 180: addi a0, zero, -1 *)
Lemma setup_45 n b s :
        (conf_default s ->
        reg T.PC 0x110b4 s ->
        mem_word 0x110b4 4293920019 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x10)) s s'
                /\ reg T.PC 0x110b8 s'
                /\ reg T.x10 (-1) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* setup + 184: lui t0, 256 *)
Lemma setup_46 n b s :
        (conf_default s ->
        reg T.PC 0x110b8 s ->
        mem_word 0x110b8 1049271 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x5)) s s'
                /\ reg T.PC 0x110bc s'
                /\ reg T.x5 0x100000 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* setup + 188: addi t0, t0, 0 *)
Lemma setup_47 n b s x :
        (conf_default s ->
        reg T.PC 0x110bc s ->
        reg T.x5 x s ->
        mem_word 0x110bc 164499 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x5)) s s'
                /\ reg T.PC 0x110c0 s'
                /\ reg T.x5 x s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

