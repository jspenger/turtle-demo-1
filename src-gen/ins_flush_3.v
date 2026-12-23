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

(* flush + 96: addi t0, t0, 0 *)
Lemma flush_24 n b s x :
        (conf_default s ->
        reg T.PC 0x12060 s ->
        reg T.x5 x s ->
        mem_word 0x12060 164499 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x5)) s s'
                /\ reg T.PC 0x12064 s'
                /\ reg T.x5 x s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* flush + 100: lw t1, 4(t0) *)
Lemma flush_25 n b s w :
        (conf_default s ->
        reg T.PC 0x12064 s ->
        reg T.x5 0x100000 s ->
        _mem_read (st_mem s) (definitions.Z_to_bv 64 0x100004) 4 = definitions.Z_to_bv 32 w ->
        0 <= w < 2 ^ 32 ->
        mem_word 0x12064 4367107 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x6)) s s'
                /\ reg T.PC 0x12068 s'
                /\ reg T.x6 (if w <? 2 ^ 31 then w else w - 2 ^ 32) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* flush + 104: xori t1, t1, 1 *)
Lemma flush_26 n b s x :
        (conf_default s ->
        reg T.PC 0x12068 s ->
        reg T.x6 x s ->
        0 <= x < 2 ^ 64 ->
        mem_word 0x12068 1262355 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x6)) s s'
                /\ reg T.PC 0x1206c s'
                /\ reg T.x6 (Z.lxor x 1) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* flush + 108: sw t1, 4(t0) *)
Lemma flush_27 n b s v :
        (conf_default s ->
        reg T.PC 0x1206c s ->
        reg T.x5 0x100000 s ->
        reg T.x6 v s ->
        mem_word 0x1206c 6464035 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC))
                        (Build_state (st_regs s)
                                (_mem_write (st_mem s) (definitions.Z_to_bv 64 0x100004) 4
                                        (definitions.Z_to_bv 32 v))) s'
                /\ reg T.PC 0x12070 s')%Z.
Proof.
        unfold reg. intros. conf_intro.
        repeat match goal with H : mem_word _ _ _ |- _ => unfold mem_word in H end.
        lazymatch goal with |- exists _, outcome _ ?s _ /\ _ => ev_base s end.
        eexists; split; [ eapply outcome_conv; [ ev | reflexivity ] | split ].
        - only_tac. all: apply only_mem; [ f_equal | only_tac ].
          all: cbn [I.WriteReq.value]. all: store_val.
        - val_tac.
Qed.

(* flush + 112: addi a0, t0, 4 *)
Lemma flush_28 n b s x :
        (conf_default s ->
        reg T.PC 0x12070 s ->
        reg T.x5 x s ->
        mem_word 0x12070 4359443 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x10)) s s'
                /\ reg T.PC 0x12074 s'
                /\ reg T.x10 (x + 4) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* flush + 116: addi a1, zero, 1 *)
Lemma flush_29 n b s :
        (conf_default s ->
        reg T.PC 0x12074 s ->
        mem_word 0x12074 1050003 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x11)) s s'
                /\ reg T.PC 0x12078 s'
                /\ reg T.x11 1 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* flush + 120: addi a2, zero, 0 *)
Lemma flush_30 n b s :
        (conf_default s ->
        reg T.PC 0x12078 s ->
        mem_word 0x12078 1555 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x12)) s s'
                /\ reg T.PC 0x1207c s'
                /\ reg T.x12 0 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* flush + 124: lui ra, 20 *)
Lemma flush_31 n b s :
        (conf_default s ->
        reg T.PC 0x1207c s ->
        mem_word 0x1207c 82103 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x1)) s s'
                /\ reg T.PC 0x12080 s'
                /\ reg T.x1 0x14000 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

