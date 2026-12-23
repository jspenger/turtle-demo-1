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

(* flush + 160: lw t1, 8(t0) *)
Lemma flush_40 n b s w :
        (conf_default s ->
        reg T.PC 0x120a0 s ->
        reg T.x5 0x100000 s ->
        _mem_read (st_mem s) (definitions.Z_to_bv 64 0x100008) 4 = definitions.Z_to_bv 32 w ->
        0 <= w < 2 ^ 32 ->
        mem_word 0x120a0 8561411 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x6)) s s'
                /\ reg T.PC 0x120a4 s'
                /\ reg T.x6 (if w <? 2 ^ 31 then w else w - 2 ^ 32) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* flush + 164: sw t1, 16(t0) *)
Lemma flush_41 n b s v :
        (conf_default s ->
        reg T.PC 0x120a4 s ->
        reg T.x5 0x100000 s ->
        reg T.x6 v s ->
        mem_word 0x120a4 6465571 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC))
                        (Build_state (st_regs s)
                                (_mem_write (st_mem s) (definitions.Z_to_bv 64 0x100010) 4
                                        (definitions.Z_to_bv 32 v))) s'
                /\ reg T.PC 0x120a8 s')%Z.
Proof.
        unfold reg. intros. conf_intro.
        repeat match goal with H : mem_word _ _ _ |- _ => unfold mem_word in H end.
        lazymatch goal with |- exists _, outcome _ ?s _ /\ _ => ev_base s end.
        eexists; split; [ eapply outcome_conv; [ ev | reflexivity ] | split ].
        - only_tac. all: apply only_mem; [ f_equal | only_tac ].
          all: cbn [I.WriteReq.value]. all: store_val.
        - val_tac.
Qed.

(* flush + 168: lw t1, 12(t0) *)
Lemma flush_42 n b s w :
        (conf_default s ->
        reg T.PC 0x120a8 s ->
        reg T.x5 0x100000 s ->
        _mem_read (st_mem s) (definitions.Z_to_bv 64 0x10000c) 4 = definitions.Z_to_bv 32 w ->
        0 <= w < 2 ^ 32 ->
        mem_word 0x120a8 12755715 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x6)) s s'
                /\ reg T.PC 0x120ac s'
                /\ reg T.x6 (if w <? 2 ^ 31 then w else w - 2 ^ 32) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* flush + 172: sw t1, 20(t0) *)
Lemma flush_43 n b s v :
        (conf_default s ->
        reg T.PC 0x120ac s ->
        reg T.x5 0x100000 s ->
        reg T.x6 v s ->
        mem_word 0x120ac 6466083 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC))
                        (Build_state (st_regs s)
                                (_mem_write (st_mem s) (definitions.Z_to_bv 64 0x100014) 4
                                        (definitions.Z_to_bv 32 v))) s'
                /\ reg T.PC 0x120b0 s')%Z.
Proof.
        unfold reg. intros. conf_intro.
        repeat match goal with H : mem_word _ _ _ |- _ => unfold mem_word in H end.
        lazymatch goal with |- exists _, outcome _ ?s _ /\ _ => ev_base s end.
        eexists; split; [ eapply outcome_conv; [ ev | reflexivity ] | split ].
        - only_tac. all: apply only_mem; [ f_equal | only_tac ].
          all: cbn [I.WriteReq.value]. all: store_val.
        - val_tac.
Qed.

(* flush + 176: addi t1, zero, 1 *)
Lemma flush_44 n b s :
        (conf_default s ->
        reg T.PC 0x120b0 s ->
        mem_word 0x120b0 1049363 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x6)) s s'
                /\ reg T.PC 0x120b4 s'
                /\ reg T.x6 1 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* flush + 180: sw t1, 0(t0) *)
Lemma flush_45 n b s v :
        (conf_default s ->
        reg T.PC 0x120b4 s ->
        reg T.x5 0x100000 s ->
        reg T.x6 v s ->
        mem_word 0x120b4 6463523 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC))
                        (Build_state (st_regs s)
                                (_mem_write (st_mem s) (definitions.Z_to_bv 64 0x100000) 4
                                        (definitions.Z_to_bv 32 v))) s'
                /\ reg T.PC 0x120b8 s')%Z.
Proof.
        unfold reg. intros. conf_intro.
        repeat match goal with H : mem_word _ _ _ |- _ => unfold mem_word in H end.
        lazymatch goal with |- exists _, outcome _ ?s _ /\ _ => ev_base s end.
        eexists; split; [ eapply outcome_conv; [ ev | reflexivity ] | split ].
        - only_tac. all: apply only_mem; [ f_equal | only_tac ].
          all: cbn [I.WriteReq.value]. all: store_val.
        - val_tac.
Qed.

(* flush + 184: addi a0, zero, 0 *)
Lemma flush_46 n b s :
        (conf_default s ->
        reg T.PC 0x120b8 s ->
        mem_word 0x120b8 1299 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x10)) s s'
                /\ reg T.PC 0x120bc s'
                /\ reg T.x10 0 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* flush + 188: jal zero, 8 *)
Lemma flush_47 n b s :
        (conf_default s ->
        reg T.PC 0x120bc s ->
        mem_word 0x120bc 8388719 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x120c4 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

