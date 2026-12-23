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

(* append + 64: bgeu t2, t3, 156 (taken) *)
Lemma append_16_t n b s x y :
        (conf_default s ->
        reg T.PC 0x11440 s ->
        reg T.x7 x s ->
        0 <= x < 2 ^ 64 ->
        reg T.x28 y s ->
        0 <= y < 2 ^ 64 ->
        y <= x ->
        mem_word 0x11440 163839587 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x114dc s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 64: bgeu t2, t3, 156 (not taken) *)
Lemma append_16_n n b s x y :
        (conf_default s ->
        reg T.PC 0x11440 s ->
        reg T.x7 x s ->
        0 <= x < 2 ^ 64 ->
        reg T.x28 y s ->
        0 <= y < 2 ^ 64 ->
        x < y ->
        mem_word 0x11440 163839587 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x11444 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 68: sw a0, 32(t0) *)
Lemma append_17 n b s v :
        (conf_default s ->
        reg T.PC 0x11444 s ->
        reg T.x5 0x100000 s ->
        reg T.x10 v s ->
        mem_word 0x11444 44212259 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC))
                        (Build_state (st_regs s)
                                (_mem_write (st_mem s) (definitions.Z_to_bv 64 0x100020) 4
                                        (definitions.Z_to_bv 32 v))) s'
                /\ reg T.PC 0x11448 s')%Z.
Proof.
        unfold reg. intros. conf_intro.
        repeat match goal with H : mem_word _ _ _ |- _ => unfold mem_word in H end.
        lazymatch goal with |- exists _, outcome _ ?s _ /\ _ => ev_base s end.
        eexists; split; [ eapply outcome_conv; [ ev | reflexivity ] | split ].
        - only_tac. all: apply only_mem; [ f_equal | only_tac ].
          all: cbn [I.WriteReq.value]. all: store_val.
        - val_tac.
Qed.

(* append + 72: srli t2, a0, 32 *)
Lemma append_18 n b s x :
        (conf_default s ->
        reg T.PC 0x11448 s ->
        reg T.x10 x s ->
        0 <= x < 2 ^ 64 ->
        mem_word 0x11448 33903507 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x7)) s s'
                /\ reg T.PC 0x1144c s'
                /\ reg T.x7 (x / 2 ^ 32) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 76: sw t2, 36(t0) *)
Lemma append_19 n b s v :
        (conf_default s ->
        reg T.PC 0x1144c s ->
        reg T.x5 0x100000 s ->
        reg T.x7 v s ->
        mem_word 0x1144c 41067043 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC))
                        (Build_state (st_regs s)
                                (_mem_write (st_mem s) (definitions.Z_to_bv 64 0x100024) 4
                                        (definitions.Z_to_bv 32 v))) s'
                /\ reg T.PC 0x11450 s')%Z.
Proof.
        unfold reg. intros. conf_intro.
        repeat match goal with H : mem_word _ _ _ |- _ => unfold mem_word in H end.
        lazymatch goal with |- exists _, outcome _ ?s _ /\ _ => ev_base s end.
        eexists; split; [ eapply outcome_conv; [ ev | reflexivity ] | split ].
        - only_tac. all: apply only_mem; [ f_equal | only_tac ].
          all: cbn [I.WriteReq.value]. all: store_val.
        - val_tac.
Qed.

(* append + 80: sw a1, 40(t0) *)
Lemma append_20 n b s v :
        (conf_default s ->
        reg T.PC 0x11450 s ->
        reg T.x5 0x100000 s ->
        reg T.x11 v s ->
        mem_word 0x11450 45261859 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC))
                        (Build_state (st_regs s)
                                (_mem_write (st_mem s) (definitions.Z_to_bv 64 0x100028) 4
                                        (definitions.Z_to_bv 32 v))) s'
                /\ reg T.PC 0x11454 s')%Z.
Proof.
        unfold reg. intros. conf_intro.
        repeat match goal with H : mem_word _ _ _ |- _ => unfold mem_word in H end.
        lazymatch goal with |- exists _, outcome _ ?s _ /\ _ => ev_base s end.
        eexists; split; [ eapply outcome_conv; [ ev | reflexivity ] | split ].
        - only_tac. all: apply only_mem; [ f_equal | only_tac ].
          all: cbn [I.WriteReq.value]. all: store_val.
        - val_tac.
Qed.

(* append + 84: sw zero, 44(t0) *)
Lemma append_21 n b s :
        (conf_default s ->
        reg T.PC 0x11454 s ->
        reg T.x5 0x100000 s ->
        mem_word 0x11454 33728035 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC))
                        (Build_state (st_regs s)
                                (_mem_write (st_mem s) (definitions.Z_to_bv 64 0x10002c) 4
                                        (definitions.Z_to_bv 32 0))) s'
                /\ reg T.PC 0x11458 s')%Z.
Proof.
        unfold reg. intros. conf_intro.
        repeat match goal with H : mem_word _ _ _ |- _ => unfold mem_word in H end.
        lazymatch goal with |- exists _, outcome _ ?s _ /\ _ => ev_base s end.
        eexists; split; [ eapply outcome_conv; [ ev | reflexivity ] | split ].
        - only_tac. all: apply only_mem; [ f_equal | only_tac ].
          all: cbn [I.WriteReq.value]. all: store_val.
        - val_tac.
Qed.

(* append + 88: lw t4, 44(t0) *)
Lemma append_22 n b s w :
        (conf_default s ->
        reg T.PC 0x11458 s ->
        reg T.x5 0x100000 s ->
        _mem_read (st_mem s) (definitions.Z_to_bv 64 0x10002c) 4 = definitions.Z_to_bv 32 w ->
        0 <= w < 2 ^ 32 ->
        mem_word 0x11458 46313091 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x29)) s s'
                /\ reg T.PC 0x1145c s'
                /\ reg T.x29 (if w <? 2 ^ 31 then w else w - 2 ^ 32) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 92: lw a1, 40(t0) *)
Lemma append_23 n b s w :
        (conf_default s ->
        reg T.PC 0x1145c s ->
        reg T.x5 0x100000 s ->
        _mem_read (st_mem s) (definitions.Z_to_bv 64 0x100028) 4 = definitions.Z_to_bv 32 w ->
        0 <= w < 2 ^ 32 ->
        mem_word 0x1145c 42116483 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x11)) s s'
                /\ reg T.PC 0x11460 s'
                /\ reg T.x11 (if w <? 2 ^ 31 then w else w - 2 ^ 32) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

