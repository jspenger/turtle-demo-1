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

(* append + 0: lui t0, 256 *)
Lemma append_0 n b s :
        (conf_default s ->
        reg T.PC 0x11400 s ->
        mem_word 0x11400 1049271 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x5)) s s'
                /\ reg T.PC 0x11404 s'
                /\ reg T.x5 0x100000 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 4: addi t0, t0, 0 *)
Lemma append_1 n b s x :
        (conf_default s ->
        reg T.PC 0x11404 s ->
        reg T.x5 x s ->
        mem_word 0x11404 164499 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x5)) s s'
                /\ reg T.PC 0x11408 s'
                /\ reg T.x5 x s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 8: sw ra, 24(t0) *)
Lemma append_2 n b s v :
        (conf_default s ->
        reg T.PC 0x11408 s ->
        reg T.x5 0x100000 s ->
        reg T.x1 v s ->
        mem_word 0x11408 1223715 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC))
                        (Build_state (st_regs s)
                                (_mem_write (st_mem s) (definitions.Z_to_bv 64 0x100018) 4
                                        (definitions.Z_to_bv 32 v))) s'
                /\ reg T.PC 0x1140c s')%Z.
Proof.
        unfold reg. intros. conf_intro.
        repeat match goal with H : mem_word _ _ _ |- _ => unfold mem_word in H end.
        lazymatch goal with |- exists _, outcome _ ?s _ /\ _ => ev_base s end.
        eexists; split; [ eapply outcome_conv; [ ev | reflexivity ] | split ].
        - only_tac. all: apply only_mem; [ f_equal | only_tac ].
          all: cbn [I.WriteReq.value]. all: store_val.
        - val_tac.
Qed.

(* append + 12: srli t1, ra, 32 *)
Lemma append_3 n b s x :
        (conf_default s ->
        reg T.PC 0x1140c s ->
        reg T.x1 x s ->
        0 <= x < 2 ^ 64 ->
        mem_word 0x1140c 33608467 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x6)) s s'
                /\ reg T.PC 0x11410 s'
                /\ reg T.x6 (x / 2 ^ 32) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 16: sw t1, 28(t0) *)
Lemma append_4 n b s v :
        (conf_default s ->
        reg T.PC 0x11410 s ->
        reg T.x5 0x100000 s ->
        reg T.x6 v s ->
        mem_word 0x11410 6467107 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC))
                        (Build_state (st_regs s)
                                (_mem_write (st_mem s) (definitions.Z_to_bv 64 0x10001c) 4
                                        (definitions.Z_to_bv 32 v))) s'
                /\ reg T.PC 0x11414 s')%Z.
Proof.
        unfold reg. intros. conf_intro.
        repeat match goal with H : mem_word _ _ _ |- _ => unfold mem_word in H end.
        lazymatch goal with |- exists _, outcome _ ?s _ /\ _ => ev_base s end.
        eexists; split; [ eapply outcome_conv; [ ev | reflexivity ] | split ].
        - only_tac. all: apply only_mem; [ f_equal | only_tac ].
          all: cbn [I.WriteReq.value]. all: store_val.
        - val_tac.
Qed.

(* append + 20: lw t1, 0(t0) *)
Lemma append_5 n b s w :
        (conf_default s ->
        reg T.PC 0x11414 s ->
        reg T.x5 0x100000 s ->
        _mem_read (st_mem s) (definitions.Z_to_bv 64 0x100000) 4 = definitions.Z_to_bv 32 w ->
        0 <= w < 2 ^ 32 ->
        mem_word 0x11414 172803 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x6)) s s'
                /\ reg T.PC 0x11418 s'
                /\ reg T.x6 (if w <? 2 ^ 31 then w else w - 2 ^ 32) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 24: addi t2, zero, 1 *)
Lemma append_6 n b s :
        (conf_default s ->
        reg T.PC 0x11418 s ->
        mem_word 0x11418 1049491 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x7)) s s'
                /\ reg T.PC 0x1141c s'
                /\ reg T.x7 1 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 28: bne t1, t2, 192 (taken) *)
Lemma append_7_t n b s x y :
        (conf_default s ->
        reg T.PC 0x1141c s ->
        reg T.x6 x s ->
        reg T.x7 y s ->
        x mod 2 ^ 64 <> y mod 2 ^ 64 ->
        mem_word 0x1141c 208867427 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x114dc s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 28: bne t1, t2, 192 (not taken) *)
Lemma append_7_n n b s x y :
        (conf_default s ->
        reg T.PC 0x1141c s ->
        reg T.x6 x s ->
        reg T.x7 y s ->
        x mod 2 ^ 64 = y mod 2 ^ 64 ->
        mem_word 0x1141c 208867427 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x11420 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

