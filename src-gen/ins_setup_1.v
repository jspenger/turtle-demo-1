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

(* setup + 32: beq t1, t2, 152 (taken) *)
Lemma setup_8_t n b s x y :
        (conf_default s ->
        reg T.PC 0x11020 s ->
        reg T.x6 x s ->
        reg T.x7 y s ->
        x mod 2 ^ 64 = y mod 2 ^ 64 ->
        mem_word 0x11020 141757539 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x110b8 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* setup + 32: beq t1, t2, 152 (not taken) *)
Lemma setup_8_n n b s x y :
        (conf_default s ->
        reg T.PC 0x11020 s ->
        reg T.x6 x s ->
        reg T.x7 y s ->
        x mod 2 ^ 64 <> y mod 2 ^ 64 ->
        mem_word 0x11020 141757539 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x11024 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* setup + 36: bne t1, zero, 144 (taken) *)
Lemma setup_9_t n b s x :
        (conf_default s ->
        reg T.PC 0x11024 s ->
        reg T.x6 x s ->
        x mod 2 ^ 64 <> 0 mod 2 ^ 64 ->
        mem_word 0x11024 134420579 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x110b4 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* setup + 36: bne t1, zero, 144 (not taken) *)
Lemma setup_9_n n b s x :
        (conf_default s ->
        reg T.PC 0x11024 s ->
        reg T.x6 x s ->
        x mod 2 ^ 64 = 0 mod 2 ^ 64 ->
        mem_word 0x11024 134420579 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x11028 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* setup + 40: addi t1, zero, 2 *)
Lemma setup_10 n b s :
        (conf_default s ->
        reg T.PC 0x11028 s ->
        mem_word 0x11028 2097939 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x6)) s s'
                /\ reg T.PC 0x1102c s'
                /\ reg T.x6 2 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* setup + 44: sw t1, 0(t0) *)
Lemma setup_11 n b s v :
        (conf_default s ->
        reg T.PC 0x1102c s ->
        reg T.x5 0x100000 s ->
        reg T.x6 v s ->
        mem_word 0x1102c 6463523 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC))
                        (Build_state (st_regs s)
                                (_mem_write (st_mem s) (definitions.Z_to_bv 64 0x100000) 4
                                        (definitions.Z_to_bv 32 v))) s'
                /\ reg T.PC 0x11030 s')%Z.
Proof.
        unfold reg. intros. conf_intro.
        repeat match goal with H : mem_word _ _ _ |- _ => unfold mem_word in H end.
        lazymatch goal with |- exists _, outcome _ ?s _ /\ _ => ev_base s end.
        eexists; split; [ eapply outcome_conv; [ ev | reflexivity ] | split ].
        - only_tac. all: apply only_mem; [ f_equal | only_tac ].
          all: cbn [I.WriteReq.value]. all: store_val.
        - val_tac.
Qed.

(* setup + 48: lui ra, 20 *)
Lemma setup_12 n b s :
        (conf_default s ->
        reg T.PC 0x11030 s ->
        mem_word 0x11030 82103 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x1)) s s'
                /\ reg T.PC 0x11034 s'
                /\ reg T.x1 0x14000 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* setup + 52: jalr ra, 0(ra) *)
Lemma setup_13 n b s :
        (conf_default s ->
        reg T.PC 0x11034 s ->
        reg T.x1 0x14000 s ->
        mem_word 0x11034 32999 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs_elp (T.R_bitvector_64 T.x1)) s s'
                /\ T.register_lookup (T.R_bitvector_1 T.elp) (st_regs s') = Values.mword_of_int 0
                /\ reg T.PC 0x14000 s'
                /\ reg T.x1 0x11038 s')%Z.
Proof.
        unfold reg. step_tac conf_intro.
Qed.

(* setup + 56: bne a0, zero, 124 (taken) *)
Lemma setup_14_t n b s x :
        (conf_default s ->
        reg T.PC 0x11038 s ->
        reg T.x10 x s ->
        x mod 2 ^ 64 <> 0 mod 2 ^ 64 ->
        mem_word 0x11038 100998755 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x110b4 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* setup + 56: bne a0, zero, 124 (not taken) *)
Lemma setup_14_n n b s x :
        (conf_default s ->
        reg T.PC 0x11038 s ->
        reg T.x10 x s ->
        x mod 2 ^ 64 = 0 mod 2 ^ 64 ->
        mem_word 0x11038 100998755 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x1103c s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* setup + 60: lui a0, 256 *)
Lemma setup_15 n b s :
        (conf_default s ->
        reg T.PC 0x1103c s ->
        mem_word 0x1103c 1049911 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x10)) s s'
                /\ reg T.PC 0x11040 s'
                /\ reg T.x10 0x100000 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

