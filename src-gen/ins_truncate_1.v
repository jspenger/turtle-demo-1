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

(* truncate + 32: blt t1, a0, 16 (taken) *)
Lemma truncate_8_t n b s x y :
        (conf_default s ->
        reg T.PC 0x11c20 s ->
        reg T.x6 x s ->
        - 2 ^ 63 <= x < 2 ^ 63 ->
        reg T.x10 y s ->
        - 2 ^ 63 <= y < 2 ^ 63 ->
        x < y ->
        mem_word 0x11c20 10700899 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x11c30 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* truncate + 32: blt t1, a0, 16 (not taken) *)
Lemma truncate_8_n n b s x y :
        (conf_default s ->
        reg T.PC 0x11c20 s ->
        reg T.x6 x s ->
        - 2 ^ 63 <= x < 2 ^ 63 ->
        reg T.x10 y s ->
        - 2 ^ 63 <= y < 2 ^ 63 ->
        y <= x ->
        mem_word 0x11c20 10700899 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x11c24 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* truncate + 36: sw a0, 8(t0) *)
Lemma truncate_9 n b s v :
        (conf_default s ->
        reg T.PC 0x11c24 s ->
        reg T.x5 0x100000 s ->
        reg T.x10 v s ->
        mem_word 0x11c24 10658851 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC))
                        (Build_state (st_regs s)
                                (_mem_write (st_mem s) (definitions.Z_to_bv 64 0x100008) 4
                                        (definitions.Z_to_bv 32 v))) s'
                /\ reg T.PC 0x11c28 s')%Z.
Proof.
        unfold reg. intros. conf_intro.
        repeat match goal with H : mem_word _ _ _ |- _ => unfold mem_word in H end.
        lazymatch goal with |- exists _, outcome _ ?s _ /\ _ => ev_base s end.
        eexists; split; [ eapply outcome_conv; [ ev | reflexivity ] | split ].
        - only_tac. all: apply only_mem; [ f_equal | only_tac ].
          all: cbn [I.WriteReq.value]. all: store_val.
        - val_tac.
Qed.

(* truncate + 40: addi a0, zero, 0 *)
Lemma truncate_10 n b s :
        (conf_default s ->
        reg T.PC 0x11c28 s ->
        mem_word 0x11c28 1299 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x10)) s s'
                /\ reg T.PC 0x11c2c s'
                /\ reg T.x10 0 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* truncate + 44: jalr zero, 0(ra) *)
Lemma truncate_11 n b s r :
        (conf_default s ->
        reg T.PC 0x11c2c s ->
        reg T.x1 r s ->
        r mod 2 = 0 ->
        mem_word 0x11c2c 32871 s ->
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

(* truncate + 48: addi a0, zero, -1 *)
Lemma truncate_12 n b s :
        (conf_default s ->
        reg T.PC 0x11c30 s ->
        mem_word 0x11c30 4293920019 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x10)) s s'
                /\ reg T.PC 0x11c34 s'
                /\ reg T.x10 (-1) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* truncate + 52: jalr zero, 0(ra) *)
Lemma truncate_13 n b s r :
        (conf_default s ->
        reg T.PC 0x11c34 s ->
        reg T.x1 r s ->
        r mod 2 = 0 ->
        mem_word 0x11c34 32871 s ->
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

