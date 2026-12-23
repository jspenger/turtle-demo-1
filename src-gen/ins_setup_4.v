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

(* setup + 128: jalr ra, 256(ra) *)
Lemma setup_32 n b s :
        (conf_default s ->
        reg T.PC 0x11080 s ->
        reg T.x1 0x14000 s ->
        mem_word 0x11080 268468455 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs_elp (T.R_bitvector_64 T.x1)) s s'
                /\ T.register_lookup (T.R_bitvector_1 T.elp) (st_regs s') = Values.mword_of_int 0
                /\ reg T.PC 0x14100 s'
                /\ reg T.x1 0x11084 s')%Z.
Proof.
        unfold reg. step_tac conf_intro.
Qed.

(* setup + 132: addi t1, zero, 8 *)
Lemma setup_33 n b s :
        (conf_default s ->
        reg T.PC 0x11084 s ->
        mem_word 0x11084 8389395 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x6)) s s'
                /\ reg T.PC 0x11088 s'
                /\ reg T.x6 8 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* setup + 136: bne a0, t1, 44 (taken) *)
Lemma setup_34_t n b s x y :
        (conf_default s ->
        reg T.PC 0x11088 s ->
        reg T.x10 x s ->
        reg T.x6 y s ->
        x mod 2 ^ 64 <> y mod 2 ^ 64 ->
        mem_word 0x11088 40179299 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x110b4 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* setup + 136: bne a0, t1, 44 (not taken) *)
Lemma setup_34_n n b s x y :
        (conf_default s ->
        reg T.PC 0x11088 s ->
        reg T.x10 x s ->
        reg T.x6 y s ->
        x mod 2 ^ 64 = y mod 2 ^ 64 ->
        mem_word 0x11088 40179299 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x1108c s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* setup + 140: lui t0, 256 *)
Lemma setup_35 n b s :
        (conf_default s ->
        reg T.PC 0x1108c s ->
        mem_word 0x1108c 1049271 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x5)) s s'
                /\ reg T.PC 0x11090 s'
                /\ reg T.x5 0x100000 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* setup + 144: addi t0, t0, 0 *)
Lemma setup_36 n b s x :
        (conf_default s ->
        reg T.PC 0x11090 s ->
        reg T.x5 x s ->
        mem_word 0x11090 164499 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x5)) s s'
                /\ reg T.PC 0x11094 s'
                /\ reg T.x5 x s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* setup + 148: lw t1, 16(t0) *)
Lemma setup_37 n b s w :
        (conf_default s ->
        reg T.PC 0x11094 s ->
        reg T.x5 0x100000 s ->
        _mem_read (st_mem s) (definitions.Z_to_bv 64 0x100010) 4 = definitions.Z_to_bv 32 w ->
        0 <= w < 2 ^ 32 ->
        mem_word 0x11094 16950019 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x6)) s s'
                /\ reg T.PC 0x11098 s'
                /\ reg T.x6 (if w <? 2 ^ 31 then w else w - 2 ^ 32) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* setup + 152: sw t1, 8(t0) *)
Lemma setup_38 n b s v :
        (conf_default s ->
        reg T.PC 0x11098 s ->
        reg T.x5 0x100000 s ->
        reg T.x6 v s ->
        mem_word 0x11098 6464547 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC))
                        (Build_state (st_regs s)
                                (_mem_write (st_mem s) (definitions.Z_to_bv 64 0x100008) 4
                                        (definitions.Z_to_bv 32 v))) s'
                /\ reg T.PC 0x1109c s')%Z.
Proof.
        unfold reg. intros. conf_intro.
        repeat match goal with H : mem_word _ _ _ |- _ => unfold mem_word in H end.
        lazymatch goal with |- exists _, outcome _ ?s _ /\ _ => ev_base s end.
        eexists; split; [ eapply outcome_conv; [ ev | reflexivity ] | split ].
        - only_tac. all: apply only_mem; [ f_equal | only_tac ].
          all: cbn [I.WriteReq.value]. all: store_val.
        - val_tac.
Qed.

(* setup + 156: lw t1, 20(t0) *)
Lemma setup_39 n b s w :
        (conf_default s ->
        reg T.PC 0x1109c s ->
        reg T.x5 0x100000 s ->
        _mem_read (st_mem s) (definitions.Z_to_bv 64 0x100014) 4 = definitions.Z_to_bv 32 w ->
        0 <= w < 2 ^ 32 ->
        mem_word 0x1109c 21144323 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x6)) s s'
                /\ reg T.PC 0x110a0 s'
                /\ reg T.x6 (if w <? 2 ^ 31 then w else w - 2 ^ 32) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

