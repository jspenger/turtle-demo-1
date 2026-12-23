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

(* flush + 128: jalr ra, 512(ra) *)
Lemma flush_32 n b s :
        (conf_default s ->
        reg T.PC 0x12080 s ->
        reg T.x1 0x14000 s ->
        mem_word 0x12080 536903911 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs_elp (T.R_bitvector_64 T.x1)) s s'
                /\ T.register_lookup (T.R_bitvector_1 T.elp) (st_regs s') = Values.mword_of_int 0
                /\ reg T.PC 0x14200 s'
                /\ reg T.x1 0x12084 s')%Z.
Proof.
        unfold reg. step_tac conf_intro.
Qed.

(* flush + 132: addi t1, zero, 1 *)
Lemma flush_33 n b s :
        (conf_default s ->
        reg T.PC 0x12084 s ->
        mem_word 0x12084 1049363 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x6)) s s'
                /\ reg T.PC 0x12088 s'
                /\ reg T.x6 1 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* flush + 136: bne a0, t1, 56 (taken) *)
Lemma flush_34_t n b s x y :
        (conf_default s ->
        reg T.PC 0x12088 s ->
        reg T.x10 x s ->
        reg T.x6 y s ->
        x mod 2 ^ 64 <> y mod 2 ^ 64 ->
        mem_word 0x12088 40180835 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x120c0 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* flush + 136: bne a0, t1, 56 (not taken) *)
Lemma flush_34_n n b s x y :
        (conf_default s ->
        reg T.PC 0x12088 s ->
        reg T.x10 x s ->
        reg T.x6 y s ->
        x mod 2 ^ 64 = y mod 2 ^ 64 ->
        mem_word 0x12088 40180835 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x1208c s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* flush + 140: lui ra, 20 *)
Lemma flush_35 n b s :
        (conf_default s ->
        reg T.PC 0x1208c s ->
        mem_word 0x1208c 82103 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x1)) s s'
                /\ reg T.PC 0x12090 s'
                /\ reg T.x1 0x14000 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* flush + 144: jalr ra, 768(ra) *)
Lemma flush_36 n b s :
        (conf_default s ->
        reg T.PC 0x12090 s ->
        reg T.x1 0x14000 s ->
        mem_word 0x12090 805339367 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs_elp (T.R_bitvector_64 T.x1)) s s'
                /\ T.register_lookup (T.R_bitvector_1 T.elp) (st_regs s') = Values.mword_of_int 0
                /\ reg T.PC 0x14300 s'
                /\ reg T.x1 0x12094 s')%Z.
Proof.
        unfold reg. step_tac conf_intro.
Qed.

(* flush + 148: bne a0, zero, 44 (taken) *)
Lemma flush_37_t n b s x :
        (conf_default s ->
        reg T.PC 0x12094 s ->
        reg T.x10 x s ->
        x mod 2 ^ 64 <> 0 mod 2 ^ 64 ->
        mem_word 0x12094 33887843 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x120c0 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* flush + 148: bne a0, zero, 44 (not taken) *)
Lemma flush_37_n n b s x :
        (conf_default s ->
        reg T.PC 0x12094 s ->
        reg T.x10 x s ->
        x mod 2 ^ 64 = 0 mod 2 ^ 64 ->
        mem_word 0x12094 33887843 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x12098 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* flush + 152: lui t0, 256 *)
Lemma flush_38 n b s :
        (conf_default s ->
        reg T.PC 0x12098 s ->
        mem_word 0x12098 1049271 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x5)) s s'
                /\ reg T.PC 0x1209c s'
                /\ reg T.x5 0x100000 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* flush + 156: addi t0, t0, 0 *)
Lemma flush_39 n b s x :
        (conf_default s ->
        reg T.PC 0x1209c s ->
        reg T.x5 x s ->
        mem_word 0x1209c 164499 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x5)) s s'
                /\ reg T.PC 0x120a0 s'
                /\ reg T.x5 x s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

