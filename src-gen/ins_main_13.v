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

(* main + 176: lw a0, 4(sp) *)
Lemma main_44 n b s w :
        (conf_default s ->
        reg T.PC 0x100b0 s ->
        reg T.x2 0x3fffffffd0 s ->
        _mem_read (st_mem s) (definitions.Z_to_bv 64 0x3fffffffd4) 4 = definitions.Z_to_bv 32 w ->
        mem_word 0x100b0 4269315 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x10)) s s'
                /\ reg T.PC 0x100b4 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* main + 180: andi a0, a0, 1023 *)
Lemma main_45 n b s x :
        (conf_default s ->
        reg T.PC 0x100b4 s ->
        reg T.x10 x s ->
        0 <= x < 2 ^ 64 ->
        mem_word 0x100b4 1073050899 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x10)) s s'
                /\ reg T.PC 0x100b8 s'
                /\ reg T.x10 (Z.land x 1023) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* main + 184: lui ra, 18 *)
Lemma main_46 n b s :
        (conf_default s ->
        reg T.PC 0x100b8 s ->
        mem_word 0x100b8 73911 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x1)) s s'
                /\ reg T.PC 0x100bc s'
                /\ reg T.x1 0x12000 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* main + 188: jalr ra, -1024(ra) *)
Lemma main_47 n b s :
        (conf_default s ->
        reg T.PC 0x100bc s ->
        reg T.x1 0x12000 s ->
        mem_word 0x100bc 3221258471 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs_elp (T.R_bitvector_64 T.x1)) s s'
                /\ T.register_lookup (T.R_bitvector_1 T.elp) (st_regs s') = Values.mword_of_int 0
                /\ reg T.PC 0x11c00 s'
                /\ reg T.x1 0x100c0 s')%Z.
Proof.
        unfold reg. step_tac conf_intro.
Qed.

