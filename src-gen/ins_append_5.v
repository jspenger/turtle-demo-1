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

(* append + 160: or a0, a0, t2 *)
Lemma append_40 n b s x y :
        (conf_default s ->
        reg T.PC 0x114a0 s ->
        reg T.x10 x s ->
        0 <= x < 2 ^ 64 ->
        reg T.x7 y s ->
        0 <= y < 2 ^ 64 ->
        mem_word 0x114a0 7693619 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x10)) s s'
                /\ reg T.PC 0x114a4 s'
                /\ reg T.x10 (Z.lor x y) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 164: add a0, a0, t4 *)
Lemma append_41 n b s x y :
        (conf_default s ->
        reg T.PC 0x114a4 s ->
        reg T.x10 x s ->
        reg T.x29 y s ->
        mem_word 0x114a4 30737715 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x10)) s s'
                /\ reg T.PC 0x114a8 s'
                /\ reg T.x10 (x + y) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 168: lui ra, 20 *)
Lemma append_42 n b s :
        (conf_default s ->
        reg T.PC 0x114a8 s ->
        mem_word 0x114a8 82103 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x1)) s s'
                /\ reg T.PC 0x114ac s'
                /\ reg T.x1 0x14000 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 172: jalr ra, 512(ra) *)
Lemma append_43 n b s :
        (conf_default s ->
        reg T.PC 0x114ac s ->
        reg T.x1 0x14000 s ->
        mem_word 0x114ac 536903911 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs_elp (T.R_bitvector_64 T.x1)) s s'
                /\ T.register_lookup (T.R_bitvector_1 T.elp) (st_regs s') = Values.mword_of_int 0
                /\ reg T.PC 0x14200 s'
                /\ reg T.x1 0x114b0 s')%Z.
Proof.
        unfold reg. step_tac conf_intro.
Qed.

(* append + 176: bge zero, a0, 44 (taken) *)
Lemma append_44_t n b s y :
        (conf_default s ->
        reg T.PC 0x114b0 s ->
        reg T.x10 y s ->
        - 2 ^ 63 <= y < 2 ^ 63 ->
        y <= 0 ->
        mem_word 0x114b0 44062307 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x114dc s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 176: bge zero, a0, 44 (not taken) *)
Lemma append_44_n n b s y :
        (conf_default s ->
        reg T.PC 0x114b0 s ->
        reg T.x10 y s ->
        - 2 ^ 63 <= y < 2 ^ 63 ->
        0 < y ->
        mem_word 0x114b0 44062307 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x114b4 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 180: lui t0, 256 *)
Lemma append_45 n b s :
        (conf_default s ->
        reg T.PC 0x114b4 s ->
        mem_word 0x114b4 1049271 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x5)) s s'
                /\ reg T.PC 0x114b8 s'
                /\ reg T.x5 0x100000 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 184: addi t0, t0, 0 *)
Lemma append_46 n b s x :
        (conf_default s ->
        reg T.PC 0x114b8 s ->
        reg T.x5 x s ->
        mem_word 0x114b8 164499 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x5)) s s'
                /\ reg T.PC 0x114bc s'
                /\ reg T.x5 x s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* append + 188: lw t4, 44(t0) *)
Lemma append_47 n b s w :
        (conf_default s ->
        reg T.PC 0x114bc s ->
        reg T.x5 0x100000 s ->
        _mem_read (st_mem s) (definitions.Z_to_bv 64 0x10002c) 4 = definitions.Z_to_bv 32 w ->
        0 <= w < 2 ^ 32 ->
        mem_word 0x114bc 46313091 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x29)) s s'
                /\ reg T.PC 0x114c0 s'
                /\ reg T.x29 (if w <? 2 ^ 31 then w else w - 2 ^ 32) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

