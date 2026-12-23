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

(* truncate + 0: lui t0, 256 *)
Lemma truncate_0 n b s :
        (conf_default s ->
        reg T.PC 0x11c00 s ->
        mem_word 0x11c00 1049271 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x5)) s s'
                /\ reg T.PC 0x11c04 s'
                /\ reg T.x5 0x100000 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* truncate + 4: addi t0, t0, 0 *)
Lemma truncate_1 n b s x :
        (conf_default s ->
        reg T.PC 0x11c04 s ->
        reg T.x5 x s ->
        mem_word 0x11c04 164499 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x5)) s s'
                /\ reg T.PC 0x11c08 s'
                /\ reg T.x5 x s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* truncate + 8: lw t1, 0(t0) *)
Lemma truncate_2 n b s w :
        (conf_default s ->
        reg T.PC 0x11c08 s ->
        reg T.x5 0x100000 s ->
        _mem_read (st_mem s) (definitions.Z_to_bv 64 0x100000) 4 = definitions.Z_to_bv 32 w ->
        0 <= w < 2 ^ 32 ->
        mem_word 0x11c08 172803 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x6)) s s'
                /\ reg T.PC 0x11c0c s'
                /\ reg T.x6 (if w <? 2 ^ 31 then w else w - 2 ^ 32) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* truncate + 12: addi t2, zero, 1 *)
Lemma truncate_3 n b s :
        (conf_default s ->
        reg T.PC 0x11c0c s ->
        mem_word 0x11c0c 1049491 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x7)) s s'
                /\ reg T.PC 0x11c10 s'
                /\ reg T.x7 1 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* truncate + 16: bne t1, t2, 32 (taken) *)
Lemma truncate_4_t n b s x y :
        (conf_default s ->
        reg T.PC 0x11c10 s ->
        reg T.x6 x s ->
        reg T.x7 y s ->
        x mod 2 ^ 64 <> y mod 2 ^ 64 ->
        mem_word 0x11c10 41095267 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x11c30 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* truncate + 16: bne t1, t2, 32 (not taken) *)
Lemma truncate_4_n n b s x y :
        (conf_default s ->
        reg T.PC 0x11c10 s ->
        reg T.x6 x s ->
        reg T.x7 y s ->
        x mod 2 ^ 64 = y mod 2 ^ 64 ->
        mem_word 0x11c10 41095267 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x11c14 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* truncate + 20: lw t1, 8(t0) *)
Lemma truncate_5 n b s w :
        (conf_default s ->
        reg T.PC 0x11c14 s ->
        reg T.x5 0x100000 s ->
        _mem_read (st_mem s) (definitions.Z_to_bv 64 0x100008) 4 = definitions.Z_to_bv 32 w ->
        0 <= w < 2 ^ 32 ->
        mem_word 0x11c14 8561411 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x6)) s s'
                /\ reg T.PC 0x11c18 s'
                /\ reg T.x6 (if w <? 2 ^ 31 then w else w - 2 ^ 32) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* truncate + 24: blt a0, t1, 24 (taken) *)
Lemma truncate_6_t n b s x y :
        (conf_default s ->
        reg T.PC 0x11c18 s ->
        reg T.x10 x s ->
        - 2 ^ 63 <= x < 2 ^ 63 ->
        reg T.x6 y s ->
        - 2 ^ 63 <= y < 2 ^ 63 ->
        x < y ->
        mem_word 0x11c18 6638691 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x11c30 s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* truncate + 24: blt a0, t1, 24 (not taken) *)
Lemma truncate_6_n n b s x y :
        (conf_default s ->
        reg T.PC 0x11c18 s ->
        reg T.x10 x s ->
        - 2 ^ 63 <= x < 2 ^ 63 ->
        reg T.x6 y s ->
        - 2 ^ 63 <= y < 2 ^ 63 ->
        y <= x ->
        mem_word 0x11c18 6638691 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC)) s s'
                /\ reg T.PC 0x11c1c s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

(* truncate + 28: lw t1, 20(t0) *)
Lemma truncate_7 n b s w :
        (conf_default s ->
        reg T.PC 0x11c1c s ->
        reg T.x5 0x100000 s ->
        _mem_read (st_mem s) (definitions.Z_to_bv 64 0x100014) 4 = definitions.Z_to_bv 32 w ->
        0 <= w < 2 ^ 32 ->
        mem_word 0x11c1c 21144323 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.x6)) s s'
                /\ reg T.PC 0x11c20 s'
                /\ reg T.x6 (if w <? 2 ^ 31 then w else w - 2 ^ 32) s')%Z.
Proof.
        unfold reg. sym_tac conf_intro.
Qed.

