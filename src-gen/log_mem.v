(* SPDX-License-Identifier: NoAssertionLicense *)
(* GENERATED_BY_AI: CLAUDE_FABLE_5_2 OR OPUS_5_5 *)

(* Memory of bytes: words read and written. *)

Require Import Stdlib.Bool.Bool.
Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Lists.List.

Require Import turtle.compat.sail.riscv.exec.

#[local] Open Scope Z_scope.

(* Closed moduli of words: literals. *)
Ltac bvmod :=
        unfold definitions.bv_wrap in *;
        repeat match goal with
                | |- context [definitions.bv_modulus ?n] =>
                        let v := eval vm_compute in (definitions.bv_modulus n) in
                        change (definitions.bv_modulus n) with v
                end.

(* The value of the byte at `a`. *)
Definition mb (m : memory) (a : Z) : Z :=
        definitions.bv_unsigned (m (definitions.Z_to_bv 64 a)).

Lemma mb_range m a :
        0 <= mb m a < 256.
Proof.
        unfold mb. pose proof (definitions.bv_unsigned_in_range _ (m (definitions.Z_to_bv 64 a))) as H.
        unfold definitions.bv_modulus in H. exact H.
Qed.

(* The value of the 4 bytes at `a`, little endian. *)
Definition mw (m : memory) (a : Z) : Z :=
        mb m a + 256 * (mb m (a + 1) + 256 * (mb m (a + 2) + 256 * mb m (a + 3))).

Lemma mw_range m a :
        0 <= mw m a < 2 ^ 32.
Proof.
        unfold mw. pose proof (mb_range m a). pose proof (mb_range m (a + 1)).
        pose proof (mb_range m (a + 2)). pose proof (mb_range m (a + 3)). lia.
Qed.

Lemma lor_shiftl_8 (b x : Z) :
        0 <= b < 256 ->
        0 <= x ->
                Z.lor b (Z.shiftl x 8) = b + 256 * x.
Proof.
        intros Hb Hx. rewrite Z.shiftl_mul_pow2 by lia.
        rewrite <- Z.lxor_lor.
        - rewrite <- Z.add_nocarry_lxor.
          + change (2 ^ 8) with 256. lia.
          + apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0.
            destruct (Z.lt_ge_cases i 8).
            * rewrite (Z.mul_pow2_bits_low x 8 i) by lia. apply andb_false_r.
            * rewrite (Z.bits_above_log2 b i); [reflexivity | lia |].
              destruct (Z.eq_dec b 0) as [-> | Hn]; [simpl; lia |].
              pose proof (Z.log2_lt_pow2 b 8 ltac:(lia)). change (2 ^ 8) with 256 in *. lia.
        - apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0.
          destruct (Z.lt_ge_cases i 8).
          + rewrite (Z.mul_pow2_bits_low x 8 i) by lia. apply andb_false_r.
          + rewrite (Z.bits_above_log2 b i); [reflexivity | lia |].
            destruct (Z.eq_dec b 0) as [-> | Hn]; [simpl; lia |].
            pose proof (Z.log2_lt_pow2 b 8 ltac:(lia)). change (2 ^ 8) with 256 in *. lia.
Qed.

Lemma bv_add_Z_64 (a : Z) (i : Z) :
        definitions.bv_add_Z (definitions.Z_to_bv 64 a) i = definitions.Z_to_bv 64 (a + i).
Proof.
        apply definitions.bv_eq. rewrite definitions.bv_add_Z_unsigned.
        rewrite !definitions.Z_to_bv_unsigned. unfold definitions.bv_wrap.
        rewrite Zplus_mod_idemp_l. reflexivity.
Qed.

(* A word read: `mw`. *)
Lemma mem_read_4 m a :
        definitions.bv_unsigned (_mem_read m (definitions.Z_to_bv 64 a) 4) = mw m a.
Proof.
        unfold _mem_read. rewrite definitions.Z_to_bv_unsigned.
        change (definitions.bv_seq (definitions.Z_to_bv 64 a) (Z.of_N 4))
                with (List.map (definitions.bv_add_Z (definitions.Z_to_bv 64 a)) (0 :: 1 :: 2 :: 3 :: nil)).
        cbn [List.map]. rewrite !bv_add_Z_64.
        unfold definitions.little_endian_to_bv. simpl.
        fold (mb m (a + 0)) (mb m (a + 1)) (mb m (a + 2)) (mb m (a + 3)).
        rewrite Z.add_0_r.
        pose proof (mb_range m a). pose proof (mb_range m (a + 1)).
        pose proof (mb_range m (a + 2)). pose proof (mb_range m (a + 3)).
        rewrite ?Z.lor_0_r.
        assert (B0 := mb_range m a). assert (B1 := mb_range m (a + 1)).
        assert (B2 := mb_range m (a + 2)). assert (B3 := mb_range m (a + 3)).
        rewrite (lor_shiftl_8 (mb m (a + 2)) (mb m (a + 3)) B2 ltac:(lia)).
        rewrite (lor_shiftl_8 (mb m (a + 1)) (mb m (a + 2) + 256 * mb m (a + 3)) B1 ltac:(lia)).
        rewrite (lor_shiftl_8 (mb m a) (mb m (a + 1) + 256 * (mb m (a + 2) + 256 * mb m (a + 3)))
                B0 ltac:(lia)).
        unfold definitions.bv_wrap, definitions.bv_modulus. change (2 ^ Z.of_N (8 * 4)) with (2 ^ 32).
        unfold mw. apply Z.mod_small. lia.
Qed.

(* The bytes of a write. *)
Lemma mem_write_in m a v (i : Z) :
        0 <= a ->
        a + 4 <= 2 ^ 64 ->
        0 <= i < 4 ->
                mb (_mem_write m (definitions.Z_to_bv 64 a) 4 v) (a + i)
                        = (definitions.bv_unsigned v / 2 ^ (8 * i)) mod 256.
Proof.
        intros Ha Ha' Hi. unfold mb, _mem_write. cbv beta zeta.
        match goal with |- context [definitions.bv_unsigned (@definitions.bv_sub ?n ?x ?y)] =>
                assert (E : definitions.bv_unsigned (@definitions.bv_sub n x y) = i);
                [ rewrite definitions.bv_sub_unsigned, !definitions.Z_to_bv_unsigned; bvmod;
                  rewrite (Z.mod_small a) by lia; rewrite (Z.mod_small (a + i)) by lia;
                  replace (a + i - a) with i by lia; apply Z.mod_small; lia
                | rewrite E ]
        end.
        destruct (N.ltb_spec (Z.to_N i) 4) as [_ | H]; [| lia].
        etransitivity; [exact (definitions.Z_to_bv_unsigned _ _) |]. bvmod.
        rewrite Z.shiftr_div_pow2 by lia.
        replace (Z.of_N (8 * Z.to_N i)) with (8 * i) by lia. reflexivity.
Qed.

Lemma mem_write_out m a v (x : Z) :
        0 <= a ->
        a + 4 <= 2 ^ 64 ->
        0 <= x < 2 ^ 64 ->
        (x < a \/ a + 4 <= x) ->
                mb (_mem_write m (definitions.Z_to_bv 64 a) 4 v) x = mb m x.
Proof.
        intros Ha Ha' Hx Hout. unfold mb, _mem_write. cbv beta zeta.
        match goal with |- context [definitions.bv_unsigned (@definitions.bv_sub ?n ?p ?q)] =>
                assert (E : definitions.bv_unsigned (@definitions.bv_sub n p q) = (x - a) mod 2 ^ 64);
                [ rewrite definitions.bv_sub_unsigned, !definitions.Z_to_bv_unsigned; bvmod;
                  rewrite (Z.mod_small a) by lia; rewrite (Z.mod_small x) by lia; reflexivity
                | rewrite E ]
        end.
        destruct (N.ltb_spec (Z.to_N ((x - a) mod 2 ^ 64)) 4) as [H | _]; [| reflexivity].
        exfalso. destruct Hout as [Hout | Hout].
        - rewrite <- (Z_mod_plus_full (x - a) 1) in H. rewrite Z.mod_small in H by lia. lia.
        - rewrite Z.mod_small in H by lia. lia.
Qed.

(* A 32-bit word written, then read. *)
Lemma mw_write_same m a v :
        0 <= a ->
        a + 4 <= 2 ^ 64 ->
                mw (_mem_write m (definitions.Z_to_bv 64 a) 4 (definitions.Z_to_bv 32 v)) a
                        = v mod 2 ^ 32.
Proof.
        intros Ha Ha'. unfold mw.
        pose proof (mem_write_in m a (definitions.Z_to_bv 32 v) 0 Ha Ha' ltac:(lia)) as H0.
        rewrite Z.add_0_r in H0. rewrite H0.
        rewrite !mem_write_in by lia.
        rewrite definitions.Z_to_bv_unsigned. unfold definitions.bv_wrap, definitions.bv_modulus.
        change (2 ^ Z.of_N 32) with (2 ^ 32).
        set (w := v mod 2 ^ 32).
        assert (Hw : 0 <= w < 2 ^ 32) by (apply Z.mod_pos_bound; lia).
        change (2 ^ (8 * 0)) with 1. change (2 ^ (8 * 1)) with 256.
        change (2 ^ (8 * 2)) with 65536. change (2 ^ (8 * 3)) with 16777216.
        rewrite Z.div_1_r. lia.
Qed.

Lemma mw_write_other m a v b :
        0 <= a ->
        a + 4 <= 2 ^ 64 ->
        0 <= b ->
        b + 4 <= 2 ^ 64 ->
        (b + 4 <= a \/ a + 4 <= b) ->
                mw (_mem_write m (definitions.Z_to_bv 64 a) 4 v) b = mw m b.
Proof.
        intros Ha Ha' Hb Hb' Hd. unfold mw.
        rewrite !(mem_write_out m a v) by lia. reflexivity.
Qed.

Lemma mb_write_other m a v x :
        0 <= a ->
        a + 4 <= 2 ^ 64 ->
        0 <= x < 2 ^ 64 ->
        (x < a \/ a + 4 <= x) ->
                mb (_mem_write m (definitions.Z_to_bv 64 a) 4 v) x = mb m x.
Proof.
        exact (mem_write_out m a v x).
Qed.

(* A word read as a premise of `lw`: from `mw`. *)
Lemma mem_read_of_mw m a w :
        mw m a = w ->
                _mem_read m (definitions.Z_to_bv 64 a) 4 = definitions.Z_to_bv 32 w.
Proof.
        intros H. apply definitions.bv_eq. rewrite mem_read_4, definitions.Z_to_bv_unsigned.
        unfold definitions.bv_wrap, definitions.bv_modulus. change (2 ^ Z.of_N 32) with (2 ^ 32).
        rewrite Z.mod_small; [exact H |]. rewrite <- H. apply mw_range.
Qed.
