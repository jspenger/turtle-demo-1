(* SPDX-License-Identifier: NoAssertionLicense *)
(* GENERATED_BY_AI: CLAUDE_FABLE_5_2 OR OPUS_5_5 *)

Require Import Stdlib.Bool.Bool.
Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Strings.String.

Require Import turtle.tla.TLA.
Require Import turtle.compat.sail.riscv.source.
Require Import turtle.compat.sail.riscv.exec.
Require Import turtle.compat.sail.riscv.lib.conf.preserve_conf.
Require Import turtle.compat.sail.riscv.lib.unsafe.extern.abi.
Require Import turtle.gen.a_proof.
Require turtle.gen.d_proof.
Require Import turtle.gen.e_proof.
Require Import turtle.gen.f_proof.
Require Import turtle.gen.j_proof.
Require Import turtle.gen.g_proof.
Require Import turtle.gen.k_proof.
Require Import turtle.gen.l_proof.
Require Import turtle.gen.i_proof.
Require Import turtle.gen.h_proof.
Require Import turtle.gen.m_proof.
Require Import turtle.demo.log.conf_default.

Module T := rv64d_types.
Module U2 := turtle.gen.d_proof.
Module E2 := turtle.gen.e_proof.

Ltac conf_intro :=
        repeat match goal with
                | H : conf_default _ |- _ =>
                        unfold conf_default, conf_cur_privilege, conf_misa, conf_mstatus_sxl,
                                conf_mstatus_uxl, conf_mstatus_mprv, conf_mie, conf_satp64_mode,
                                conf_senvcfg_pmm, conf_senvcfg_lpe, conf_pmpcfg0, conf_pmpaddr0,
                                conf_elp, conf_hart_state, conf_htif_tohost_base in H;
                        ev_init H
                end.

(* ========================================================================== *)
(* Words of unknown value                                                     *)
(* ========================================================================== *)

(* `f w` with `f` the identity (`Values.get_word` of Sail 0.20.2): `w`. *)
Ltac word_bare :=
        repeat match goal with
                | |- context [@definitions.bv_unsigned ?k (?f ?w)] =>
                        let v := eval red in (f w) in
                        constr_eq v w;
                        change (@definitions.bv_unsigned k (f w)) with (@definitions.bv_unsigned k w)
                | |- context [@definitions.bv_signed ?k (?f ?w)] =>
                        let v := eval red in (f w) in
                        constr_eq v w;
                        change (@definitions.bv_signed k (f w)) with (@definitions.bv_signed k w)
                end.

Lemma unsigned_N {n : N} (w : definitions.bv n) :
        Z.of_N (Z.to_N (definitions.bv_unsigned w)) = definitions.bv_unsigned w.
Proof.
        apply Z2N.id. apply definitions.bv_unsigned_in_range.
Qed.

Lemma ltu_reg (x y : Z) :
        rv64d.zopz0zI_u (rv64d.regval_from_reg (definitions.Z_to_bv 64 x))
                (rv64d.regval_from_reg (definitions.Z_to_bv 64 y))
        = Z.ltb (x mod 2 ^ 64) (y mod 2 ^ 64).
Proof.
        unfold rv64d.zopz0zI_u, rv64d.regval_from_reg, Operators_mwords.uint,
                MachineWord.MachineWord.word_to_N.
        rewrite !unsigned_N. reflexivity.
Qed.

Lemma geu_reg (x y : Z) :
        rv64d.zopz0zKzJ_u (rv64d.regval_from_reg (definitions.Z_to_bv 64 x))
                (rv64d.regval_from_reg (definitions.Z_to_bv 64 y))
        = Z.geb (x mod 2 ^ 64) (y mod 2 ^ 64).
Proof.
        unfold rv64d.zopz0zKzJ_u, rv64d.regval_from_reg, Operators_mwords.uint,
                MachineWord.MachineWord.word_to_N.
        rewrite !unsigned_N. reflexivity.
Qed.

Lemma signed_small (x : Z) :
        (- 2 ^ 63 <= x < 2 ^ 63 ->
                definitions.bv_signed (definitions.Z_to_bv 64 x) = x)%Z.
Proof.
        intros Hx. rewrite definitions.Z_to_bv_signed. apply definitions.bv_swrap_small.
        assert (Hh : definitions.bv_half_modulus 64 = (2 ^ 63)%Z) by reflexivity.
        rewrite Hh. lia.
Qed.

Lemma lt_reg (x y : Z) :
        (- 2 ^ 63 <= x < 2 ^ 63 ->
        - 2 ^ 63 <= y < 2 ^ 63 ->
                rv64d.zopz0zI_s (rv64d.regval_from_reg (definitions.Z_to_bv 64 x))
                        (rv64d.regval_from_reg (definitions.Z_to_bv 64 y))
                = Z.ltb x y)%Z.
Proof.
        intros Hx Hy. unfold rv64d.zopz0zI_s, rv64d.regval_from_reg, Operators_mwords.sint,
                MachineWord.MachineWord.word_to_Z.
        word_bare. rewrite !signed_small by assumption. reflexivity.
Qed.

Lemma ge_reg (x y : Z) :
        (- 2 ^ 63 <= x < 2 ^ 63 ->
        - 2 ^ 63 <= y < 2 ^ 63 ->
                rv64d.zopz0zKzJ_s (rv64d.regval_from_reg (definitions.Z_to_bv 64 x))
                        (rv64d.regval_from_reg (definitions.Z_to_bv 64 y))
                = Z.geb x y)%Z.
Proof.
        intros Hx Hy. unfold rv64d.zopz0zKzJ_s, rv64d.regval_from_reg, Operators_mwords.sint,
                MachineWord.MachineWord.word_to_Z.
        word_bare. rewrite !signed_small by assumption. reflexivity.
Qed.

Lemma shiftr_unsigned (n : N) (x y : definitions.bv n) :
        definitions.bv_unsigned (definitions.bv_shiftr x y)
        = Z.shiftr (definitions.bv_unsigned x) (definitions.bv_unsigned y).
Proof.
        rewrite definitions.bv_shiftr_unsigned. reflexivity.
Qed.

(* A reg of a state after a memory write: that of the state before. *)
Ltac ev_lookup_fast r s e ::=
        ev_strip r s ltac:(fun s' =>
                lazymatch s' with
                        | set_reg _ ?v _ =>
                                let T := type of v in
                                unify e v;
                                exact (eq_refl (A := T) v)
                        | {| st_regs := st_regs ?s0; st_mem := _ |} =>
                                ev_lookup_fast r s0 e
                        | _ =>
                                first
                                        [ lazymatch goal with
                                                | H : T.register_lookup r (st_regs s') = ?c |- _ =>
                                                        unify e c;
                                                        exact H
                                                end
                                        | let v := constr:(T.register_lookup r (st_regs s')) in
                                          let T := type of v in
                                          unify e v;
                                          exact (eq_refl (A := T) v) ]
                        end).

(* The memory of a store: the base state of `s'`, its memory equal to `m`. *)
Lemma only_mem l s S m m' :
        m' = m ->
        only l s S ->
                only l (Build_state (st_regs s) m) (Build_state (st_regs S) m').
Proof.
        intros -> (_ & H). split; [ reflexivity | exact H ].
Qed.

(* Closed powers of 2 and closed bv_half_modulus / bv_modulus as literals. *)
Ltac lit_pow :=
        repeat match goal with
                | |- context [(2 ^ ?k)%Z] =>
                        is_closed k;
                        let v := eval vm_compute in (2 ^ k)%Z in
                        word_is_literal v; change (2 ^ k)%Z with v
                | |- context [definitions.bv_half_modulus ?k] =>
                        is_closed k;
                        let v := eval vm_compute in (definitions.bv_half_modulus k) in
                        word_is_literal v; change (definitions.bv_half_modulus k) with v
                | |- context [definitions.bv_modulus ?k] =>
                        is_closed k;
                        let v := eval vm_compute in (definitions.bv_modulus k) in
                        word_is_literal v; change (definitions.bv_modulus k) with v
                end.


(* ========================================================================== *)
(* Conditions on unknown regs                                                 *)
(* ========================================================================== *)

Lemma zero_reg_Z :
        rv64d.zero_reg = definitions.Z_to_bv 64 0.
Proof.
        apply definitions.bv_eq. vm_compute. reflexivity.
Qed.

(* A boolean of comparisons of integers, decided by `lia`. *)
Ltac zbool :=
        repeat match goal with
                | |- context [Z.geb ?a ?b] => rewrite (Z.geb_leb a b)
                | |- context [Z.gtb ?a ?b] => rewrite (Z.gtb_ltb a b)
                end;
        repeat match goal with
                | |- context [Z.eqb ?a ?b] => destruct (Z.eqb_spec a b)
                | |- context [Z.ltb ?a ?b] => destruct (Z.ltb_spec a b)
                | |- context [Z.leb ?a ?b] => destruct (Z.leb_spec a b)
                end;
        cbn [negb];
        first [ reflexivity | exfalso; lia ].

(* `t = c`, `t` a comparison of the values of two regs. *)
Ltac cmp_prove :=
        unfold rv64d.__id, rv64d.regval_from_reg, Operators_mwords.neq_vec, rv64d.zopz0zI_u,
                rv64d.zopz0zKzJ_u, rv64d.zopz0zI_s, rv64d.zopz0zKzJ_s,
                Operators_mwords.uint, Operators_mwords.sint,
                MachineWord.MachineWord.word_to_N, MachineWord.MachineWord.word_to_Z;
        word_bare;
        rewrite ?zero_reg_Z;
        rewrite ?U2.eq_vec_unsigned;
        rewrite ?unsigned_N;
        rewrite ?definitions.Z_to_bv_signed;
        rewrite ?Z_to_bv_mod;
        unfold definitions.bv_swrap, definitions.bv_wrap;
        lit_pow;
        zbool.

Ltac cmp_decide t :=
        first
                [ let E := fresh "Ec" in
                  assert (E : t = true) by cmp_prove;
                  ev_replace E
                | let E := fresh "Ec" in
                  assert (E : t = false) by cmp_prove;
                  ev_replace E ].

Ltac ev_extra ::=
        first
                [ match goal with
                        | |- context [@Operators_mwords.eq_vec ?n (rv64d.regval_from_reg ?a) (rv64d.regval_from_reg ?b)] =>
                                cmp_decide (@Operators_mwords.eq_vec n (rv64d.regval_from_reg a) (rv64d.regval_from_reg b))
                        | |- context [@Operators_mwords.neq_vec ?n (rv64d.regval_from_reg ?a) (rv64d.regval_from_reg ?b)] =>
                                cmp_decide (@Operators_mwords.neq_vec n (rv64d.regval_from_reg a) (rv64d.regval_from_reg b))
                        | |- context [@rv64d.zopz0zI_u ?n (rv64d.regval_from_reg ?a) (rv64d.regval_from_reg ?b)] =>
                                cmp_decide (@rv64d.zopz0zI_u n (rv64d.regval_from_reg a) (rv64d.regval_from_reg b))
                        | |- context [@rv64d.zopz0zKzJ_u ?n (rv64d.regval_from_reg ?a) (rv64d.regval_from_reg ?b)] =>
                                cmp_decide (@rv64d.zopz0zKzJ_u n (rv64d.regval_from_reg a) (rv64d.regval_from_reg b))
                        | |- context [@rv64d.zopz0zI_s ?n (rv64d.regval_from_reg ?a) (rv64d.regval_from_reg ?b)] =>
                                cmp_decide (@rv64d.zopz0zI_s n (rv64d.regval_from_reg a) (rv64d.regval_from_reg b))
                        | |- context [@rv64d.zopz0zKzJ_s ?n (rv64d.regval_from_reg ?a) (rv64d.regval_from_reg ?b)] =>
                                cmp_decide (@rv64d.zopz0zKzJ_s n (rv64d.regval_from_reg a) (rv64d.regval_from_reg b))
                        end
                | progress (try unfold rv64d.is_aligned_paddr; try unfold rv64d.is_aligned_vaddr);
                  cbv beta iota ].

(* More operations on words of unknown value: the unsigned value. *)
Ltac word_more :=
        word_bare;
        repeat match goal with
                | |- context [@definitions.bv_unsigned ?k (@Operators_mwords.subrange_vec_dec ?n ?v ?m ?o)] =>
                        let H := fresh "H" in
                        assert (H : (@definitions.bv_unsigned k (@Operators_mwords.subrange_vec_dec n v m o)
                                = (definitions.bv_unsigned v / 2 ^ o) mod 2 ^ (m - o + 1))%Z)
                                by (apply (@U2.subrange_unsigned n v m o); lia);
                        rewrite H; clear H
                | |- context [@riscv_extras.shift_bits_right ?n ?m ?x ?c] =>
                        change (@riscv_extras.shift_bits_right n m x c)
                                with (@definitions.bv_shiftr (MachineWord.MachineWord.Z_idx n) x
                                        (MachineWord.MachineWord.N_to_word (MachineWord.MachineWord.Z_idx n)
                                                (MachineWord.MachineWord.Z_idx (Operators_mwords.uint c))));
                        unfold Operators_mwords.uint, MachineWord.MachineWord.word_to_N; word_bare
                | |- context [@riscv_extras.shift_bits_left ?n ?m ?x ?c] =>
                        change (@riscv_extras.shift_bits_left n m x c)
                                with (@definitions.bv_shiftl (MachineWord.MachineWord.Z_idx n) x
                                        (MachineWord.MachineWord.N_to_word (MachineWord.MachineWord.Z_idx n)
                                                (MachineWord.MachineWord.Z_idx (Operators_mwords.uint c))));
                        unfold Operators_mwords.uint, MachineWord.MachineWord.word_to_N; word_bare
                | |- context [definitions.bv_unsigned (definitions.bv_shiftr _ _)] =>
                        rewrite definitions.bv_shiftr_unsigned
                | |- context [definitions.bv_unsigned (definitions.bv_shiftl _ _)] =>
                        rewrite definitions.bv_shiftl_unsigned
                | |- context [@definitions.bv_unsigned ?k (@Operators_mwords.sub_vec ?n ?x ?y)] =>
                        let H := fresh "H" in
                        assert (H : (@definitions.bv_unsigned k (@Operators_mwords.sub_vec n x y)
                                = (definitions.bv_unsigned x - definitions.bv_unsigned y)
                                        mod 2 ^ Z.of_N (MachineWord.MachineWord.Z_idx n))%Z)
                                by reflexivity;
                        rewrite H; clear H
                | |- context [@definitions.bv_unsigned ?k (@Operators_mwords.or_vec ?n ?x ?y)] =>
                        let H := fresh "H" in
                        assert (H : @definitions.bv_unsigned k (@Operators_mwords.or_vec n x y)
                                = Z.lor (definitions.bv_unsigned x) (definitions.bv_unsigned y))
                                by reflexivity;
                        rewrite H; clear H
                | |- context [@definitions.bv_unsigned ?k (@Operators_mwords.xor_vec ?n ?x ?y)] =>
                        let H := fresh "H" in
                        assert (H : @definitions.bv_unsigned k (@Operators_mwords.xor_vec n x y)
                                = Z.lxor (definitions.bv_unsigned x) (definitions.bv_unsigned y))
                                by reflexivity;
                        rewrite H; clear H
                end.

(* Bitwise operations and the 64-bit wrap. *)
Lemma lor_mod_pow2 (a b n : Z) :
        (0 <= n -> Z.lor (a mod 2 ^ n) (b mod 2 ^ n) = Z.lor a b mod 2 ^ n)%Z.
Proof.
        intros Hn. apply Z.bits_inj'. intros i Hi. rewrite Z.lor_spec.
        destruct (Z.lt_ge_cases i n).
        - rewrite !Z.mod_pow2_bits_low by lia. rewrite Z.lor_spec. reflexivity.
        - rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Lemma land_mod_pow2 (a b n : Z) :
        (0 <= n -> Z.land (a mod 2 ^ n) (b mod 2 ^ n) = Z.land a b mod 2 ^ n)%Z.
Proof.
        intros Hn. apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec.
        destruct (Z.lt_ge_cases i n).
        - rewrite !Z.mod_pow2_bits_low by lia. rewrite Z.land_spec. reflexivity.
        - rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Lemma lxor_mod_pow2 (a b n : Z) :
        (0 <= n -> Z.lxor (a mod 2 ^ n) (b mod 2 ^ n) = Z.lxor a b mod 2 ^ n)%Z.
Proof.
        intros Hn. apply Z.bits_inj'. intros i Hi. rewrite Z.lxor_spec.
        destruct (Z.lt_ge_cases i n).
        - rewrite !Z.mod_pow2_bits_low by lia. rewrite Z.lxor_spec. reflexivity.
        - rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Lemma lor_mod64 (a b : Z) :
        (Z.lor (a mod 18446744073709551616) (b mod 18446744073709551616)
                = Z.lor a b mod 18446744073709551616)%Z.
Proof.
        exact (lor_mod_pow2 a b 64 ltac:(lia)).
Qed.

Lemma land_mod64 (a b : Z) :
        (Z.land (a mod 18446744073709551616) (b mod 18446744073709551616)
                = Z.land a b mod 18446744073709551616)%Z.
Proof.
        exact (land_mod_pow2 a b 64 ltac:(lia)).
Qed.

Lemma lxor_mod64 (a b : Z) :
        (Z.lxor (a mod 18446744073709551616) (b mod 18446744073709551616)
                = Z.lxor a b mod 18446744073709551616)%Z.
Proof.
        exact (lxor_mod_pow2 a b 64 ltac:(lia)).
Qed.

Lemma lor_mod64_c (a c : Z) :
        (0 <= c < 18446744073709551616 ->
                Z.lor (a mod 18446744073709551616) c = Z.lor a c mod 18446744073709551616)%Z.
Proof.
        intros Hc. rewrite <- lor_mod64. rewrite (Z.mod_small c) by exact Hc. reflexivity.
Qed.

Lemma land_mod64_c (a c : Z) :
        (0 <= c < 18446744073709551616 ->
                Z.land (a mod 18446744073709551616) c = Z.land a c mod 18446744073709551616)%Z.
Proof.
        intros Hc. rewrite <- land_mod64. rewrite (Z.mod_small c) by exact Hc. reflexivity.
Qed.

Lemma lxor_mod64_c (a c : Z) :
        (0 <= c < 18446744073709551616 ->
                Z.lxor (a mod 18446744073709551616) c = Z.lxor a c mod 18446744073709551616)%Z.
Proof.
        intros Hc. rewrite <- lxor_mod64. rewrite (Z.mod_small c) by exact Hc. reflexivity.
Qed.

(* Bitwise operations, shifts and sign tests of integers: before `lia`. *)
Ltac bits_fin :=
        rewrite ?lor_mod64, ?land_mod64, ?lxor_mod64;
        repeat match goal with
                | |- context [Z.lor (?a mod 18446744073709551616) ?c] =>
                        is_closed c; rewrite (lor_mod64_c a c) by lia
                | |- context [Z.land (?a mod 18446744073709551616) ?c] =>
                        is_closed c; rewrite (land_mod64_c a c) by lia
                | |- context [Z.lxor (?a mod 18446744073709551616) ?c] =>
                        is_closed c; rewrite (lxor_mod64_c a c) by lia
                end;
        repeat match goal with
                | |- context [Z.shiftl ?x ?k] => rewrite (Z.shiftl_mul_pow2 x k) by lia
                end;
        lit_pow;
        repeat match goal with
                | |- context [if (?a <? ?b)%Z then _ else _] => destruct (Z.ltb_spec a b)
                end.

Ltac word_rw :=
        repeat match goal with
                | |- context [@definitions.bv_unsigned ?k (@Operators_mwords.add_vec ?n ?x ?y)] =>
                        let H := fresh "H" in
                        assert (H : (@definitions.bv_unsigned k (@Operators_mwords.add_vec n x y)
                                = (definitions.bv_unsigned x + definitions.bv_unsigned y) mod 2 ^ Z.of_N (MachineWord.MachineWord.Z_idx n))%Z)
                                by exact (add_vec_mod (n := n) x y);
                        rewrite H; clear H
                | |- context [@definitions.bv_unsigned ?k (@Operators_mwords.and_vec ?n ?x ?y)] =>
                        let H := fresh "H" in
                        assert (H : @definitions.bv_unsigned k (@Operators_mwords.and_vec n x y)
                                = Z.land (definitions.bv_unsigned x) (definitions.bv_unsigned y))
                                by exact (and_vec_land (n := n) x y);
                        rewrite H; clear H
                | |- context [@definitions.bv_unsigned ?k (@rv64d.sign_extend' ?n ?m ?v)] =>
                        let H := fresh "H" in
                        assert (H : (@definitions.bv_unsigned k (@rv64d.sign_extend' n m v)
                                = definitions.bv_swrap (MachineWord.MachineWord.Z_idx n) (definitions.bv_unsigned v) mod 2 ^ Z.of_N (MachineWord.MachineWord.Z_idx m))%Z)
                                by exact (sign_extend_mod (n := n) m v);
                        rewrite H; clear H
                | |- context [@definitions.bv_unsigned ?k (@rv64d_types.zero_extend' ?n ?m ?v)] =>
                        let H := fresh "H" in
                        assert (H : (@definitions.bv_unsigned k (@rv64d_types.zero_extend' n m v)
                                = definitions.bv_unsigned v mod 2 ^ Z.of_N (MachineWord.MachineWord.Z_idx m))%Z)
                                by exact (zero_extend_mod (n := n) m v);
                        rewrite H; clear H
                | |- context [@definitions.bv_unsigned ?k (@Operators_mwords.update_subrange_vec_dec ?n ?v ?m 0 ?w)] =>
                        let H := fresh "H" in
                        assert (H : (@definitions.bv_unsigned k (@Operators_mwords.update_subrange_vec_dec n v m 0 w)
                                = definitions.bv_unsigned w)%Z)
                                by (apply update_subrange_all; vm_compute; congruence);
                        rewrite H; clear H
                | |- context [@definitions.bv_unsigned ?k (@TypeCasts.autocast Values.mword ?m ?n ?h ?x)] =>
                        let H := fresh "H" in
                        assert (H : @definitions.bv_unsigned k (@TypeCasts.autocast Values.mword m n h x)
                                = definitions.bv_unsigned x)
                                by (apply U2.autocast_unsigned; vm_compute; reflexivity);
                        rewrite H; clear H
                | |- context [@definitions.bv_unsigned ?k (@TypeCasts.cast_N ?T ?m ?n ?x ?e)] =>
                        let H := fresh "H" in
                        assert (H : @definitions.bv_unsigned k (@TypeCasts.cast_N T m n x e) = definitions.bv_unsigned x)
                                by exact (cast_N_unsigned m n e x);
                        rewrite H; clear H
                | |- context [@definitions.bv_unsigned ?k (@definitions.Z_to_bv ?n ?z)] =>
                        let H := fresh "H" in
                        assert (H : (@definitions.bv_unsigned k (@definitions.Z_to_bv n z) = z mod 2 ^ Z.of_N n)%Z)
                                by exact (Z_to_bv_mod n z);
                        rewrite H; clear H
                end;
        repeat match goal with
                | |- context [definitions.bv_unsigned ?x] =>
                        is_closed x;
                        let v := eval vm_compute in (definitions.bv_unsigned x) in
                        word_is_literal v;
                        change (definitions.bv_unsigned x) with v
                | |- context [Z.of_N ?e] =>
                        is_closed e;
                        let v := eval vm_compute in (Z.of_N e) in
                        word_is_literal v;
                        change (Z.of_N e) with v
                | |- context [MachineWord.MachineWord.Z_idx ?n] =>
                        is_closed n;
                        let v := eval vm_compute in (MachineWord.MachineWord.Z_idx n) in
                        lazymatch v with N0 => idtac | Npos _ => idtac end;
                        change (MachineWord.MachineWord.Z_idx n) with v
                end.

(* `if c then a else a`, `c` closed, becomes `a` (by conversion: under the
        widths of words, where a rewrite is ill-typed). *)
Ltac if_closed :=
        repeat match goal with
                | |- context [if ?c then ?a else ?a] =>
                        is_closed c; change (if c then a else a) with a
                end.

(* `w = Z_to_bv 64 e`, `w` a result of Sail's operations on unknowns. *)
Ltac val_bits :=
        unfold rv64d.regval_into_reg, rv64d.regval_from_reg, rv64d.extend_value in *;
        apply definitions.bv_eq;
        unfold definitions.bv_signed;
        if_closed;
        repeat first [ progress word_rw | progress word_more ];
        unfold definitions.bv_swrap, definitions.bv_wrap;
        lit_pow; rewrite ?Z.shiftr_div_pow2 by lia; bits_fin; lia.

(* The value of a reg after a step, unknowns allowed. *)
Ltac val_tac :=
        rewrite ?lookup_if;
        repeat first
                [ rewrite lookup_set_same
                | rewrite lookup_set_other by reflexivity ];
        rewrite ?if_same;
        first
                [ lazymatch goal with |- ?a = ?a => reflexivity end
                | assumption
                | (lazymatch goal with |- ?a = ?b => is_closed a; is_closed b end;
                   apply definitions.bv_eq; vm_compute; reflexivity)
                | (word_closed; val_bits) ].

Ltac sym_tac conf :=
        intros;
        conf;
        repeat match goal with
                | H : mem_word _ _ _ |- _ => unfold mem_word in H
                end;
        lazymatch goal with
                | |- exists _, outcome _ ?s _ /\ _ => ev_base s
                end;
        eexists; split;
        [ eapply outcome_conv; [ ev | reflexivity ]
        | split;
                [ only_tac
                | repeat match goal with |- _ /\ _ => split end; val_tac ] ].


(* ========================================================================== *)
(* Returns to an unknown even address (fib's)                                 *)
(* ========================================================================== *)

Lemma ret_target (r : Z) (x : Values.mword 64) (z : Values.mword 1) :
        (definitions.bv_unsigned x = 0 ->
        definitions.bv_unsigned z = 0 ->
        r mod 2 = 0 ->
                Operators_mwords.update_vec_dec
                        (Operators_mwords.add_vec (definitions.Z_to_bv 64 r : Values.mword 64) x) 0 z
                = definitions.Z_to_bv 64 r)%Z.
Proof.
        intros Hx Hz Hr. apply definitions.bv_eq.
        rewrite U2.update0_unsigned, Hz.
        rewrite (add_vec_mod (n := 64) (definitions.Z_to_bv 64 r) x), Hx.
        repeat match goal with
                | |- context [?u] =>
                        lazymatch u with definitions.bv_unsigned (definitions.Z_to_bv 64 r) => idtac end;
                        let H := fresh "H" in
                        assert (H : (u = r mod 18446744073709551616)%Z) by exact (Z_to_bv_mod 64 r);
                        rewrite H; clear H
                end.
        change (2 ^ Z.of_N (MachineWord.MachineWord.Z_idx 64))%Z with 18446744073709551616%Z.
        rewrite !Z.add_0_r, Z.mod_mod by lia.
        assert (He : ((r mod 18446744073709551616) mod 2 = 0)%Z).
        { rewrite Z.mod_mod_divide; [exact Hr |]. exists 9223372036854775808%Z. reflexivity. }
        pose proof (Z.div_mod (r mod 18446744073709551616) 2 ltac:(lia))%Z. lia.
Qed.

Ltac ret_pc Hr :=
        rewrite ?lookup_if;
        repeat first
                [ rewrite lookup_set_same
                | rewrite lookup_set_other by reflexivity ];
        rewrite ?if_same;
        unfold rv64d.regval_into_reg, rv64d.regval_from_reg;
        apply ret_target; [reflexivity | reflexivity | exact Hr].

(* The memory after a store, and the regs as `only`. *)
(* A goal of a store, after `only_tac. all: apply only_mem; [ f_equal | only_tac ].
        all: cbn [I.WriteReq.value].` *)


(* The page mask of Sail: the address without its low 12 bits. *)
Lemma land_page (x : Z) :
        (0 <= x < 18446744073709551616 ->
                Z.land x 18446744073709547520 = x - x mod 4096)%Z.
Proof.
        intros Hx.
        replace (x - x mod 4096)%Z with (Z.shiftl (Z.shiftr x 12) 12).
        2: { rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
             pose proof (Z.div_mod x 4096). lia. }
        apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec.
        destruct (Z.lt_ge_cases i 12).
        - rewrite Z.shiftl_spec_low by lia.
          replace 18446744073709547520%Z with (Z.shiftl (Z.ones 52) 12) by reflexivity.
          rewrite (Z.shiftl_spec_low _ 12 i) by lia. apply andb_false_r.
        - rewrite Z.shiftl_spec_high by lia. rewrite Z.shiftr_spec by lia.
          replace (i - 12 + 12)%Z with i by lia.
          destruct (Z.lt_ge_cases i 64).
          + replace 18446744073709547520%Z with (Z.shiftl (Z.ones 52) 12) by reflexivity.
            rewrite Z.shiftl_spec_high by lia. rewrite Z.ones_spec_low by lia. apply andb_true_r.
          + rewrite (Z.bits_above_log2 x i).
            * reflexivity.
            * lia.
            * destruct (Z.eq_dec x 0) as [-> | Hn].
              { simpl. lia. }
              { pose proof (Z.log2_lt_pow2 x 64 ltac:(lia)). lia. }
Qed.

Ltac mask_fin :=
        repeat match goal with
                | |- context [Z.land ?x 18446744073709547520] =>
                        rewrite (land_page x) by lia
                end.

(* Redundant 64-bit wraps. *)
Ltac mod_simp :=
        rewrite ?Zmod_mod, ?Z.add_0_r, ?Z.mul_0_l, ?Z.mul_0_r;
        repeat match goal with
                | |- context [(?x mod 18446744073709551616)%Z] =>
                        rewrite (Z.mod_small x 18446744073709551616) by lia
                end.

(* Closed integers of a small goal: literals. *)
Ltac z_closed :=
        repeat match goal with
                | |- context [?z] =>
                        let T := type of z in
                        constr_eq T Z;
                        is_closed z;
                        assert_fails (word_is_literal z);
                        let v := eval vm_compute in z in
                        word_is_literal v;
                        change z with v
                end.

(* The bounds of a subrange, closed: literals. *)
Ltac sub_closed :=
        repeat match goal with
                | |- context [@Operators_mwords.subrange_vec_dec ?n ?v ?m ?o] =>
                        is_closed m; is_closed o;
                        let m' := eval vm_compute in m in
                        let o' := eval vm_compute in o in
                        word_is_literal m'; word_is_literal o';
                        assert_fails (constr_eq m m'; constr_eq o o');
                        change (@Operators_mwords.subrange_vec_dec n v m o)
                                with (@Operators_mwords.subrange_vec_dec n v m' o')
                end.

(* `if c then a else b`, `c` closed: its branch. *)
Ltac if_red :=
        repeat match goal with
                | |- context [if ?c then ?a else ?b] =>
                        is_closed c;
                        let v := eval vm_compute in c in
                        lazymatch v with
                                | true => change (if c then a else b) with a
                                | false => change (if c then a else b) with b
                                end
                end.

(* The address computations of Sail, as words. *)
Ltac addr_unfold :=
        if_red;
        unfold rv64d.pm_transform_PA, rv64d.pm_transform_VA, rv64d.bits_of_virtaddr,
                rv64d.bits_of_physaddr, Operators_mwords.add_vec_int, Operators_mwords.sub_vec_int;
        cbv beta iota.

Ltac bool_rw :=
        unfold conf_memory_addr, conf_memory_size, conf_stack_addr, conf_stack_size in *;
        addr_unfold;
        unfold rv64d.__id, rv64d.regval_from_reg, Operators_mwords.neq_vec, rv64d.zopz0zI_u,
                rv64d.zopz0zKzJ_u, rv64d.zopz0zI_s, rv64d.zopz0zKzJ_s,
                rv64d.zopz0zIzJ_u, rv64d.zopz0zK_u, rv64d.zopz0zIzJ_s, rv64d.zopz0zK_s,
                Operators_mwords.uint, Operators_mwords.sint,
                MachineWord.MachineWord.word_to_N, MachineWord.MachineWord.word_to_Z;
        word_bare;
        rewrite ?zero_reg_Z;
        rewrite ?U2.eq_vec_unsigned;
        rewrite ?unsigned_N;
        word_closed; sub_closed;
        repeat first [ progress word_rw | progress word_more ];
        rewrite ?definitions.Z_to_bv_signed;
        rewrite ?Z_to_bv_mod;
        unfold definitions.bv_swrap, definitions.bv_wrap;
        lit_pow; rewrite ?Z.shiftr_div_pow2, ?Z.div_1_r by lia; mask_fin; bits_fin; z_closed; mod_simp.

(* A condition on words of unknown value: true or false, by `lia`. *)
Ltac bool_prove :=
        unfold conf_memory_addr, conf_memory_size, conf_stack_addr, conf_stack_size in *;
        addr_unfold;
        unfold rv64d.__id, rv64d.regval_from_reg, Operators_mwords.neq_vec, rv64d.zopz0zI_u,
                rv64d.zopz0zKzJ_u, rv64d.zopz0zI_s, rv64d.zopz0zKzJ_s,
                rv64d.zopz0zIzJ_u, rv64d.zopz0zK_u, rv64d.zopz0zIzJ_s, rv64d.zopz0zK_s,
                Operators_mwords.uint, Operators_mwords.sint,
                MachineWord.MachineWord.word_to_N, MachineWord.MachineWord.word_to_Z;
        word_bare;
        rewrite ?zero_reg_Z;
        rewrite ?U2.eq_vec_unsigned;
        rewrite ?unsigned_N;
        word_closed; sub_closed;
        repeat first [ progress word_rw | progress word_more ];
        rewrite ?definitions.Z_to_bv_signed;
        rewrite ?Z_to_bv_mod;
        unfold definitions.bv_swrap, definitions.bv_wrap;
        lit_pow; rewrite ?Z.shiftr_div_pow2, ?Z.div_1_r by lia; mask_fin; bits_fin;
        z_closed; mod_simp; zbool.

(* The PMA region of an address of unknown value. *)
Ltac pma_prove :=
        unfold rv64d.matching_pma_region, conf_pma_regions;
        cbn [rv64d.matching_pma_region_bits_range];
        repeat match goal with
                | |- context [if ?c then _ else _] =>
                        let E := fresh "Er" in
                        first
                                [ assert (E : c = true)
                                        by (unfold rv64d.range_subset, conf_pma_region_code,
                                                conf_pma_region_memory, conf_pma_region_stack;
                                            cbn [T.PMA_Region_base T.PMA_Region_size]; bool_prove)
                                | assert (E : c = false)
                                        by (unfold rv64d.range_subset, conf_pma_region_code,
                                                conf_pma_region_memory, conf_pma_region_stack;
                                            cbn [T.PMA_Region_base T.PMA_Region_size]; bool_prove) ];
                        rewrite E; clear E
                end;
        reflexivity.

Ltac pma_decide t :=
        first
                [ let E := fresh "Ep" in
                  assert (E : t = Some conf_pma_region_memory) by pma_prove;
                  ev_replace E
                | let E := fresh "Ep" in
                  assert (E : t = Some conf_pma_region_stack) by pma_prove;
                  ev_replace E ].

Ltac bool_decide t :=
        first
                [ let E := fresh "Ec" in
                  assert (E : t = true) by bool_prove;
                  ev_replace E
                | let E := fresh "Ec" in
                  assert (E : t = false) by bool_prove;
                  ev_replace E ].

Ltac ev_extra ::=
        first
                [ match goal with
                        | |- context [@Operators_mwords.eq_vec ?n (rv64d.regval_from_reg ?a) (rv64d.regval_from_reg ?b)] =>
                                cmp_decide (@Operators_mwords.eq_vec n (rv64d.regval_from_reg a) (rv64d.regval_from_reg b))
                        | |- context [@Operators_mwords.neq_vec ?n (rv64d.regval_from_reg ?a) (rv64d.regval_from_reg ?b)] =>
                                cmp_decide (@Operators_mwords.neq_vec n (rv64d.regval_from_reg a) (rv64d.regval_from_reg b))
                        | |- context [@rv64d.zopz0zI_u ?n (rv64d.regval_from_reg ?a) (rv64d.regval_from_reg ?b)] =>
                                cmp_decide (@rv64d.zopz0zI_u n (rv64d.regval_from_reg a) (rv64d.regval_from_reg b))
                        | |- context [@rv64d.zopz0zKzJ_u ?n (rv64d.regval_from_reg ?a) (rv64d.regval_from_reg ?b)] =>
                                cmp_decide (@rv64d.zopz0zKzJ_u n (rv64d.regval_from_reg a) (rv64d.regval_from_reg b))
                        | |- context [@rv64d.zopz0zI_s ?n (rv64d.regval_from_reg ?a) (rv64d.regval_from_reg ?b)] =>
                                cmp_decide (@rv64d.zopz0zI_s n (rv64d.regval_from_reg a) (rv64d.regval_from_reg b))
                        | |- context [@rv64d.zopz0zKzJ_s ?n (rv64d.regval_from_reg ?a) (rv64d.regval_from_reg ?b)] =>
                                cmp_decide (@rv64d.zopz0zKzJ_s n (rv64d.regval_from_reg a) (rv64d.regval_from_reg b))
                        end
                | progress (try unfold rv64d.is_aligned_paddr; try unfold rv64d.is_aligned_vaddr);
                  cbv beta iota
                | match goal with
                        | |- outcome (if ?c then _ else _) _ _ => bool_decide c
                        end
                | match goal with
                        | |- context [rv64d.matching_pma_region conf_pma_regions ?p ?w] =>
                                pma_decide (rv64d.matching_pma_region conf_pma_regions p w)
                        end ].

(* An `if` in the scrutinee of a `match`: closed, or decided by `lia`. *)
Ltac if_inner :=
        lazymatch goal with
                | |- outcome ?m _ _ =>
                        match m with
                                | context [if ?c then ?a else ?b] =>
                                        lazymatch type of c with bool => idtac end;
                                        first
                                                [ is_closed c;
                                                  let v := eval vm_compute in c in
                                                  lazymatch v with
                                                        | true => change (if c then a else b) with a
                                                        | false => change (if c then a else b) with b
                                                        end
                                                | bool_decide c ]
                                end
                end.

(* g_proof's `ev_stuck`, and the PMA region of an address of unknown value. *)
Ltac ev_stuck ::=
        first
                [ match goal with
                        | |- context [rv64d.matching_pma_region conf_pma_regions ?p ?w] =>
                                pma_decide (rv64d.matching_pma_region conf_pma_regions p w)
                        end
                | match goal with
                        | H : rv64d._get_Mstatus_SXL _ = _ |- _ =>
                                ev_replace H
                        | H : rv64d._get_Mstatus_MPRV _ = _ |- _ =>
                                ev_replace H
                        | |- context [rv64d._get_SEnvcfg_PMM (rv64d._update_SEnvcfg_SSE ?v ?x)] =>
                                ev_replace (U2.senvcfg_pmm_update_sse v x)
                        | H : rv64d._get_SEnvcfg_PMM _ = _ |- _ =>
                                ev_replace H
                        | H : rv64d._get_Mstatus_UXL _ = _ |- _ =>
                                ev_replace H
                        | |- context [rv64d.Mk_Satp64 _] =>
                                unfold rv64d.Mk_Satp64
                        | H : rv64d._get_Satp64_Mode _ = _ |- _ =>
                                ev_replace H
                        | H : Values.vec_access_dec _ 0 = _ |- _ =>
                                ev_replace H
                        | |- context [Operators_mwords.and_vec ?x (Values.mword_of_int 0)] =>
                                ev_replace (turtle.gen.g_proof.and_vec_zero_r x)
                        | |- context [Operators_mwords.and_vec (Values.mword_of_int 0) ?x] =>
                                ev_replace (turtle.gen.g_proof.and_vec_zero_l x)
                        | |- _ =>
                                ev_if_same
                        end
                | match goal with
                        | |- context [rv64d.pmpRangeMatch _ _ _ _] =>
                                unfold rv64d.pmpRangeMatch
                        end
                | if_inner ].

(* A goal of a store, after `only_tac. all: apply only_mem; [ f_equal | only_tac ].
        all: cbn [I.WriteReq.value].` *)
Ltac store_val :=
        first
                [ reflexivity
                | (lazymatch goal with |- ?a = ?b => is_closed a; is_closed b end;
                   apply definitions.bv_eq; vm_compute; reflexivity)
                | (word_closed; val_bits)
                | (unfold conf_memory_addr, conf_memory_size, conf_stack_addr, conf_stack_size in *;
                   cbn [I.WriteReq.pa ConcurrencyInterfaceTypes.Mem_write_request_pa];
                   if_closed; addr_unfold; word_closed; sub_closed;
                   unfold rv64d.regval_into_reg, rv64d.regval_from_reg, rv64d.extend_value in *;
                   apply definitions.bv_eq; unfold definitions.bv_signed; if_closed;
                   repeat first [ progress word_rw | progress word_more ];
                   unfold definitions.bv_swrap, definitions.bv_wrap;
                   lit_pow; rewrite ?Z.shiftr_div_pow2, ?Z.div_1_r by lia; mask_fin; bits_fin;
                   mod_simp; lia) ].

(* A store, its address of unknown value. *)
Ltac store_sym :=
        lazymatch goal with |- exists _, outcome _ ?s _ /\ _ => ev_base s end;
        eexists; split; [ eapply outcome_conv; [ ev | reflexivity ] | split ];
        [ only_tac; apply only_mem; [ f_equal | only_tac ]; cbn [I.WriteReq.value]; store_val
        | val_tac ].
