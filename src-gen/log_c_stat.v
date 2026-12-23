(* SPDX-License-Identifier: NoAssertionLicense *)
(* GENERATED_BY_AI: CLAUDE_FABLE_5_2 OR OPUS_5_5 *)

(* The contract of tl_log_stat. *)

Require Import Stdlib.Bool.Bool.
Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Strings.String.

Require Import turtle.compat.sail.riscv.prelude_all.
Require Import turtle.compat.sail.riscv.lib.unsafe.extern.prelude_all.
Require Import turtle.compat.sail.riscv.lib.conf.preserve_conf.
Require Import turtle.gen.e_proof.
Require Import turtle.gen.f_proof.
Require Import turtle.gen.g_proof.
Require Import turtle.gen.i_proof.
Require Import turtle.gen.j_proof.
Require Import turtle.gen.k_proof.
Require Import turtle.gen.m_proof.
Require Import turtle.demo.log.conf_default.
Require Import turtle.demo.log.tl_log_impl.
Require Import turtle.demo.log.tl_log_spec.
Require Import turtle.demo.log.thm_def.
Require Import turtle.demo.log.gen.log_mem.
Require Import turtle.demo.log.gen.log_if.
Require Import turtle.demo.log.gen.log_base.
Require Import turtle.demo.log.gen.log_file.
Require Import turtle.demo.log.gen.log_tac.
Require Import turtle.demo.log.gen.ins_stat_0_0.
Require Import turtle.demo.log.gen.ins_stat_0_1.
Require Import turtle.demo.log.gen.ins_stat_0_2.
Require Import turtle.demo.log.gen.ins_stat_0_3.
Require Import turtle.demo.log.gen.ins_stat_0_4.
Require Import turtle.demo.log.gen.ins_stat_0_5.
Require Import turtle.demo.log.gen.ins_stat_0_6.
Require Import turtle.demo.log.gen.ins_stat_0_7.
Require Import turtle.demo.log.gen.ins_stat_0_8.
Require Import turtle.demo.log.gen.ins_stat_1_0.
Require Import turtle.demo.log.gen.ins_stat_1_1.
Require Import turtle.demo.log.gen.ins_stat_1_2.
Require Import turtle.demo.log.gen.ins_stat_1_3.
Require Import turtle.demo.log.gen.ins_stat_1_4.
Require Import turtle.demo.log.gen.ins_stat_1_5.
Require Import turtle.demo.log.gen.ins_stat_1_6.
Require Import turtle.demo.log.gen.ins_stat_1_7.
Require Import turtle.demo.log.gen.ins_stat_2.

Module T := rv64d_types.
Module L := turtle.demo.log.tl_log_spec_tla.
Module FT := turtle.demo.log.tl_file_spec_tla.
Module FG := turtle.demo.log.tl_file_spec.
Module U2 := turtle.gen.d_proof.

#[local] Open Scope Z_scope.

(* ========================================================================== *)
(* Arithmetic                                                                 *)
(* ========================================================================== *)

(* The value of `lw`: the word, sign extended. *)
Definition stat_sx (v : Z) : Z :=
        if v <? 2 ^ 31 then v else v - 2 ^ 32.

Lemma stat_sx_lo v :
        v < 2 ^ 31 ->
                stat_sx v = v.
Proof.
        intros H. unfold stat_sx. destruct (Z.ltb_spec v (2 ^ 31)); [reflexivity | lia].
Qed.

Lemma stat_sx_hi v :
        2 ^ 31 <= v ->
                stat_sx v = v - 2 ^ 32.
Proof.
        intros H. unfold stat_sx. destruct (Z.ltb_spec v (2 ^ 31)); [lia | reflexivity].
Qed.

Lemma stat_sx_eq1 v :
        v = 1 ->
                stat_sx v mod 2 ^ 64 = 1 mod 2 ^ 64.
Proof.
        intros ->. reflexivity.
Qed.

Lemma stat_sx_ne1 v :
        0 <= v < 2 ^ 32 ->
        v <> 1 ->
                stat_sx v mod 2 ^ 64 <> 1 mod 2 ^ 64.
Proof.
        intros H E. change (1 mod 2 ^ 64) with 1.
        destruct (Z_lt_le_dec v (2 ^ 31)) as [L1 | L1].
        - rewrite (stat_sx_lo v L1). rewrite Z.mod_small by lia. exact E.
        - rewrite (stat_sx_hi v L1).
          replace (v - 2 ^ 32) with ((v - 2 ^ 32 + 2 ^ 64) + (-1) * 2 ^ 64) by ring.
          rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. lia.
Qed.

Lemma stat_unsigned x :
        0 <= x < 2 ^ 64 ->
                definitions.bv_unsigned (definitions.Z_to_bv 64 x) = x.
Proof.
        intros H. apply definitions.Z_to_bv_small. unfold definitions.bv_modulus. exact H.
Qed.

Lemma stat_bv_range (a : definitions.bv 64) :
        0 <= definitions.bv_unsigned a < 2 ^ 64.
Proof.
        pose proof (definitions.bv_unsigned_in_range _ a) as Hr.
        unfold definitions.bv_modulus in Hr. exact Hr.
Qed.

(* ========================================================================== *)
(* Regs                                                                       *)
(* ========================================================================== *)

Lemma stat_signed_of rr v s :
        reg rr v s ->
        - 2 ^ 63 <= v < 2 ^ 63 ->
                _state_regs_to_signed_z s rr = v.
Proof.
        unfold reg, _state_regs_to_signed_z, st_regs_read, _regs_read. intros H Hv. rewrite H.
        rewrite definitions.Z_to_bv_signed. apply definitions.bv_swrap_small.
        change (definitions.bv_half_modulus 64) with (2 ^ 63). lia.
Qed.

Lemma stat_sres0 v s :
        reg T.x10 v s ->
        - 2 ^ 63 <= v < 2 ^ 63 ->
                abi_signed_res0 s = v.
Proof.
        exact (stat_signed_of T.x10 v s).
Qed.

(* The clock. *)
Definition stat_tk : list T.register :=
        T.R_bitvector_64 T.mcycle :: T.R_bitvector_64 T.mtime :: nil.

Lemma stat_tk_trans a b c :
        only stat_tk a b ->
        only stat_tk b c ->
                only stat_tk a c.
Proof.
        intros (H1 & H2) (H3 & H4). split; [congruence |].
        intros r Hr. rewrite (H4 r Hr). exact (H2 r Hr).
Qed.

Lemma stat_tk_lab l s :
        only stat_tk l s ->
                lab_eq l s.
Proof.
        intros H. pose proof (abi_stepcond_only stat_tk l s eq_refl H) as Ha.
        split; [exact Ha |]. split; [exact (abi_stepcond_sym _ _ Ha) |].
        split; [exact (proj1 H) |].
        unfold abi_ra, abi_arg0, abi_arg1, abi_a0, abi_a1, abi_signed_arg2, abi_signed_a2,
                _state_regs_to_z, _state_regs_to_signed_z, st_regs_read, _regs_read.
        rewrite !(proj2 H) by reflexivity. repeat split.
Qed.

Lemma stat_a0_tk l s :
        only stat_tk l s ->
                reg T.x10 (abi_arg0 l) s.
Proof.
        intros H. exact (reg_only _ _ _ _ _ H (abi_reg T.x10 l) eq_refl).
Qed.

(* ========================================================================== *)
(* The buffer                                                                 *)
(* ========================================================================== *)

(* The region of the buffer, as the store lemmas take it. *)
Definition stat_rg (a : Z) : Prop :=
        0x100000 <= a <= 0x100000 + 0x100000 - 32
        \/ 0x3ffffff000 <= a <= 0x3ffffff000 + 4096 - 32.

(* The buffer of a call: in memory or stack, above the data of tl_log. *)
Lemma stat_pre l :
        _pc_addr l = 0x12400 ->
        E_precond e_static l ->
                stat_rg (abi_arg0 l)
                /\ 0x100030 <= abi_arg0 l
                /\ abi_arg0 l + 32 <= 2 ^ 64
                /\ addr_not_in_tl_log e_static (abi_arg0 l) 32.
Proof.
        intros H0 (_ & _ & _ & _ & _ & _ & P6 & _ & _ & P9 & _).
        pose proof (P6 H0) as Hn. pose proof (P9 H0) as Hr.
        unfold addr_in_mem_or_stack, conf_memory_addr, conf_memory_size,
                conf_stack_addr, conf_stack_size in Hr.
        assert (Hlo : 0x100030 <= abi_arg0 l).
        { destruct (Z_lt_le_dec (abi_arg0 l) 0x100030) as [E | E]; [exfalso | exact E].
          apply (Hn (abi_arg0 l)); [lia |]. apply (proj2 (data_sec_in_tl _)).
          unfold in_tl, TL. apply andb_true_iff.
          split; [apply Z.leb_le | apply Z.ltb_lt]; lia. }
        refine (conj _ (conj Hlo (conj _ Hn))); [unfold stat_rg; lia | lia].
Qed.

(* The words of the result. *)
Definition stat_val (sg : L.state) (i : nat) : Z :=
        match i with
                | 0%nat => L.TL_LOG_CAPACITY
                | 2%nat => L.st_dur_lo sg
                | 4%nat => L.st_dur_hi sg
                | 6%nat => L.log_nxt sg
                | _ => 0
                end.

(* The memory after `j` stores: that of `l` outside the buffer, the words
        below `j` written. *)
Definition stat_mem (l : state) (sg : L.state) (j : nat) (s : state) : Prop :=
        (forall x,
                (definitions.bv_unsigned x < abi_arg0 l
                 \/ abi_arg0 l + 32 <= definitions.bv_unsigned x) ->
                        st_mem s x = st_mem l x)
        /\ (forall i, (i < j)%nat ->
                mw (st_mem s) (abi_arg0 l + 4 * Z.of_nat i) = stat_val sg i).

Lemma stat_mem_lab l sg :
        stat_mem l sg 0 l.
Proof.
        split; [intros x _; reflexivity | intros i Hi; lia].
Qed.

Lemma stat_mem_same l sg j s s' :
        stat_mem l sg j s ->
        st_mem s' = st_mem s ->
                stat_mem l sg j s'.
Proof.
        intros (H1 & H2) E. unfold stat_mem. rewrite E. exact (conj H1 H2).
Qed.

(* Below the buffer: the bytes of `l`. *)
Lemma stat_mb_lo l sg j s x :
        stat_mem l sg j s ->
        0 <= x < abi_arg0 l ->
                mb (st_mem s) x = mb (st_mem l) x.
Proof.
        intros (H & _) Hx. pose proof (abi_range T.x10 l) as Hr.
        change (_state_regs_to_z l T.x10) with (abi_arg0 l) in Hr.
        unfold mb. rewrite H; [reflexivity |]. left. rewrite stat_unsigned by lia. lia.
Qed.

Lemma stat_w_lo l sg j s off :
        stat_mem l sg j s ->
        0x100030 <= abi_arg0 l ->
        0 <= off <= 44 ->
                mw (st_mem s) (TL + off) = w l off.
Proof.
        intros H Ha Ho.
        assert (E : forall x, 0 <= x < abi_arg0 l -> mb (st_mem s) x = mb (st_mem l) x)
                by (intros x Hx; exact (stat_mb_lo l sg j s x H Hx)).
        unfold w, mw. rewrite !E by (unfold TL; lia). reflexivity.
Qed.

Lemma stat_w_range l off :
        0 <= w l off < 2 ^ 32.
Proof.
        exact (mw_range _ _).
Qed.

(* A word of the data of tl_log, read: as at the label. *)
Lemma stat_ld l sg j s off a :
        stat_mem l sg j s ->
        0x100030 <= abi_arg0 l ->
        0 <= off <= 44 ->
        a = TL + off ->
                _mem_read (st_mem s) (definitions.Z_to_bv 64 a) 4 = definitions.Z_to_bv 32 (w l off).
Proof.
        intros H Ha Ho ->. apply mem_read_of_mw. exact (stat_w_lo l sg j s off H Ha Ho).
Qed.

Lemma stat_write_out m a v x :
        0 <= a ->
        a + 4 <= 2 ^ 64 ->
        (definitions.bv_unsigned x < a \/ a + 4 <= definitions.bv_unsigned x) ->
                _mem_write m (definitions.Z_to_bv 64 a) 4 v x = m x.
Proof.
        intros H0 H1 Hx. pose proof (stat_bv_range x) as Hr.
        pose proof (mem_write_out m a v (definitions.bv_unsigned x) H0 H1 Hr Hx) as H.
        unfold mb in H. rewrite definitions.Z_to_bv_bv_unsigned in H.
        apply definitions.bv_eq. exact H.
Qed.

Lemma stat_mw_ext m m' a :
        (forall x, m' x = m x) ->
                mw m' a = mw m a.
Proof.
        intros H. unfold mw, mb. rewrite !H. reflexivity.
Qed.

(* The store of the word `j`. *)
Lemma stat_mem_store l sg j s s' off v :
        stat_mem l sg j s ->
        (j < 8)%nat ->
        off = 4 * Z.of_nat j ->
        0 <= abi_arg0 l ->
        abi_arg0 l + 32 <= 2 ^ 64 ->
        (forall x, st_mem s' x
                = _mem_write (st_mem s) (definitions.Z_to_bv 64 (abi_arg0 l + off)) 4
                        (definitions.Z_to_bv 32 v) x) ->
        0 <= v < 2 ^ 32 ->
        v = stat_val sg j ->
                stat_mem l sg (S j) s'.
Proof.
        intros (Ho & Hw) Hj -> H0 H1 Hm Hv Ev. split.
        - intros x Hx. rewrite Hm. rewrite stat_write_out by lia. exact (Ho x Hx).
        - intros i Hi. rewrite (stat_mw_ext _ _ _ Hm).
          destruct (Nat.eq_dec i j) as [-> | Hn].
          + rewrite mw_write_same by lia. rewrite Z.mod_small by lia. exact Ev.
          + rewrite mw_write_other by lia. apply Hw. lia.
Qed.

(* The four 64-bit values of the result. *)
Lemma stat_m64 l sg s :
        stat_mem l sg 8 s ->
        0 <= abi_arg0 l ->
        abi_arg0 l + 32 <= 2 ^ 64 ->
                _mem_64 s (abi_arg0 l) = L.TL_LOG_CAPACITY
                /\ _mem_64 s (abi_arg0 l + 8) = L.st_dur_lo sg
                /\ _mem_64 s (abi_arg0 l + 16) = L.st_dur_hi sg
                /\ _mem_64 s (abi_arg0 l + 24) = L.log_nxt sg.
Proof.
        intros (_ & Hw) H0 H1.
        assert (W : forall i a, (i < 8)%nat -> a = abi_arg0 l + 4 * Z.of_nat i ->
                        mw (st_mem s) a = stat_val sg i)
                by (intros i a Hi ->; exact (Hw i Hi)).
        refine (conj _ (conj _ (conj _ _))); apply mem64_words; try lia.
        - exact (W 0%nat (abi_arg0 l) ltac:(lia) ltac:(lia)).
        - exact (W 1%nat (abi_arg0 l + 4) ltac:(lia) ltac:(lia)).
        - exact (W 2%nat (abi_arg0 l + 8) ltac:(lia) ltac:(lia)).
        - exact (W 3%nat (abi_arg0 l + 8 + 4) ltac:(lia) ltac:(lia)).
        - exact (W 4%nat (abi_arg0 l + 16) ltac:(lia) ltac:(lia)).
        - exact (W 5%nat (abi_arg0 l + 16 + 4) ltac:(lia) ltac:(lia)).
        - exact (W 6%nat (abi_arg0 l + 24) ltac:(lia) ltac:(lia)).
        - exact (W 7%nat (abi_arg0 l + 24 + 4) ltac:(lia) ltac:(lia)).
Qed.

(* The data of tl_log is below the buffer. *)
Lemma stat_tl_same l sg j s :
        stat_mem l sg j s ->
        0x100030 <= abi_arg0 l ->
                tl_same l s.
Proof.
        intros H Ha a Hx. unfold in_tl, TL in Hx. apply andb_true_iff in Hx.
        destruct Hx as (H1 & H2). apply Z.leb_le in H1. apply Z.ltb_lt in H2.
        exact (stat_mb_lo l sg j s a H ltac:(lia)).
Qed.

(* ========================================================================== *)
(* Misaligned stores                                                          *)
(* ========================================================================== *)

(* The granule mask of Sail (16 bytes): the address without its low 4 bits. *)
Lemma stat_land_16 (x : Z) :
        (0 <= x < 18446744073709551616 ->
                Z.land x 18446744073709551600 = x - x mod 16)%Z.
Proof.
        intros Hx.
        replace (x - x mod 16)%Z with (Z.shiftl (Z.shiftr x 4) 4).
        2: { rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
             pose proof (Z.div_mod x 16). change (2 ^ 4)%Z with 16%Z. lia. }
        apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec.
        destruct (Z.lt_ge_cases i 4).
        - rewrite Z.shiftl_spec_low by lia.
          replace 18446744073709551600%Z with (Z.shiftl (Z.ones 60) 4) by reflexivity.
          rewrite (Z.shiftl_spec_low _ 4 i) by lia. apply Bool.andb_false_r.
        - rewrite Z.shiftl_spec_high by lia. rewrite Z.shiftr_spec by lia.
          replace (i - 4 + 4)%Z with i by lia.
          destruct (Z.lt_ge_cases i 64).
          + replace 18446744073709551600%Z with (Z.shiftl (Z.ones 60) 4) by reflexivity.
            rewrite Z.shiftl_spec_high by lia. rewrite Z.ones_spec_low by lia. apply Bool.andb_true_r.
          + rewrite (Z.bits_above_log2 x i).
            * reflexivity.
            * lia.
            * destruct (Z.eq_dec x 0) as [-> | Hn].
              { simpl. lia. }
              { pose proof (Z.log2_lt_pow2 x 64 ltac:(lia)). lia. }
Qed.

(* The end of a countdown loop of Sail: its last two rounds. *)
Lemma stat_fzd {V : Type} (from off : Z) (n : nat) (vars : V) (body : Z -> V -> V) :
        (from + off + 1 = Z.of_nat n -> (2 <= n)%nat ->
                exists r, Values.foreach_Z_down' from 0 1 off n vars body = body 0 (body 1 r))%Z.
Proof.
        revert off vars. induction n as [| m IH]; intros off vars E Hn; [lia |].
        cbn [Values.foreach_Z_down'].
        destruct (Sumbool.sumbool_of_bool (0 <=? from + off)%Z) as [Hb | Hb];
                [| apply Z.leb_gt in Hb; lia ].
        destruct m as [| [| m]]; [lia | |].
        - replace (from + off)%Z with 1%Z by lia.
          exists vars. cbn [Values.foreach_Z_down'].
          destruct (Sumbool.sumbool_of_bool (0 <=? from + (off - 1))%Z) as [Hc | Hc];
                [| apply Z.leb_gt in Hc; lia ].
          replace (from + (off - 1))%Z with 0%Z by lia.
          destruct (Sumbool.sumbool_of_bool (0 <=? from + (off - 1 - 1))%Z); reflexivity.
        - apply IH; lia.
Qed.

Lemma stat_ctz_end (x : Values.mword 64) :
        exists r, Operators_mwords.count_trailing_zeros x =
                (if Operators_mwords.eq_vec (Operators_mwords.access_vec_dec x 0) (Values.mword_of_int 1)
                then 0 else if Operators_mwords.eq_vec (Operators_mwords.access_vec_dec x 1) (Values.mword_of_int 1)
                then 1 else r)%Z.
Proof.
        unfold Operators_mwords.count_trailing_zeros, Values.foreach_Z_down.
        destruct (stat_fzd (64 - 1) 0 (S (Z.abs_nat (64 - 1 - 0))) 64%Z
                (fun (i r : Z) => if Operators_mwords.eq_vec (Operators_mwords.access_vec_dec x i) (Values.mword_of_int 1)
                        then i else r)) as [r E];
                [ reflexivity | cbv; lia | ].
        exists r. rewrite E. reflexivity.
Qed.

Lemma stat_bit (x : Values.mword 64) (i : Z) :
        (0 <= i ->
                Operators_mwords.eq_vec (Operators_mwords.access_vec_dec x i) (Values.mword_of_int 1) =
                ((definitions.bv_unsigned x / 2 ^ i) mod 2 =? 1))%Z.
Proof.
        intros Hi. rewrite U2.eq_vec_unsigned, U2.access_unsigned by exact Hi. reflexivity.
Qed.

(* The alignment of an address, as Sail counts it. *)
Lemma stat_ctz0 (x : Values.mword 64) :
        ((definitions.bv_unsigned x mod 2 =? 1) = true ->
                Operators_mwords.count_trailing_zeros x = 0)%Z.
Proof.
        intros H. apply Z.eqb_eq in H. destruct (stat_ctz_end x) as [r ->].
        rewrite stat_bit by lia. change (2 ^ 0)%Z with 1%Z. rewrite Z.div_1_r, H. reflexivity.
Qed.

Lemma stat_ctz1 (x : Values.mword 64) :
        ((definitions.bv_unsigned x mod 4 =? 2) = true ->
                Operators_mwords.count_trailing_zeros x = 1)%Z.
Proof.
        intros H. apply Z.eqb_eq in H. destruct (stat_ctz_end x) as [r ->].
        rewrite !stat_bit by lia. change (2 ^ 0)%Z with 1%Z. change (2 ^ 1)%Z with 2%Z.
        rewrite Z.div_1_r. set (u := definitions.bv_unsigned x) in *.
        assert (Hu : u = ((2 * (u / 4) + 1) * 2)%Z) by (pose proof (Z.div_mod u 4 ltac:(lia)); lia).
        rewrite Hu, Z.mod_mul, Z.div_mul by lia.
        replace ((2 * (u / 4) + 1) mod 2)%Z with 1%Z; [reflexivity |].
        rewrite Z.add_comm, (Z.mul_comm 2), Z.mod_add by lia. reflexivity.
Qed.

Ltac stat_ctz x :=
        first
                [ let E := fresh "Ez" in
                  assert (E : @Operators_mwords.count_trailing_zeros 64 x = 0%Z) by
                        (apply stat_ctz0; bool_prove);
                  ev_replace E
                | let E := fresh "Ez" in
                  assert (E : @Operators_mwords.count_trailing_zeros 64 x = 1%Z) by
                        (apply stat_ctz1; bool_prove);
                  ev_replace E ].

(* The splits of a misaligned access, as Sail computes them. *)
Lemma stat_sa0 (x : Values.mword 64) :
        ((definitions.bv_unsigned x mod 2 =? 1) = true ->
                rv64d.split_access x 4 = rv64d_types.returnM (4, 1))%Z.
Proof.
        intros H. unfold rv64d.split_access. rewrite (stat_ctz0 x H). reflexivity.
Qed.

Lemma stat_sa1 (x : Values.mword 64) :
        ((definitions.bv_unsigned x mod 4 =? 2) = true ->
                rv64d.split_access x 4 = rv64d_types.returnM (2, 2))%Z.
Proof.
        intros H. unfold rv64d.split_access. rewrite (stat_ctz1 x H). reflexivity.
Qed.

(* The page split of an access (unused without paging). *)
Definition stat_pg_c (x : Values.mword 64) : bool :=
        ltac:(let t := eval cbv beta zeta delta [rv64d.split_on_page_boundary]
                        in (@rv64d.split_on_page_boundary 64 x 4) in
                lazymatch t with context [if ?c then _ else _] => exact c end).

Definition stat_pg_nb (x : Values.mword 64) : Z :=
        ltac:(let t := eval cbv beta zeta delta [rv64d.split_on_page_boundary]
                        in (@rv64d.split_on_page_boundary 64 x 4) in
                lazymatch t with context [Z.ltb ?b 4] => exact b end).

Definition stat_pg1 (x : Values.mword 64) : Z :=
        if stat_pg_c x then 4 else stat_pg_nb x.

Definition stat_pg2 (x : Values.mword 64) : Z :=
        if stat_pg_c x then 0 else 4 - stat_pg_nb x.

Lemma stat_spb (x : Values.mword 64) :
        rv64d.split_on_page_boundary x 4 = rv64d_types.returnM (stat_pg1 x, stat_pg2 x).
Proof.
        unfold stat_pg1, stat_pg2, stat_pg_c, stat_pg_nb, rv64d.split_on_page_boundary.
        cbv beta zeta.
        match goal with |- context [if ?c then _ else _] => destruct c eqn:E end;
                [ reflexivity | ].
        match goal with |- context [rv64d_types.Defs.assert_exp' ?c _] =>
                assert (Hc : c = true); [ | rewrite Hc; reflexivity ] end.
        revert E. bool_rw. intros E. apply Z.eqb_neq in E. apply Z.ltb_lt.
        change (Values.pow2 3) with 8%Z.
        pose proof (definitions.bv_unsigned_in_range _ x) as Hx.
        unfold definitions.bv_modulus in Hx.
        change (MachineWord.MachineWord.Z_idx 64) with 64%N in *.
        change (2 ^ Z.of_N 64)%Z with 18446744073709551616%Z in Hx.
        rewrite land_page in E by lia.
        lia.
Qed.

(* One round of a Sail loop, its rest a loop again. *)
Lemma stat_until {E Vars : Type} (limit : Z) (vars : Vars)
                (cond : Vars -> rv64d_types.Defs.monad E bool)
                (body : Vars -> rv64d_types.Defs.monad E Vars) (acc : Acc (Stdlib.ZArith.Zwf.Zwf 0) limit) :
        (0 <= limit ->
                exists acc' : Acc (Stdlib.ZArith.Zwf.Zwf 0) (limit - 1),
                rv64d_types.Defs.untilMT' limit vars cond body acc
                        = rv64d_types.Defs.bind (body vars) (fun vars0 =>
                          rv64d_types.Defs.bind (cond vars0) (fun c =>
                          if c then rv64d_types.Defs.returnm vars0
                          else rv64d_types.Defs.untilMT' (limit - 1) vars0 cond body acc')))%Z.
Proof.
        intros H. destruct acc as [a]. cbn [rv64d_types.Defs.untilMT'].
        destruct (Z_ge_dec limit 0) as [Hge | Hlt]; [eexists; reflexivity | lia].
Qed.

Ltac stat_sa x :=
        first
                [ let E := fresh "Ez" in
                  assert (E : @rv64d.split_access 64 x 4 = rv64d_types.returnM (4%Z, 1%Z)) by
                        (apply stat_sa0; bool_prove);
                  ev_replace E
                | let E := fresh "Ez" in
                  assert (E : @rv64d.split_access 64 x 4 = rv64d_types.returnM (2%Z, 2%Z)) by
                        (apply stat_sa1; bool_prove);
                  ev_replace E ].

(* Paging is off: the split of an access at a page is not done. *)
Ltac stat_bare :=
        repeat match goal with
                | |- context [if (Instances.generic_neq rv64d_types.Bare rv64d_types.Bare && ?c)%bool
                                then ?p else ?q] =>
                        change (if (Instances.generic_neq rv64d_types.Bare rv64d_types.Bare && c)%bool
                                then p else q) with q
                end.

#[local] Ltac mask_fin ::=
        repeat match goal with
                | |- context [Z.land ?x 18446744073709547520] =>
                        rewrite (land_page x) by lia
                | |- context [Z.land ?x 18446744073709551600] =>
                        rewrite (stat_land_16 x) by lia
                | |- context [Z.rem ?x ?y] =>
                        rewrite (Z.rem_mod_nonneg x y) by lia
                end.

(* The granule check of a misaligned access: unfolded, its closed parts
        computed. *)
Ltac stat_mis_unf :=
        unfold rv64d.within_pma_mag, rv64d.allowed_misaligned, rv64d.access_within;
        repeat match goal with
                | |- context [rv64d.mag_of_pma ?p ?v] =>
                        let t := constr:(rv64d.mag_of_pma p v) in
                        let x := eval vm_compute in t in change t with x
                end;
        cbv beta iota zeta; if_red.

#[local] Ltac ev_stuck ::=
        first
                [ match goal with
                        | |- context [@Operators_mwords.count_trailing_zeros 64 ?x] => stat_ctz x
                        end
                | match goal with
                        | |- context [@Instances.generic_eq ?T ?d ?x ?y] =>
                                is_closed x; is_closed y;
                                let t := constr:(@Instances.generic_eq T d x y) in
                                let v := eval vm_compute in t in
                                change t with v
                        end
                | match goal with
                        | |- context [rv64d.within_pma_mag] => stat_mis_unf
                        | |- context [rv64d.allowed_misaligned] => stat_mis_unf
                        end
                | match goal with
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

(* The access functions of Sail, run through: the splits, the loops. *)
#[local] Ltac ev_unfold m ::=
        lazymatch m with
                | @rv64d.split_access 64 ?x ?w =>
                        change w with 4%Z; stat_sa x; ev
                | @rv64d.split_on_page_boundary 64 ?x 4 =>
                        ev_replace (stat_spb x); ev
                | rv64d_types.Defs.untilMT' ?l ?v ?c ?b ?a =>
                        let H := fresh in
                        destruct (stat_until l v c b a ltac:(vm_compute; discriminate)) as [? H];
                        rewrite H; clear H; cbv beta; ev
                | rv64d.mem_write_ea _ _ _ _ _ _ _ _ =>
                        unfold rv64d.mem_write_ea at 1; unfold rv64d_types.Defs.untilMT;
                        cbv beta iota zeta; ev
                | rv64d.checked_mem_write _ _ _ _ _ _ _ _ _ _ =>
                        unfold rv64d.checked_mem_write at 1; unfold rv64d_types.Defs.untilMT;
                        cbv beta iota zeta; ev
                | _ =>
                        let h := head_of m in
                        tryif is_const h then (unfold h at 1; cbv beta iota zeta; stat_bare; ev)
                        else idtac
                end.

(* A byte of a write: from the value, or from the memory before. *)
Lemma stat_wr_at m (p : definitions.bv 64) n v (x : definitions.bv 64) :
        definitions.bv_unsigned (_mem_write m p n v x) =
                if (definitions.bv_unsigned x - definitions.bv_unsigned p) mod 2 ^ 64 <? Z.of_N n
                then (definitions.bv_unsigned v
                        / 2 ^ (8 * ((definitions.bv_unsigned x - definitions.bv_unsigned p) mod 2 ^ 64)))
                        mod 256
                else definitions.bv_unsigned (m x).
Proof.
        unfold _mem_write. cbv beta zeta.
        rewrite definitions.bv_sub_unsigned. bvmod.
        change (2 ^ 64) with 18446744073709551616.
        set (d := (definitions.bv_unsigned x - definitions.bv_unsigned p) mod 18446744073709551616).
        assert (Hd : 0 <= d < 18446744073709551616) by (apply Z.mod_pos_bound; lia).
        repeat match goal with
                | |- context [Z.to_N ?e] =>
                        lazymatch e with d => fail | _ => replace e with d by reflexivity end
                end.
        destruct (N.ltb_spec (Z.to_N d) n) as [H | H];
                destruct (Z.ltb_spec d (Z.of_N n)) as [H' | H']; try lia; cbv beta iota.
        etransitivity; [exact (definitions.Z_to_bv_unsigned _ _) |]. bvmod.
        rewrite Z.shiftr_div_pow2 by lia.
        replace (Z.of_N (8 * Z.to_N d)) with (8 * d) by lia. reflexivity.
Qed.

(* A 32-bit write in two halves. *)
Lemma stat_w22 m (A V : Z) (p1 p2 : definitions.bv 64) (w1 w2 : definitions.bv (8 * 2))
                (x : definitions.bv 64) :
        0 <= A ->
        A + 4 <= 2 ^ 64 ->
        definitions.bv_unsigned p1 = A ->
        definitions.bv_unsigned p2 = A + 2 ->
        definitions.bv_unsigned w1 = V mod 2 ^ 32 mod 2 ^ 16 ->
        definitions.bv_unsigned w2 = V mod 2 ^ 32 / 2 ^ 16 ->
                _mem_write (_mem_write m p1 2 w1) p2 2 w2 x
                        = _mem_write m (definitions.Z_to_bv 64 A) 4 (definitions.Z_to_bv 32 V) x.
Proof.
        intros HA HA' H1 H2 Hw1 Hw2. apply definitions.bv_eq.
        rewrite !stat_wr_at. rewrite !definitions.Z_to_bv_unsigned. bvmod.
        rewrite (Z.mod_small A) by lia.
        rewrite H1, H2, Hw1, Hw2.
        pose proof (stat_bv_range x) as Hx.
        set (u := definitions.bv_unsigned x) in *.
        replace (u - (A + 2)) with (u - A - 2) by lia.
        set (d := (u - A) mod 2 ^ 64).
        assert (Hd : 0 <= d < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
        assert (E2 : (u - A - 2) mod 2 ^ 64 = (d - 2) mod 2 ^ 64)
                by (unfold d; rewrite Zminus_mod_idemp_l; reflexivity).
        rewrite E2. clearbody d.
        destruct (Z.lt_ge_cases d 4) as [Hl | Hl].
        - assert (d = 0 \/ d = 1 \/ d = 2 \/ d = 3) as [-> | [-> | [-> | ->]]] by lia;
                if_red; lit_pow; rewrite ?Z.div_1_r; lia.
        - rewrite (Z.mod_small (d - 2)) by lia.
          destruct (Z.ltb_spec (d - 2) (Z.of_N 2)), (Z.ltb_spec d (Z.of_N 2)), (Z.ltb_spec d (Z.of_N 4));
                lia.
Qed.

(* A 32-bit write in four bytes. *)
Lemma stat_w1111 m (A V : Z) (p0 p1 p2 p3 : definitions.bv 64) (b0 b1 b2 b3 : definitions.bv (8 * 1))
                (x : definitions.bv 64) :
        0 <= A ->
        A + 4 <= 2 ^ 64 ->
        definitions.bv_unsigned p0 = A ->
        definitions.bv_unsigned p1 = A + 1 ->
        definitions.bv_unsigned p2 = A + 2 ->
        definitions.bv_unsigned p3 = A + 3 ->
        definitions.bv_unsigned b0 = V mod 2 ^ 32 mod 2 ^ 8 ->
        definitions.bv_unsigned b1 = V mod 2 ^ 32 / 2 ^ 8 mod 2 ^ 8 ->
        definitions.bv_unsigned b2 = V mod 2 ^ 32 / 2 ^ 16 mod 2 ^ 8 ->
        definitions.bv_unsigned b3 = V mod 2 ^ 32 / 2 ^ 24 ->
                _mem_write (_mem_write (_mem_write (_mem_write m p0 1 b0) p1 1 b1) p2 1 b2) p3 1 b3 x
                        = _mem_write m (definitions.Z_to_bv 64 A) 4 (definitions.Z_to_bv 32 V) x.
Proof.
        intros HA HA' H0 H1 H2 H3 Hb0 Hb1 Hb2 Hb3. apply definitions.bv_eq.
        rewrite !stat_wr_at. rewrite !definitions.Z_to_bv_unsigned. bvmod.
        rewrite (Z.mod_small A) by lia.
        rewrite H0, H1, H2, H3, Hb0, Hb1, Hb2, Hb3.
        pose proof (stat_bv_range x) as Hx.
        set (u := definitions.bv_unsigned x) in *.
        replace (u - (A + 1)) with (u - A - 1) by lia.
        replace (u - (A + 2)) with (u - A - 2) by lia.
        replace (u - (A + 3)) with (u - A - 3) by lia.
        set (d := (u - A) mod 2 ^ 64).
        assert (Hd : 0 <= d < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
        assert (E1 : (u - A - 1) mod 2 ^ 64 = (d - 1) mod 2 ^ 64)
                by (unfold d; rewrite Zminus_mod_idemp_l; reflexivity).
        assert (E2 : (u - A - 2) mod 2 ^ 64 = (d - 2) mod 2 ^ 64)
                by (unfold d; rewrite Zminus_mod_idemp_l; reflexivity).
        assert (E3 : (u - A - 3) mod 2 ^ 64 = (d - 3) mod 2 ^ 64)
                by (unfold d; rewrite Zminus_mod_idemp_l; reflexivity).
        rewrite E1, E2, E3. clearbody d.
        destruct (Z.ltb_spec ((d - 3) mod 2 ^ 64) (Z.of_N 1)),
                (Z.ltb_spec ((d - 2) mod 2 ^ 64) (Z.of_N 1)),
                (Z.ltb_spec ((d - 1) mod 2 ^ 64) (Z.of_N 1)),
                (Z.ltb_spec d (Z.of_N 1)), (Z.ltb_spec d (Z.of_N 4));
                cbv beta iota; try reflexivity; try (exfalso; lia).
        all: assert (d = 0 \/ d = 1 \/ d = 2 \/ d = 3) as [-> | [-> | [-> | ->]]] by lia;
                try (exfalso; lia).
        all: lit_pow; rewrite ?Z.div_1_r, ?Zmod_mod; reflexivity.
Qed.

(* An address or a value of a write, as an integer. *)
Ltac stat_bv_tac :=
        unfold conf_memory_addr, conf_memory_size, conf_stack_addr, conf_stack_size in *;
        cbn [ConcurrencyInterfaceTypes.Mem_write_request_pa I.WriteReq.pa I.WriteReq.value];
        rewrite ?definitions.Z_to_bv_unsigned, ?zero_reg_Z;
        if_closed; addr_unfold; word_closed; sub_closed;
        unfold rv64d.regval_into_reg, rv64d.regval_from_reg, rv64d.extend_value in *;
        if_closed;
        repeat first [ progress word_rw | progress word_more ];
        unfold definitions.bv_swrap, definitions.bv_wrap;
        lit_pow; rewrite ?Z.shiftr_div_pow2, ?Z.div_1_r by lia; mask_fin; bits_fin;
        mod_simp; lia.

(* The memory of a state after a step, its two branches of `minstret`. *)
Ltac stat_mem_if :=
        lazymatch goal with
                | |- context [st_mem (if ?c then ?X else ?Y)] =>
                        lazymatch Y with
                                | set_reg _ _ {| st_regs := _; st_mem := ?M |} =>
                                        let E := fresh "Em" in
                                        assert (E : st_mem (if c then X else Y) = M)
                                                by (destruct c; reflexivity);
                                        rewrite E; clear E
                                end
                end.

(* The memory and the stack, for an access of 4 bytes. *)
Definition stat_rg4 (A : Z) : Prop :=
        0x100000 <= A /\ A + 4 <= 0x200000
        \/ 0x3ffffff000 <= A /\ A + 4 <= 0x3ffffff000 + 4096.

(* The memory of a misaligned 32-bit write, split as Sail splits it. *)
Definition stat_W (m : memory) (A V : Z) : memory :=
        if A mod 16 <=? 12 then
                _mem_write m (definitions.Z_to_bv 64 A) 4 (definitions.Z_to_bv 32 V)
        else if A mod 4 =? 2 then
                _mem_write (_mem_write m (definitions.Z_to_bv 64 A) 2
                                (definitions.Z_to_bv 16 (V mod 2 ^ 32 mod 2 ^ 16)))
                        (definitions.Z_to_bv 64 (A + 2)) 2
                        (definitions.Z_to_bv 16 (V mod 2 ^ 32 / 2 ^ 16))
        else
                _mem_write (_mem_write (_mem_write (_mem_write m
                        (definitions.Z_to_bv 64 A) 1 (definitions.Z_to_bv 8 (V mod 2 ^ 32 mod 2 ^ 8)))
                        (definitions.Z_to_bv 64 (A + 1)) 1
                                (definitions.Z_to_bv 8 (V mod 2 ^ 32 / 2 ^ 8 mod 2 ^ 8)))
                        (definitions.Z_to_bv 64 (A + 2)) 1
                                (definitions.Z_to_bv 8 (V mod 2 ^ 32 / 2 ^ 16 mod 2 ^ 8)))
                        (definitions.Z_to_bv 64 (A + 3)) 1
                                (definitions.Z_to_bv 8 (V mod 2 ^ 32 / 2 ^ 24)).

Ltac stat_z2bv :=
        rewrite definitions.Z_to_bv_unsigned; unfold definitions.bv_wrap, definitions.bv_modulus;
        lit_pow; apply Z.mod_small; lia.

Lemma stat_W_pt m A V x :
        0 <= A ->
        A + 4 <= 2 ^ 64 ->
                stat_W m A V x = _mem_write m (definitions.Z_to_bv 64 A) 4 (definitions.Z_to_bv 32 V) x.
Proof.
        intros HA HA'. unfold stat_W.
        destruct (Z.leb_spec (A mod 16) 12); [reflexivity |].
        destruct (Z.eqb_spec (A mod 4) 2).
        - apply stat_w22; try lia; stat_z2bv.
        - apply stat_w1111; try lia; stat_z2bv.
Qed.

Lemma stat_W_in m A V :
        A mod 16 <= 12 ->
                stat_W m A V = _mem_write m (definitions.Z_to_bv 64 A) 4 (definitions.Z_to_bv 32 V).
Proof.
        intros H. unfold stat_W. destruct (Z.leb_spec (A mod 16) 12); [reflexivity | lia].
Qed.

Lemma stat_W_2 m A V :
        12 < A mod 16 ->
        A mod 4 = 2 ->
                stat_W m A V = _mem_write (_mem_write m (definitions.Z_to_bv 64 A) 2
                                (definitions.Z_to_bv 16 (V mod 2 ^ 32 mod 2 ^ 16)))
                        (definitions.Z_to_bv 64 (A + 2)) 2
                        (definitions.Z_to_bv 16 (V mod 2 ^ 32 / 2 ^ 16)).
Proof.
        intros H H'. unfold stat_W.
        destruct (Z.leb_spec (A mod 16) 12); [lia |].
        destruct (Z.eqb_spec (A mod 4) 2); [reflexivity | lia].
Qed.

Lemma stat_W_1 m A V :
        12 < A mod 16 ->
        A mod 2 = 1 ->
                stat_W m A V = _mem_write (_mem_write (_mem_write (_mem_write m
                        (definitions.Z_to_bv 64 A) 1 (definitions.Z_to_bv 8 (V mod 2 ^ 32 mod 2 ^ 8)))
                        (definitions.Z_to_bv 64 (A + 1)) 1
                                (definitions.Z_to_bv 8 (V mod 2 ^ 32 / 2 ^ 8 mod 2 ^ 8)))
                        (definitions.Z_to_bv 64 (A + 2)) 1
                                (definitions.Z_to_bv 8 (V mod 2 ^ 32 / 2 ^ 16 mod 2 ^ 8)))
                        (definitions.Z_to_bv 64 (A + 3)) 1
                                (definitions.Z_to_bv 8 (V mod 2 ^ 32 / 2 ^ 24)).
Proof.
        intros H H'. unfold stat_W.
        destruct (Z.leb_spec (A mod 16) 12); [lia |].
        destruct (Z.eqb_spec (A mod 4) 2); [| reflexivity].
        exfalso. pose proof (Z.div_mod A 4 ltac:(lia)). pose proof (Z.div_mod A 2 ltac:(lia)). lia.
Qed.

Lemma stat_class A :
        A mod 4 <> 0 ->
                A mod 16 <= 12
                \/ (12 < A mod 16 /\ A mod 4 = 2)
                \/ (12 < A mod 16 /\ A mod 2 = 1).
Proof.
        intros H. pose proof (Z.div_mod A 16 ltac:(lia)). pose proof (Z.div_mod A 4 ltac:(lia)).
        pose proof (Z.div_mod A 2 ltac:(lia)).
        pose proof (Z.mod_pos_bound A 16 ltac:(lia)). pose proof (Z.mod_pos_bound A 4 ltac:(lia)).
        pose proof (Z.mod_pos_bound A 2 ltac:(lia)). lia.
Qed.

Lemma stat_mw_cong m m' (p p' : definitions.bv 64) n (v v' : definitions.bv (8 * n)) :
        m = m' ->
        definitions.bv_unsigned p = definitions.bv_unsigned p' ->
        definitions.bv_unsigned v = definitions.bv_unsigned v' ->
                _mem_write m p n v = _mem_write m' p' n v'.
Proof.
        intros -> Hp Hv. apply definitions.bv_eq in Hp, Hv. subst. reflexivity.
Qed.

Lemma stat_res_eq {X A E : Type} (b b' : A) R R' M M' :
        b = b' ->
        R = R' ->
        M = M' ->
                @res_val X _ (@Values.Ok A E b) (Build_state R M)
                        = res_val (@Values.Ok A E b') (Build_state R' M').
Proof.
        intros -> -> ->. reflexivity.
Qed.

(* The memory of a misaligned write. *)
Ltac stat_mem_eq :=
        repeat first
                [ reflexivity
                | apply stat_mw_cong; [ | stat_bv_tac | stat_bv_tac ] ].

(* The translation of a misaligned store: no fault, no change. *)
Lemma stat_mwea s A :
        conf_default s ->
        stat_rg4 A ->
        A mod 4 <> 0 ->
                outcome (rv64d.mem_write_ea (rv64d_types.Physaddr (definitions.Z_to_bv 64 A)) 4
                        rv64d_types.User (rv64d_types.Store rv64d_types.Data) rv64d_types.PBMT_PMA
                        false false false) s
                        (res_val (Values.Ok tt) s).
Proof.
        intros Hc Hr Ha. conf_intro.
        lazymatch goal with |- outcome _ ?s _ => ev_base s end.
        unfold stat_rg4 in Hr.
        destruct Hr as [Hr | Hr]; destruct (stat_class A Ha) as [Hk | [Hk | Hk]];
                (eapply outcome_conv; [ ev | ]).
        all: reflexivity.
Qed.
Optimize Heap. (* frees the memory of the proof, here and below *)

(* The check of a misaligned store and its write, the memory as stat_W. *)
Lemma stat_cmw s A V :
        conf_default s ->
        stat_rg4 A ->
        A mod 4 <> 0 ->
                outcome (rv64d.checked_mem_write (rv64d_types.Physaddr (definitions.Z_to_bv 64 A)) 4
                        (definitions.Z_to_bv 32 V) (rv64d_types.Store rv64d_types.Data)
                        rv64d_types.PBMT_PMA rv64d_types.User rv64d.default_meta false false false) s
                        (res_val (Values.Ok true) (Build_state (st_regs s) (stat_W (st_mem s) A V))).
Proof.
        intros Hc Hr Ha. conf_intro.
        lazymatch goal with |- outcome _ ?s _ => ev_base s end.
        unfold stat_rg4 in Hr.
        destruct Hr as [Hr | Hr]; destruct (stat_class A Ha) as [Hk | [Hk | Hk]];
                (eapply outcome_conv; [ ev | ]).
        all: apply stat_res_eq; [ reflexivity | reflexivity | ].
        all: first [ rewrite stat_W_in by lia | rewrite stat_W_2 by lia | rewrite stat_W_1 by lia ].
        all: stat_mem_eq.
Qed.
Optimize Heap.

(* Facts of a call, kept for the hooks below. *)
Definition stat_at (A : Z) : Prop := True.
Definition stat_mv (V : Z) : Prop := True.
Definition stat_conf (s : state) : Prop := conf_default s.

Ltac stat_conf_tac :=
        lazymatch goal with
                | H : stat_conf ?s0 |- conf_default ?s1 =>
                        apply (conf_keep s0 s1); [ | exact H ];
                        apply (preserve_conf_only (step_regs (T.R_bitvector_64 T.PC)));
                        [ vm_compute; reflexivity | only_tac ]
                end.

Lemma stat_only_bs l R m X m' :
        m' = m ->
        only l (Build_state R (st_mem X)) X ->
                only l (Build_state R m) (Build_state (st_regs X) m').
Proof.
        intros -> (_ & H). split; [ reflexivity | exact H ].
Qed.

Ltac stat_only :=
        repeat first
                [ apply only_if
                | apply only_set_reg; [ reflexivity | ]
                | apply stat_only_bs; [ try stat_mem_if; reflexivity | ]
                | apply only_refl ].

(* ========================================================================== *)
(* The stores                                                                 *)
(* ========================================================================== *)

(* A store of `v` at `a`: the regs but the PC kept, the memory
        pointwise. *)
Definition stat_st (s : state) (a v pc' : Z) (s' : state) : Prop :=
        only (step_regs (T.R_bitvector_64 T.PC)) (Build_state (st_regs s) (st_mem s')) s'
        /\ (forall x, st_mem s' x
                = _mem_write (st_mem s) (definitions.Z_to_bv 64 a) 4 (definitions.Z_to_bv 32 v) x)
        /\ reg T.PC pc' s'.

Lemma stat_st_of s a v pc' s' :
        only (step_regs (T.R_bitvector_64 T.PC))
                (Build_state (st_regs s)
                        (_mem_write (st_mem s) (definitions.Z_to_bv 64 a) 4 (definitions.Z_to_bv 32 v))) s' ->
        reg T.PC pc' s' ->
                stat_st s a v pc' s'.
Proof.
        intros (Hm & Hr) Hpc. split; [split; [reflexivity | exact Hr] |].
        split; [| exact Hpc]. intros x. rewrite Hm. reflexivity.
Qed.

(* The stores of stat: the PC, the word, the offset, the reg of the
        value (None: zero). *)
Definition stat_sws : list (Z * Z * Z * option T.register_bitvector_64) :=
        (0x12418, 6627363, 0, Some T.x6)
        :: (0x1241c, 336419, 4, None)
        :: (0x12424, 6628387, 8, Some T.x6)
        :: (0x12428, 337443, 12, None)
        :: (0x12430, 6629411, 16, Some T.x6)
        :: (0x12434, 338467, 20, None)
        :: (0x1243c, 6630435, 24, Some T.x6)
        :: (0x12440, 339491, 28, None)
        :: nil.

Definition stat_src (r : option T.register_bitvector_64) (v : Z) (s : state) : Prop :=
        match r with
                | Some x => reg x v s
                | None => v = 0
                end.

(* The access functions of Sail in a store of stat: by the lemmas above. *)
#[local] Ltac ev_unfold m ::=
        lazymatch m with
                | @rv64d.split_access 64 ?x ?w =>
                        change w with 4%Z; stat_sa x; ev
                | @rv64d.split_on_page_boundary 64 ?x 4 =>
                        ev_replace (stat_spb x); ev
                | rv64d.mem_write_ea (rv64d_types.Physaddr ?p) ?w _ _ _ _ _ _ =>
                        change w with 4%Z;
                        lazymatch goal with
                                | H : stat_at ?A |- _ =>
                                        let E := fresh "Ea" in
                                        assert (E : p = definitions.Z_to_bv 64 A)
                                                by (apply definitions.bv_eq; stat_bv_tac);
                                        ev_replace E;
                                        eapply (stat_mwea _ A); [ stat_conf_tac | unfold stat_rg4; lia | lia ]
                                end
                | rv64d.checked_mem_write (rv64d_types.Physaddr ?p) _ ?d _ _ _ _ _ _ _ =>
                        lazymatch goal with
                                | H : stat_at ?A, H' : stat_mv ?V |- _ =>
                                        let E := fresh "Ea" in
                                        assert (E : p = definitions.Z_to_bv 64 A)
                                                by (apply definitions.bv_eq; stat_bv_tac);
                                        ev_replace E;
                                        let E' := fresh "Ed" in
                                        assert (E' : d = definitions.Z_to_bv 32 V)
                                                by (apply definitions.bv_eq; stat_bv_tac);
                                        ev_replace E';
                                        eapply (stat_cmw _ A V); [ stat_conf_tac | unfold stat_rg4; lia | lia ]
                                end
                | _ =>
                        let h := head_of m in
                        tryif is_const h then (unfold h at 1; cbv beta iota zeta; stat_bare; ev)
                        else idtac
                end.

Ltac stat_mis_tac A V :=
        unfold stat_st, stat_rg, reg; intros;
        match goal with Hc : conf_default ?s |- _ => assert (stat_conf s) by exact Hc end;
        assert (stat_at A) by exact I; assert (stat_mv V) by exact I;
        conf_intro;
        repeat match goal with H : mem_word _ _ _ |- _ => unfold mem_word in H end;
        lazymatch goal with |- exists _, outcome _ ?s _ /\ _ => ev_base s end;
        eexists; split; [ eapply outcome_conv; [ ev | reflexivity ] | split; [ | split ] ];
        [ stat_only | intros ?x; try stat_mem_if; rewrite stat_W_pt by lia; reflexivity | val_tac ].

Lemma stat_mis_0 n b s a v :
        conf_default s ->
        reg T.PC 0x12418 s ->
        reg T.x10 a s ->
        reg T.x6 v s ->
        stat_rg a ->
        a mod 4 <> 0 ->
        mem_word 0x12418 6627363 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ stat_st s (a + 0) v (0x12418 + 4) s'.
Proof.
        stat_mis_tac (a + 0) v.
Qed.
Optimize Heap.

Lemma stat_mis_1 n b s a :
        conf_default s ->
        reg T.PC 0x1241c s ->
        reg T.x10 a s ->
        stat_rg a ->
        a mod 4 <> 0 ->
        mem_word 0x1241c 336419 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ stat_st s (a + 4) 0 (0x1241c + 4) s'.
Proof.
        stat_mis_tac (a + 4) 0.
Qed.
Optimize Heap.

Lemma stat_mis_2 n b s a v :
        conf_default s ->
        reg T.PC 0x12424 s ->
        reg T.x10 a s ->
        reg T.x6 v s ->
        stat_rg a ->
        a mod 4 <> 0 ->
        mem_word 0x12424 6628387 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ stat_st s (a + 8) v (0x12424 + 4) s'.
Proof.
        stat_mis_tac (a + 8) v.
Qed.
Optimize Heap.

Lemma stat_mis_3 n b s a :
        conf_default s ->
        reg T.PC 0x12428 s ->
        reg T.x10 a s ->
        stat_rg a ->
        a mod 4 <> 0 ->
        mem_word 0x12428 337443 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ stat_st s (a + 12) 0 (0x12428 + 4) s'.
Proof.
        stat_mis_tac (a + 12) 0.
Qed.
Optimize Heap.

Lemma stat_mis_4 n b s a v :
        conf_default s ->
        reg T.PC 0x12430 s ->
        reg T.x10 a s ->
        reg T.x6 v s ->
        stat_rg a ->
        a mod 4 <> 0 ->
        mem_word 0x12430 6629411 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ stat_st s (a + 16) v (0x12430 + 4) s'.
Proof.
        stat_mis_tac (a + 16) v.
Qed.
Optimize Heap.

Lemma stat_mis_5 n b s a :
        conf_default s ->
        reg T.PC 0x12434 s ->
        reg T.x10 a s ->
        stat_rg a ->
        a mod 4 <> 0 ->
        mem_word 0x12434 338467 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ stat_st s (a + 20) 0 (0x12434 + 4) s'.
Proof.
        stat_mis_tac (a + 20) 0.
Qed.
Optimize Heap.

Lemma stat_mis_6 n b s a v :
        conf_default s ->
        reg T.PC 0x1243c s ->
        reg T.x10 a s ->
        reg T.x6 v s ->
        stat_rg a ->
        a mod 4 <> 0 ->
        mem_word 0x1243c 6630435 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ stat_st s (a + 24) v (0x1243c + 4) s'.
Proof.
        stat_mis_tac (a + 24) v.
Qed.
Optimize Heap.

Lemma stat_mis_7 n b s a :
        conf_default s ->
        reg T.PC 0x12440 s ->
        reg T.x10 a s ->
        stat_rg a ->
        a mod 4 <> 0 ->
        mem_word 0x12440 339491 s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ stat_st s (a + 28) 0 (0x12440 + 4) s'.
Proof.
        stat_mis_tac (a + 28) 0.
Qed.
Optimize Heap.

(* A store of stat at an address that is not a multiple of 4: the Sail
        model does not trap (no misaligned exception in the PMA), it writes
        the same four bytes, in one access inside a 16-byte granule, else
        split in accesses of 2 or 1 bytes. *)
Lemma stat_sw_mis n b s pc word off r a v :
        In (pc, word, off, r) stat_sws ->
        conf_default s ->
        reg T.PC pc s ->
        reg T.x10 a s ->
        stat_src r v s ->
        stat_rg a ->
        a mod 4 <> 0 ->
        mem_word pc word s ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ stat_st s (a + off) v (pc + 4) s'.
Proof.
        intros Hin Hc Hpc Ha Hv Hr Hal Hm. cbn [In stat_sws] in Hin.
        destruct Hin as [E | [E | [E | [E | [E | [E | [E | [E | []]]]]]]]];
                injection E as <- <- <- <-; cbn [stat_src] in Hv; try subst v.
        - exact (stat_mis_0 n b s a v Hc Hpc Ha Hv Hr Hal Hm).
        - exact (stat_mis_1 n b s a Hc Hpc Ha Hr Hal Hm).
        - exact (stat_mis_2 n b s a v Hc Hpc Ha Hv Hr Hal Hm).
        - exact (stat_mis_3 n b s a Hc Hpc Ha Hr Hal Hm).
        - exact (stat_mis_4 n b s a v Hc Hpc Ha Hv Hr Hal Hm).
        - exact (stat_mis_5 n b s a Hc Hpc Ha Hr Hal Hm).
        - exact (stat_mis_6 n b s a v Hc Hpc Ha Hv Hr Hal Hm).
        - exact (stat_mis_7 n b s a Hc Hpc Ha Hr Hal Hm).
Qed.

(* A store of stat at any address of the buffer. *)
Lemma stat_sw n b s pc word off r a v :
        In (pc, word, off, r) stat_sws ->
        conf_default s ->
        reg T.PC pc s ->
        reg T.x10 a s ->
        stat_src r v s ->
        stat_rg a ->
        mem_word pc word s ->
        (a mod 4 = 0 ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ only (step_regs (T.R_bitvector_64 T.PC))
                        (Build_state (st_regs s)
                                (_mem_write (st_mem s) (definitions.Z_to_bv 64 (a + off)) 4
                                        (definitions.Z_to_bv 32 v))) s'
                /\ reg T.PC (pc + 4) s') ->
                exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ stat_st s (a + off) v (pc + 4) s'.
Proof.
        intros Hin Hc Hpc Ha Hv Hr Hm Hal. destruct (Z.eq_dec (a mod 4) 0) as [E | E].
        - destruct (Hal E) as (s' & Ho & Hl & Hpc'). exists s'.
          exact (conj Ho (stat_st_of s (a + off) v (pc + 4) s' Hl Hpc')).
        - exact (stat_sw_mis n b s pc word off r a v Hin Hc Hpc Ha Hv Hr E Hm).
Qed.

Ltac stat_in :=
        cbn [In stat_sws]; repeat first [ left; reflexivity | right ].

(* ========================================================================== *)
(* Code                                                                       *)
(* ========================================================================== *)

(* The code of tl_log stays where the memory below the data stays. *)
Lemma stat_text_kept stmnts addr s s' :
        (forall a, definitions.bv_unsigned a < TL -> st_mem s' a = st_mem s a) ->
        0 <= addr ->
        addr + 4 * Z.of_nat (List.length stmnts) <= TL ->
        _init_s_text stmnts addr s ->
                _init_s_text stmnts addr s'.
Proof.
        intros Hm. revert addr. induction stmnts as [| [ins] t IH]; intros addr H0 H1 H.
        - exact I.
        - cbn [List.length] in H1. destruct H as (Ht & Hi). split.
          + apply IH; [lia | lia | exact Ht].
          + pose proof (instr_mem_word ins addr s Hi) as Hw.
            assert (Hk : mem_kept TL (2 ^ 64) s s').
            { intros a Ha. apply Hm. pose proof (stat_bv_range a) as Hr.
              destruct (Z_lt_le_dec (definitions.bv_unsigned a) TL) as [E | E]; [exact E |].
              exfalso. apply Ha. split; [exact E | apply Hr]. }
            pose proof (mem_word_kept TL (2 ^ 64) addr _ s s' Hk H0
                    ltac:(unfold TL in *; lia) ltac:(unfold TL in *; lia) Hw) as Hw'.
            unfold mem_word in Hw'. unfold st_mem_read. rewrite Hw'.
            apply definitions.Z_to_bv_bv_unsigned.
Qed.

Lemma stat_src_kept sec addr s s' :
        (forall a, definitions.bv_unsigned a < TL -> st_mem s' a = st_mem s a) ->
        0 <= addr ->
        addr + _section_size sec <= TL ->
        exec_init_src_1 sec addr s ->
                exec_init_src_1 sec addr s'.
Proof.
        intros Hm H0 H1. destruct sec as [l | l]; cbn [exec_init_src_1 _section_size] in *.
        - apply stat_text_kept; [exact Hm | exact H0 | lia].
        - apply init_s_data_bytes; [lia | unfold TL in H1; lia |].
          intros a Ha. apply Hm. lia.
Qed.

Lemma stat_code_ok l s :
        E_precond e_static l ->
        (forall a, definitions.bv_unsigned a < TL -> st_mem s a = st_mem l a) ->
                code_ok s.
Proof.
        intros He Hm.
        destruct He as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & C0 & C1 & C2 & C3 & C4 & C5).
        unfold code_ok.
        refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
        all: apply (stat_src_kept _ _ l s Hm); [lia | vm_compute; congruence | assumption].
Qed.

(* The words of `tl_log_stat_sec e_static`. *)
Lemma stat_words s :
        code_ok s ->
                mem_word 0x12400 1049271 s
                /\ mem_word 0x12404 164499 s
                /\ mem_word 0x12408 172803 s
                /\ mem_word 0x1240c 1049491 s
                /\ mem_word 0x12410 41098851 s
                /\ mem_word 0x12414 525111 s
                /\ mem_word 0x12418 6627363 s
                /\ mem_word 0x1241c 336419 s
                /\ mem_word 0x12420 16950019 s
                /\ mem_word 0x12424 6628387 s
                /\ mem_word 0x12428 337443 s
                /\ mem_word 0x1242c 21144323 s
                /\ mem_word 0x12430 6629411 s
                /\ mem_word 0x12434 338467 s
                /\ mem_word 0x12438 12755715 s
                /\ mem_word 0x1243c 6630435 s
                /\ mem_word 0x12440 339491 s
                /\ mem_word 0x12444 1299 s
                /\ mem_word 0x12448 32871 s
                /\ mem_word 0x1244c 4293920019 s
                /\ mem_word 0x12450 32871 s.
Proof.
        intros (_ & _ & _ & _ & _ & H).
        let v := eval vm_compute in (tl_log_stat_sec e_static) in
        change (tl_log_stat_sec e_static) with v in H.
        cbn [exec_init_src_1 _init_s_text] in H.
        repeat match goal with H : _ /\ _ |- _ => destruct H end.
        repeat match goal with H : st_mem_read _ _ 4 = _instr_to_bv _ |- _ => instr_word H end.
        repeat match goal with |- _ /\ _ => split end; assumption.
Qed.

Lemma stat_size :
        _section_size (tl_log_stat_sec e_static) = 84.
Proof.
        vm_compute. reflexivity.
Qed.

(* ========================================================================== *)
(* The data of tl_log and the spec                                            *)
(* ========================================================================== *)

Lemma stat_GT l fs fl sg :
        G l fs fl sg ->
        w l 0 = 1 ->
                L.st_setup sg = Some true
                /\ w l 12 = L.log_nxt sg
                /\ w l 16 = L.st_dur_lo sg
                /\ w l 20 = L.st_dur_hi sg
                /\ sbnd sg.
Proof.
        unfold G. intros (Hb & H) H0. destruct (L.st_setup sg) as [[|] |].
        - destruct H as (_ & _ & _ & H12 & H16 & H20 & _).
          exact (conj eq_refl (conj H12 (conj H16 (conj H20 Hb)))).
        - destruct H as (H1 & _). lia.
        - destruct H as (H1 & _). lia.
Qed.

Lemma stat_sbnd sg :
        sbnd sg ->
                0 <= L.st_dur_lo sg
                /\ L.st_dur_lo sg <= L.st_truncate_offset sg
                /\ L.st_truncate_offset sg <= L.st_dur_hi sg
                /\ L.st_dur_hi sg <= L.log_nxt sg
                /\ L.log_nxt sg < 2 ^ 30.
Proof.
        intros (B0 & B1 & B2 & B3 & B4 & B5). lia.
Qed.

(* `G` reads the fields of the spec, not its operation. *)
Lemma stat_G_fields s fs fl sg sg' :
        G s fs fl sg ->
        L.st_setup sg' = L.st_setup sg ->
        L.st_log sg' = L.st_log sg ->
        L.st_truncate_offset sg' = L.st_truncate_offset sg ->
        L.st_dur_lo sg' = L.st_dur_lo sg ->
        L.st_dur_hi sg' = L.st_dur_hi sg ->
                G s fs fl sg'.
Proof.
        intros HG E1 E2 E3 E4 E5.
        assert (EN : L.log_nxt sg' = L.log_nxt sg) by (unfold L.log_nxt; rewrite E2; reflexivity).
        assert (EB : forall o, lbyte sg' o = lbyte sg o) by (intros o; unfold lbyte; rewrite EN, E2; reflexivity).
        assert (ER : forall f lo hi, fring f sg lo hi -> fring f sg' lo hi).
        { unfold fring. intros f lo hi H o Ho. rewrite EB. exact (H o Ho). }
        unfold G in *. destruct HG as (Hb & H). split.
        - unfold sbnd in *. rewrite EN, E3, E4, E5. exact Hb.
        - rewrite E1, E3, E4, E5, EN. destruct (L.st_setup sg) as [[|] |] eqn:ES.
          + destruct H as (H0 & H4 & H8 & H12 & H16 & H20 & Hfs & Hm & Hf & Hx).
            refine (conj H0 (conj H4 (conj H8 (conj H12 (conj H16 (conj H20
                    (conj Hfs (conj Hm (conj (ER _ _ _ Hf) _))))))))).
            intros o Ho. rewrite EB. exact (Hx o Ho).
          + destruct H as (H0 & Hr). split; [exact H0 |].
            intros l' Hl'. destruct (Hr l' Hl') as (lo & hi & Hm & Hf & Hc).
            exists lo, hi. split; [exact Hm |]. split; [exact (ER _ _ _ Hf) |].
            rewrite E3, E4, E5, EN.
            destruct Hc as [Hc | (_ & Hc)]; [left; exact Hc |].
            right. split; [left; exact E1 | exact Hc].
          + destruct H as (H0 & H5 & H6 & H7 & Hfs & Ha & Hm & Hf & Hn & Ht).
            exact (conj H0 (conj H5 (conj H6 (conj H7 (conj Hfs (conj Ha (conj Hm
                    (conj (ER _ _ _ Hf) (conj Hn Ht))))))))).
Qed.

(* ========================================================================== *)
(* What holds in every state of a call                                        *)
(* ========================================================================== *)

(* The facts of the label `l`: fixed during the call. *)
Definition stat_fix (l : state) (sg : L.state) (fs : option bool) (fl : FT.log) : Prop :=
        _pc_addr l = 0x12400
        /\ E_precond e_static l
        /\ G l fs fl sg.

(* The conf, the kept regs, the return address. *)
Definition stat_base (l s : state) : Prop :=
        conf_default s
        /\ abi_stepcond l s
        /\ abi_ra s = abi_ra l.

Lemma stat_base_only rl l s s' :
        only rl s s' ->
        stat_base l s ->
        forallb (fun r => negb (reg_in rl r)) (abi_keep_regs ++ preserve_conf_regs) = true ->
        reg_in rl (T.R_bitvector_64 T.x1) = false ->
                stat_base l s'.
Proof.
        intros Ho (H1 & H3 & H4) Hf Hr.
        pose proof (abi_stepcond_only rl s s' Hf Ho) as Ha.
        split; [exact (conf_keep s s' (proj2 Ha) H1) |].
        split; [exact (abi_stepcond_trans _ _ _ H3 Ha) |].
        exact (eq_trans (abi_only rl T.x1 s s' Ho Hr) H4).
Qed.

Lemma stat_base_elp rl l s s' :
        only rl s s' ->
        stat_base l s ->
        forallb (fun r => negb (reg_in rl r)) (abi_keep_regs ++ preserve_conf_regs_elp) = true ->
        reg_in rl (T.R_bitvector_64 T.x1) = false ->
        T.register_lookup (T.R_bitvector_1 T.elp) (st_regs s') = Values.mword_of_int 0 ->
                stat_base l s'.
Proof.
        intros Ho (H1 & H3 & H4) Hf Hr He.
        rewrite forallb_app, andb_true_iff in Hf. destruct Hf as (Hk & Hc).
        assert (Hp : preserve_conf s s').
        { apply (preserve_conf_only_elp rl s s' Hc Ho). rewrite He. symmetry.
          destruct H1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E & _). exact E. }
        assert (Ha : abi_stepcond s s').
        { split; [| exact Hp].
          rewrite forallb_forall in Hk.
          assert (Hq : forall r, In r abi_keep_regs ->
                  T.register_lookup r (st_regs s') = T.register_lookup r (st_regs s)).
          { intros r Hin. apply (proj2 Ho). specialize (Hk r Hin).
            destruct (reg_in rl r); [discriminate Hk | reflexivity]. }
          unfold abi_stepcond_preserve_regs, _state_regs_to_bv, st_regs_read, _regs_read.
          rewrite !Hq by (cbn; tauto). repeat split. }
        split; [exact (conf_keep s s' Hp H1) |].
        split; [exact (abi_stepcond_trans _ _ _ H3 Ha) |].
        exact (eq_trans (abi_only rl T.x1 s s' Ho Hr) H4).
Qed.

(* ========================================================================== *)
(* The points of a call                                                       *)
(* ========================================================================== *)

(* The point `k`: the instruction `k`. *)
Definition stat_pc (k : nat) : Z :=
        0x12400 + 4 * Z.of_nat k.

Definition stat_kof (p : Z) : nat :=
        Z.to_nat ((p - 0x12400) / 4).

Lemma stat_kof_pc k :
        stat_kof (stat_pc k) = k.
Proof.
        unfold stat_kof, stat_pc.
        replace (0x12400 + 4 * Z.of_nat k - 0x12400) with (Z.of_nat k * 4) by lia.
        rewrite Z.div_mul by lia. apply Nat2Z.id.
Qed.

Lemma stat_pc_code k :
        (k <= 20)%nat ->
                0x12400 <= stat_pc k < 0x12454.
Proof.
        intros H. unfold stat_pc. lia.
Qed.

(* The number of words stored at the point `k`. *)
Definition stat_nw (k : nat) : nat :=
        match k with
                | 7%nat => 1
                | 8%nat | 9%nat => 2
                | 10%nat => 3
                | 11%nat | 12%nat => 4
                | 13%nat => 5
                | 14%nat | 15%nat => 6
                | 16%nat => 7
                | 17%nat | 18%nat => 8
                | _ => 0
                end.

(* The regs at the point `k`. *)
Definition stat_pt (l : state) (sg : L.state) (k : nat) (s : state) : Prop :=
        match k with
                | 0%nat => only stat_tk l s
                | 1%nat | 2%nat =>
                        reg T.x5 0x100000 s
                        /\ reg T.x10 (abi_arg0 l) s
                | 3%nat =>
                        reg T.x5 0x100000 s
                        /\ reg T.x6 (stat_sx (w l 0)) s
                        /\ reg T.x10 (abi_arg0 l) s
                | 4%nat =>
                        reg T.x5 0x100000 s
                        /\ reg T.x6 (stat_sx (w l 0)) s
                        /\ reg T.x7 1 s
                        /\ reg T.x10 (abi_arg0 l) s
                | 6%nat =>
                        reg T.x5 0x100000 s
                        /\ w l 0 = 1
                        /\ reg T.x6 0x80000 s
                        /\ reg T.x10 (abi_arg0 l) s
                | 9%nat =>
                        reg T.x5 0x100000 s
                        /\ w l 0 = 1
                        /\ reg T.x6 (L.st_dur_lo sg) s
                        /\ reg T.x10 (abi_arg0 l) s
                | 12%nat =>
                        reg T.x5 0x100000 s
                        /\ w l 0 = 1
                        /\ reg T.x6 (L.st_dur_hi sg) s
                        /\ reg T.x10 (abi_arg0 l) s
                | 15%nat =>
                        reg T.x5 0x100000 s
                        /\ w l 0 = 1
                        /\ reg T.x6 (L.log_nxt sg) s
                        /\ reg T.x10 (abi_arg0 l) s
                | 5%nat | 7%nat | 8%nat | 10%nat | 11%nat | 13%nat | 14%nat | 16%nat =>
                        reg T.x5 0x100000 s
                        /\ w l 0 = 1
                        /\ reg T.x10 (abi_arg0 l) s
                | 17%nat => w l 0 = 1
                | 18%nat =>
                        w l 0 = 1
                        /\ reg T.x10 0 s
                | 19%nat => True
                | 20%nat => reg T.x10 (-1) s
                | _ => False
                end.

Definition stat_rc (l : state) (sg : L.state) (k : nat) (s : state) (fs : option bool) (fl : FT.log) : Prop :=
        stat_fix l sg fs fl
        /\ stat_base l s
        /\ reg T.PC (stat_pc k) s
        /\ stat_mem l sg (stat_nw k) s
        /\ stat_pt l sg k s.

Lemma stat_rc_le l sg k s fs fl :
        stat_rc l sg k s fs fl ->
                (k <= 20)%nat.
Proof.
        intros (_ & _ & _ & _ & Hp).
        do 21 (destruct k as [| k]; [lia |]).
        cbn [stat_pt] in Hp. destruct Hp.
Qed.

Lemma stat_rc_pc l sg k s fs fl :
        stat_rc l sg k s fs fl ->
                _pc_addr s = stat_pc k.
Proof.
        intros Hr. pose proof (stat_pc_code k (stat_rc_le _ _ _ _ _ _ Hr)) as R.
        destruct Hr as (_ & _ & Hpc & _). exact (reg_pc _ _ Hpc ltac:(lia)).
Qed.

Lemma stat_rc_code l sg k s fs fl :
        stat_rc l sg k s fs fl ->
                code_ok s.
Proof.
        intros ((H0 & He & _) & _ & _ & (Hm & _) & _).
        destruct (stat_pre l H0 He) as (_ & Hlo & _).
        apply (stat_code_ok l s He). intros a Ha. apply Hm. left. unfold TL in Ha. lia.
Qed.

(* ========================================================================== *)
(* Where the points are                                                       *)
(* ========================================================================== *)

Lemma stat_in_log p :
        0x12400 <= p < 0x12454 ->
                addr_in_log_sec e_static p = true.
Proof.
        intros Hp. unfold addr_in_log_sec.
        assert (H : addr_in_sec e_static "tl_log_stat" (tl_log_stat_sec e_static) p = true).
        { unfold addr_in_sec. rewrite stat_size.
          change (e_static "tl_log_stat"%string) with 0x12400.
          apply andb_true_iff. split; [apply Z.leb_le | apply Z.ltb_lt]; lia. }
        rewrite H, orb_true_r, !orb_true_l. reflexivity.
Qed.

Lemma stat_fop p s :
        0x12400 <= p < 0x12454 ->
        _pc_addr s = p ->
                fop_at s = None.
Proof.
        intros Hp H. unfold fop_at. cbv zeta. rewrite H.
        repeat match goal with
                | |- context [p =? ?c] => rewrite (proj2 (Z.eqb_neq p c)) by lia
                end.
        reflexivity.
Qed.

Lemma stat_in_sec p s :
        0x12400 <= p < 0x12454 ->
        _pc_addr s = p ->
                in_sec Ostat s.
Proof.
        intros Hp H. unfold in_sec. cbn [op_addr sec_of]. rewrite H, stat_size. lia.
Qed.

Lemma stat_pc_int p s :
        0x12400 < p < 0x12454 ->
        _pc_addr s = p ->
                pc_internal e_static s = true.
Proof.
        intros Hp H. unfold pc_internal, at_label. rewrite H, (stat_in_log p) by lia.
        change (e_static "tl_log_setup"%string) with 0x11000.
        change (e_static "tl_log_append"%string) with 0x11400.
        change (e_static "tl_log_read"%string) with 0x11800.
        change (e_static "tl_log_truncate_prefix"%string) with 0x11c00.
        change (e_static "tl_log_flush"%string) with 0x12000.
        change (e_static "tl_log_stat"%string) with 0x12400.
        repeat match goal with
                | |- context [p =? ?c] => rewrite (proj2 (Z.eqb_neq p c)) by lia
                end.
        reflexivity.
Qed.

(* ========================================================================== *)
(* The returns                                                                *)
(* ========================================================================== *)

(* The return of 0: the four values stored. *)
Lemma stat_ret_ok l sg s s' fs fl :
        stat_rc l sg 18 s fs fl ->
        only (step_regs_elp (T.R_bitvector_64 T.PC)) s s' ->
        T.register_lookup (T.R_bitvector_1 T.elp) (st_regs s') = Values.mword_of_int 0 ->
        reg T.PC (abi_ra l) s' ->
                RET Ostat l sg s s' fs fl.
Proof.
        intros ((H0 & He & HG) & Hb & _ & Hm & Hp) Hl Hel Hpc'.
        cbn [stat_pt stat_nw] in Hp, Hm. destruct Hp as (E1 & X10).
        pose proof (stat_base_elp _ _ _ _ Hl Hb eq_refl eq_refl Hel) as (_ & Ha' & _).
        pose proof (reg_only _ _ _ _ _ Hl X10 eq_refl) as X10'.
        pose proof (stat_mem_same l sg 8 s s' Hm (proj1 Hl)) as Hm'.
        assert (Hr : abi_signed_res0 s' = 0) by exact (stat_sres0 _ _ X10' ltac:(lia)).
        destruct (stat_GT l fs fl sg HG E1) as (ST & _ & _ & _ & _).
        destruct (stat_pre l H0 He) as (_ & Hlo & Hhi & Hn).
        destruct (stat_m64 l sg s' Hm' ltac:(lia) Hhi) as (V0 & V1 & V2 & V3).
        apply ret_intro.
        - exact H0.
        - exact He.
        - exact Ha'.
        - cbn [mem_frame]. intros a Ha _. exact (proj1 Hm' a Ha).
        - exact (reg_pc _ _ Hpc' (abi_range T.x1 l)).
        - change (L.log_op_stat (hid Ostat sg) (abi_signed_res0 s')
                  (_mem_64 (zt s') (abi_arg0 l)) (_mem_64 (zt s') (abi_arg0 l + 8))
                  (_mem_64 (zt s') (abi_arg0 l + 16)) (_mem_64 (zt s') (abi_arg0 l + 24))).
          rewrite !mem64_zt by first [ lia | intros x Hx; apply Hn; lia ].
          rewrite V0, V1, V2, V3, Hr. left.
          exact (conj ST (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl eq_refl))))).
        - apply (stat_G_fields s' fs fl sg); [| reflexivity ..].
          exact (G_tl l s' fs fl sg HG (stat_tl_same l sg 8 s' Hm' Hlo)).
Qed.

(* The return of -1: nothing stored. *)
Lemma stat_ret_err l sg s s' fs fl :
        stat_rc l sg 20 s fs fl ->
        only (step_regs_elp (T.R_bitvector_64 T.PC)) s s' ->
        T.register_lookup (T.R_bitvector_1 T.elp) (st_regs s') = Values.mword_of_int 0 ->
        reg T.PC (abi_ra l) s' ->
                RET Ostat l sg s s' fs fl.
Proof.
        intros ((H0 & He & HG) & Hb & _ & Hm & Hp) Hl Hel Hpc'.
        cbn [stat_pt stat_nw] in Hp, Hm.
        pose proof (stat_base_elp _ _ _ _ Hl Hb eq_refl eq_refl Hel) as (_ & Ha' & _).
        pose proof (reg_only _ _ _ _ _ Hl Hp eq_refl) as X10'.
        pose proof (stat_mem_same l sg 0 s s' Hm (proj1 Hl)) as Hm'.
        assert (Hr : abi_signed_res0 s' = -1) by exact (stat_sres0 _ _ X10' ltac:(lia)).
        destruct (stat_pre l H0 He) as (_ & Hlo & _ & _).
        apply ret_intro.
        - exact H0.
        - exact He.
        - exact Ha'.
        - cbn [mem_frame]. intros a Ha _. exact (proj1 Hm' a Ha).
        - exact (reg_pc _ _ Hpc' (abi_range T.x1 l)).
        - change (L.log_op_stat (hid Ostat sg) (abi_signed_res0 s')
                  (_mem_64 (zt s') (abi_arg0 l)) (_mem_64 (zt s') (abi_arg0 l + 8))
                  (_mem_64 (zt s') (abi_arg0 l + 16)) (_mem_64 (zt s') (abi_arg0 l + 24))).
          right. exact Hr.
        - apply (stat_G_fields s' fs fl sg); [| reflexivity ..].
          exact (G_tl l s' fs fl sg HG (stat_tl_same l sg 0 s' Hm' Hlo)).
Qed.

(* ========================================================================== *)
(* One instruction of a call                                                  *)
(* ========================================================================== *)

(* The rest of a step to the point of the goal, from the facts at
        hand: the memory of `s` kept. *)
Ltac stat_go Hl :=
        split; [assumption |];
        split; [assumption |];
        split; [assumption |];
        split; [cbn [stat_nw]; eapply stat_mem_same; [eassumption | exact (proj1 Hl)] |];
        cbn [stat_pt]; regs_after Hl.

(* The same after a store: the memory given. *)
Ltac stat_go_st Hl Hm' :=
        split; [assumption |];
        split; [assumption |];
        split; [assumption |];
        split; [cbn [stat_nw]; exact Hm' |];
        cbn [stat_pt]; regs_after Hl.

Lemma stat_step l sg k s fs fl :
        stat_rc l sg k s fs fl ->
                forall n b, exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ ((exists k', (k < k')%nat /\ stat_rc l sg k' s' fs fl)
                    \/ RET Ostat l sg s s' fs fl).
Proof.
        intros Hr n b. pose proof (stat_rc_le _ _ _ _ _ _ Hr) as Hk.
        pose proof Hr as (Hx & Hb & Hpc & Hm & Hp).
        pose proof Hx as (H0 & He & HG).
        pose proof Hb as (Hc & Ha & Hra).
        pose proof (stat_words s (stat_rc_code _ _ _ _ _ _ Hr)) as
                (M0 & M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8 & M9 & M10 & M11 & M12 & M13 & M14
                 & M15 & M16 & M17 & M18 & M19 & M20).
        destruct (stat_pre l H0 He) as (Hrg & Hlo & Hhi & Hn).
        destruct k as [| k].
        { (* stat + 0: lui t0 *)
          cbn [stat_pt stat_nw] in Hp, Hm.
          pose proof (stat_a0_tk l s Hp) as X10.
          destruct (stat_0 n b s Hc Hpc M0) as (s' & Ho & Hl & Hpc' & X5').
          pose proof (stat_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
          exists s'. split; [exact Ho |]. left. exists 1%nat. split; [lia |]. stat_go Hl. }
        destruct k as [| k].
        { (* stat + 4: addi t0, t0, 0 *)
          cbn [stat_pt stat_nw] in Hp, Hm. destruct Hp as (X5 & X10).
          destruct (stat_1 n b s _ Hc Hpc X5 M1) as (s' & Ho & Hl & Hpc' & X5').
          pose proof (stat_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
          exists s'. split; [exact Ho |]. left. exists 2%nat. split; [lia |]. stat_go Hl. }
        destruct k as [| k].
        { (* stat + 8: lw t1, 0(t0) *)
          cbn [stat_pt stat_nw] in Hp, Hm. destruct Hp as (X5 & X10).
          destruct (stat_2 n b s (w l 0) Hc Hpc X5 (stat_ld l sg _ s 0 0x100000 Hm Hlo ltac:(lia) eq_refl)
                  (stat_w_range l 0) M2) as (s' & Ho & Hl & Hpc' & X6').
          change (reg T.x6 (stat_sx (w l 0)) s') in X6'.
          pose proof (stat_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
          exists s'. split; [exact Ho |]. left. exists 3%nat. split; [lia |]. stat_go Hl. }
        destruct k as [| k].
        { (* stat + 12: addi t2, zero, 1 *)
          cbn [stat_pt stat_nw] in Hp, Hm. destruct Hp as (X5 & X6 & X10).
          destruct (stat_3 n b s Hc Hpc M3) as (s' & Ho & Hl & Hpc' & X7').
          pose proof (stat_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
          exists s'. split; [exact Ho |]. left. exists 4%nat. split; [lia |]. stat_go Hl. }
        destruct k as [| k].
        { (* stat + 16: bne t1, t2 *)
          cbn [stat_pt stat_nw] in Hp, Hm. destruct Hp as (X5 & X6 & X7 & X10).
          destruct (Z.eq_dec (w l 0) 1) as [E | E].
          - destruct (stat_4_n n b s _ _ Hc Hpc X6 X7 (stat_sx_eq1 _ E) M4) as (s' & Ho & Hl & Hpc').
            pose proof (stat_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
            exists s'. split; [exact Ho |]. left. exists 5%nat. split; [lia |]. stat_go Hl.
          - destruct (stat_4_t n b s _ _ Hc Hpc X6 X7 (stat_sx_ne1 _ (stat_w_range l 0) E) M4)
                    as (s' & Ho & Hl & Hpc').
            pose proof (stat_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
            exists s'. split; [exact Ho |]. left. exists 19%nat. split; [lia |]. stat_go Hl. }
        destruct k as [| k].
        { (* stat + 20: lui t1, 128 *)
          cbn [stat_pt stat_nw] in Hp, Hm. destruct Hp as (X5 & E1 & X10).
          destruct (stat_5 n b s Hc Hpc M5) as (s' & Ho & Hl & Hpc' & X6').
          pose proof (stat_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
          exists s'. split; [exact Ho |]. left. exists 6%nat. split; [lia |]. stat_go Hl. }
        destruct k as [| k].
        { (* stat + 24: sw t1, 0(a0) *)
          cbn [stat_pt stat_nw] in Hp, Hm. destruct Hp as (X5 & E1 & X6 & X10).
          destruct (stat_sw n b s 0x12418 6627363 0 (Some T.x6) (abi_arg0 l) 0x80000 ltac:(stat_in)
                  Hc Hpc X10 X6 Hrg M6 (fun E => stat_6 n b s _ _ Hc Hpc X10 X6 Hrg E M6))
                  as (s' & Ho & Hl & Hm2 & Hpc').
          pose proof (stat_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
          pose proof (stat_mem_store l sg 0 s s' 0 0x80000 Hm ltac:(lia) eq_refl ltac:(lia) Hhi Hm2
                  ltac:(lia) eq_refl) as Hm'.
          exists s'. split; [exact Ho |]. left. exists 7%nat. split; [lia |]. stat_go_st Hl Hm'. }
        destruct k as [| k].
        { (* stat + 28: sw zero, 4(a0) *)
          cbn [stat_pt stat_nw] in Hp, Hm. destruct Hp as (X5 & E1 & X10).
          destruct (stat_sw n b s 0x1241c 336419 4 None (abi_arg0 l) 0 ltac:(stat_in)
                  Hc Hpc X10 eq_refl Hrg M7 (fun E => stat_7 n b s _ Hc Hpc X10 Hrg E M7))
                  as (s' & Ho & Hl & Hm2 & Hpc').
          pose proof (stat_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
          pose proof (stat_mem_store l sg 1 s s' 4 0 Hm ltac:(lia) eq_refl ltac:(lia) Hhi Hm2
                  ltac:(lia) eq_refl) as Hm'.
          exists s'. split; [exact Ho |]. left. exists 8%nat. split; [lia |]. stat_go_st Hl Hm'. }
        destruct k as [| k].
        { (* stat + 32: lw t1, 16(t0) *)
          cbn [stat_pt stat_nw] in Hp, Hm. destruct Hp as (X5 & E1 & X10).
          destruct (stat_GT l fs fl sg HG E1) as (ST & W12 & W16 & W20 & Hsb).
          pose proof (stat_sbnd sg Hsb) as Hbd.
          destruct (stat_8 n b s (w l 16) Hc Hpc X5 (stat_ld l sg _ s 16 0x100010 Hm Hlo ltac:(lia) eq_refl)
                  (stat_w_range l 16) M8) as (s' & Ho & Hl & Hpc' & X6').
          change (reg T.x6 (stat_sx (w l 16)) s') in X6'.
          rewrite W16, stat_sx_lo in X6' by lia.
          pose proof (stat_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
          exists s'. split; [exact Ho |]. left. exists 9%nat. split; [lia |]. stat_go Hl. }
        destruct k as [| k].
        { (* stat + 36: sw t1, 8(a0) *)
          cbn [stat_pt stat_nw] in Hp, Hm. destruct Hp as (X5 & E1 & X6 & X10).
          destruct (stat_GT l fs fl sg HG E1) as (ST & W12 & W16 & W20 & Hsb).
          pose proof (stat_sbnd sg Hsb) as Hbd.
          destruct (stat_sw n b s 0x12424 6628387 8 (Some T.x6) (abi_arg0 l) (L.st_dur_lo sg) ltac:(stat_in)
                  Hc Hpc X10 X6 Hrg M9 (fun E => stat_9 n b s _ _ Hc Hpc X10 X6 Hrg E M9))
                  as (s' & Ho & Hl & Hm2 & Hpc').
          pose proof (stat_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
          pose proof (stat_mem_store l sg 2 s s' 8 (L.st_dur_lo sg) Hm ltac:(lia) eq_refl ltac:(lia) Hhi Hm2
                  ltac:(lia) eq_refl) as Hm'.
          exists s'. split; [exact Ho |]. left. exists 10%nat. split; [lia |]. stat_go_st Hl Hm'. }
        destruct k as [| k].
        { (* stat + 40: sw zero, 12(a0) *)
          cbn [stat_pt stat_nw] in Hp, Hm. destruct Hp as (X5 & E1 & X10).
          destruct (stat_sw n b s 0x12428 337443 12 None (abi_arg0 l) 0 ltac:(stat_in)
                  Hc Hpc X10 eq_refl Hrg M10 (fun E => stat_10 n b s _ Hc Hpc X10 Hrg E M10))
                  as (s' & Ho & Hl & Hm2 & Hpc').
          pose proof (stat_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
          pose proof (stat_mem_store l sg 3 s s' 12 0 Hm ltac:(lia) eq_refl ltac:(lia) Hhi Hm2
                  ltac:(lia) eq_refl) as Hm'.
          exists s'. split; [exact Ho |]. left. exists 11%nat. split; [lia |]. stat_go_st Hl Hm'. }
        destruct k as [| k].
        { (* stat + 44: lw t1, 20(t0) *)
          cbn [stat_pt stat_nw] in Hp, Hm. destruct Hp as (X5 & E1 & X10).
          destruct (stat_GT l fs fl sg HG E1) as (ST & W12 & W16 & W20 & Hsb).
          pose proof (stat_sbnd sg Hsb) as Hbd.
          destruct (stat_11 n b s (w l 20) Hc Hpc X5 (stat_ld l sg _ s 20 0x100014 Hm Hlo ltac:(lia) eq_refl)
                  (stat_w_range l 20) M11) as (s' & Ho & Hl & Hpc' & X6').
          change (reg T.x6 (stat_sx (w l 20)) s') in X6'.
          rewrite W20, stat_sx_lo in X6' by lia.
          pose proof (stat_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
          exists s'. split; [exact Ho |]. left. exists 12%nat. split; [lia |]. stat_go Hl. }
        destruct k as [| k].
        { (* stat + 48: sw t1, 16(a0) *)
          cbn [stat_pt stat_nw] in Hp, Hm. destruct Hp as (X5 & E1 & X6 & X10).
          destruct (stat_GT l fs fl sg HG E1) as (ST & W12 & W16 & W20 & Hsb).
          pose proof (stat_sbnd sg Hsb) as Hbd.
          destruct (stat_sw n b s 0x12430 6629411 16 (Some T.x6) (abi_arg0 l) (L.st_dur_hi sg) ltac:(stat_in)
                  Hc Hpc X10 X6 Hrg M12 (fun E => stat_12 n b s _ _ Hc Hpc X10 X6 Hrg E M12))
                  as (s' & Ho & Hl & Hm2 & Hpc').
          pose proof (stat_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
          pose proof (stat_mem_store l sg 4 s s' 16 (L.st_dur_hi sg) Hm ltac:(lia) eq_refl ltac:(lia) Hhi Hm2
                  ltac:(lia) eq_refl) as Hm'.
          exists s'. split; [exact Ho |]. left. exists 13%nat. split; [lia |]. stat_go_st Hl Hm'. }
        destruct k as [| k].
        { (* stat + 52: sw zero, 20(a0) *)
          cbn [stat_pt stat_nw] in Hp, Hm. destruct Hp as (X5 & E1 & X10).
          destruct (stat_sw n b s 0x12434 338467 20 None (abi_arg0 l) 0 ltac:(stat_in)
                  Hc Hpc X10 eq_refl Hrg M13 (fun E => stat_13 n b s _ Hc Hpc X10 Hrg E M13))
                  as (s' & Ho & Hl & Hm2 & Hpc').
          pose proof (stat_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
          pose proof (stat_mem_store l sg 5 s s' 20 0 Hm ltac:(lia) eq_refl ltac:(lia) Hhi Hm2
                  ltac:(lia) eq_refl) as Hm'.
          exists s'. split; [exact Ho |]. left. exists 14%nat. split; [lia |]. stat_go_st Hl Hm'. }
        destruct k as [| k].
        { (* stat + 56: lw t1, 12(t0) *)
          cbn [stat_pt stat_nw] in Hp, Hm. destruct Hp as (X5 & E1 & X10).
          destruct (stat_GT l fs fl sg HG E1) as (ST & W12 & W16 & W20 & Hsb).
          pose proof (stat_sbnd sg Hsb) as Hbd.
          destruct (stat_14 n b s (w l 12) Hc Hpc X5 (stat_ld l sg _ s 12 0x10000c Hm Hlo ltac:(lia) eq_refl)
                  (stat_w_range l 12) M14) as (s' & Ho & Hl & Hpc' & X6').
          change (reg T.x6 (stat_sx (w l 12)) s') in X6'.
          rewrite W12, stat_sx_lo in X6' by lia.
          pose proof (stat_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
          exists s'. split; [exact Ho |]. left. exists 15%nat. split; [lia |]. stat_go Hl. }
        destruct k as [| k].
        { (* stat + 60: sw t1, 24(a0) *)
          cbn [stat_pt stat_nw] in Hp, Hm. destruct Hp as (X5 & E1 & X6 & X10).
          destruct (stat_GT l fs fl sg HG E1) as (ST & W12 & W16 & W20 & Hsb).
          pose proof (stat_sbnd sg Hsb) as Hbd.
          destruct (stat_sw n b s 0x1243c 6630435 24 (Some T.x6) (abi_arg0 l) (L.log_nxt sg) ltac:(stat_in)
                  Hc Hpc X10 X6 Hrg M15 (fun E => stat_15 n b s _ _ Hc Hpc X10 X6 Hrg E M15))
                  as (s' & Ho & Hl & Hm2 & Hpc').
          pose proof (stat_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
          pose proof (stat_mem_store l sg 6 s s' 24 (L.log_nxt sg) Hm ltac:(lia) eq_refl ltac:(lia) Hhi Hm2
                  ltac:(lia) eq_refl) as Hm'.
          exists s'. split; [exact Ho |]. left. exists 16%nat. split; [lia |]. stat_go_st Hl Hm'. }
        destruct k as [| k].
        { (* stat + 64: sw zero, 28(a0) *)
          cbn [stat_pt stat_nw] in Hp, Hm. destruct Hp as (X5 & E1 & X10).
          destruct (stat_sw n b s 0x12440 339491 28 None (abi_arg0 l) 0 ltac:(stat_in)
                  Hc Hpc X10 eq_refl Hrg M16 (fun E => stat_16 n b s _ Hc Hpc X10 Hrg E M16))
                  as (s' & Ho & Hl & Hm2 & Hpc').
          pose proof (stat_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
          pose proof (stat_mem_store l sg 7 s s' 28 0 Hm ltac:(lia) eq_refl ltac:(lia) Hhi Hm2
                  ltac:(lia) eq_refl) as Hm'.
          exists s'. split; [exact Ho |]. left. exists 17%nat. split; [lia |]. stat_go_st Hl Hm'. }
        destruct k as [| k].
        { (* stat + 68: addi a0, zero, 0 *)
          cbn [stat_pt stat_nw] in Hp, Hm.
          destruct (stat_17 n b s Hc Hpc M17) as (s' & Ho & Hl & Hpc' & X10').
          pose proof (stat_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
          exists s'. split; [exact Ho |]. left. exists 18%nat. split; [lia |]. stat_go Hl. }
        destruct k as [| k].
        { (* stat + 72: jalr zero, 0(ra) *)
          cbn [stat_pt stat_nw] in Hp, Hm.
          assert (XRA : reg T.x1 (abi_ra l) s) by (rewrite <- Hra; exact (abi_reg T.x1 s)).
          destruct (stat_18 n b s (abi_ra l) Hc Hpc XRA (proj1 (proj2 (proj2 He))) M18)
                  as (s' & Ho & Hl & Hel & Hpc').
          exists s'. split; [exact Ho |]. right.
          exact (stat_ret_ok l sg s s' fs fl Hr Hl Hel Hpc'). }
        destruct k as [| k].
        { (* stat + 76: addi a0, zero, -1 *)
          cbn [stat_pt stat_nw] in Hp, Hm.
          destruct (stat_19 n b s Hc Hpc M19) as (s' & Ho & Hl & Hpc' & X10').
          pose proof (stat_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
          exists s'. split; [exact Ho |]. left. exists 20%nat. split; [lia |]. stat_go Hl. }
        destruct k as [| k].
        { (* stat + 80: jalr zero, 0(ra) *)
          cbn [stat_pt stat_nw] in Hp, Hm.
          assert (XRA : reg T.x1 (abi_ra l) s) by (rewrite <- Hra; exact (abi_reg T.x1 s)).
          destruct (stat_20 n b s (abi_ra l) Hc Hpc XRA (proj1 (proj2 (proj2 He))) M20)
                  as (s' & Ho & Hl & Hel & Hpc').
          exists s'. split; [exact Ho |]. right.
          exact (stat_ret_err l sg s s' fs fl Hr Hl Hel Hpc'). }
        lia.
Qed.

Lemma stat_step_1 l sg k s s' fs fl :
        stat_rc l sg k s fs fl ->
        exec_eval_step_1 s s' ->
                (exists k', (k < k')%nat /\ stat_rc l sg k' s' fs fl)
                \/ RET Ostat l sg s s' fs fl.
Proof.
        intros Hr. exact (proj1 (step_tla s _ (stat_step l sg k s fs fl Hr)) s').
Qed.

(* A tick keeps the point. *)
Lemma stat_tick l sg k s s' fs fl :
        stat_rc l sg k s fs fl ->
        only stat_tk s s' ->
                stat_rc l sg k s' fs fl.
Proof.
        intros (Hx & Hb & Hpc & Hm & Hp) Hl.
        pose proof (stat_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
        pose proof (reg_only _ _ _ _ _ Hl Hpc eq_refl) as Hpc'.
        split; [exact Hx |]. split; [exact Hb' |]. split; [exact Hpc' |].
        split; [exact (stat_mem_same _ _ _ _ _ Hm (proj1 Hl)) |].
        destruct k as [| k].
        - cbn [stat_pt] in *. exact (stat_tk_trans _ _ _ Hp Hl).
        - do 20 (destruct k as [| k];
                  [ cbn [stat_pt] in *;
                    repeat match goal with H : _ /\ _ |- _ => destruct H end;
                    regs_after Hl | ]).
          cbn [stat_pt] in Hp. destruct Hp.
Qed.

(* ========================================================================== *)
(* The contract                                                               *)
(* ========================================================================== *)

Definition stat_C (l : state) (sg : L.state) (s : state) (fs : option bool) (fl : FT.log) : Prop :=
        exists k, stat_rc l sg k s fs fl.

Definition stat_M (l : state) (sg : L.state) (s : state) (fs : option bool) (fl : FT.log) : nat :=
        (21 - stat_kof (_pc_addr s))%nat.

Lemma stat_c_entry l sg fs fl :
        _pc_addr l = op_addr Ostat ->
        E_precond e_static l ->
        G l fs fl sg ->
        L.st_arg sg = arg_of Ostat (zt l) ->
                stat_C l sg l fs fl.
Proof.
        intros H0 He HG _. exists 0%nat.
        split; [exact (conj H0 (conj He HG)) |].
        split; [exact (conj (proj1 (proj2 He)) (conj (abi_stepcond_refl l) eq_refl)) |].
        split; [exact (pc_reg _ _ H0) |].
        split; [exact (stat_mem_lab l sg) |].
        exact (only_refl _ _).
Qed.

Lemma stat_c_in l sg s fs fl :
        stat_C l sg s fs fl ->
                (in_sec Ostat s \/ fop_at s <> None)
                /\ conf_default s
                /\ code_ok s
                /\ (pc_internal e_static s = true \/ _pc_addr s = op_addr Ostat).
Proof.
        intros (k & Hr). pose proof (stat_rc_le _ _ _ _ _ _ Hr) as Hk.
        pose proof (stat_rc_pc _ _ _ _ _ _ Hr) as Hpc.
        pose proof (stat_rc_code _ _ _ _ _ _ Hr) as Hco.
        pose proof (stat_pc_code k Hk) as R.
        destruct Hr as (_ & (Hc & _) & _).
        split; [left; exact (stat_in_sec _ s R Hpc) |].
        split; [exact Hc |]. split; [exact Hco |].
        destruct k as [| k].
        - right. exact Hpc.
        - left. apply (stat_pc_int (stat_pc (S k)) s); [unfold stat_pc in *; lia | exact Hpc].
Qed.

Lemma stat_c_lab l sg s fs fl :
        stat_C l sg s fs fl ->
        _pc_addr s = op_addr Ostat ->
                lab_eq l s.
Proof.
        intros (k & Hr) H. pose proof (stat_rc_pc _ _ _ _ _ _ Hr) as Hpc.
        destruct k as [| k].
        - destruct Hr as (_ & _ & _ & _ & Hp). cbn [stat_pt] in Hp. exact (stat_tk_lab l s Hp).
        - exfalso. rewrite Hpc in H. cbn [op_addr] in H. unfold stat_pc in H. lia.
Qed.

Lemma stat_c_file l sg s fs fl y :
        stat_C l sg s fs fl ->
        fop_at s = Some y ->
                fpre y s fs /\ abi_ra s <> _pc_addr s.
Proof.
        intros (k & Hr) Hy. pose proof (stat_rc_le _ _ _ _ _ _ Hr) as Hk.
        pose proof (stat_rc_pc _ _ _ _ _ _ Hr) as Hpc.
        rewrite (stat_fop _ s (stat_pc_code k Hk) Hpc) in Hy. discriminate Hy.
Qed.

Lemma stat_c_enabled l sg s fs fl :
        stat_C l sg s fs fl ->
        in_code s ->
                exists s', exec_eval_step_1 s s' /\ s' <> s.
Proof.
        intros (k & Hr) _. pose proof (stat_rc_le _ _ _ _ _ _ Hr) as Hk.
        pose proof (stat_rc_pc _ _ _ _ _ _ Hr) as Hpc.
        destruct (proj2 (step_tla s _ (stat_step l sg k s fs fl Hr))) as (s' & H1 & Hs').
        exists s'. split; [exact H1 |]. intros ->.
        destruct Hs' as [(k' & Hlt & Hr') | Hret].
        - pose proof (stat_rc_pc _ _ _ _ _ _ Hr') as Hpc'. rewrite Hpc in Hpc'.
          pose proof (f_equal stat_kof Hpc') as E.
          rewrite !stat_kof_pc in E. lia.
        - destruct Hret as (Hout & _).
          rewrite Hpc, (stat_in_log _ (stat_pc_code k Hk)) in Hout. discriminate Hout.
Qed.

Lemma stat_c_reset l sg s fs fl :
        stat_C l sg s fs fl ->
                rec_ok fl (if Z.eqb (_pc_addr s) (op_addr Ostat) then sg else hid Ostat sg).
Proof.
        intros (k & (_ & _ & HG) & _).
        destruct (Z.eqb _ _); [exact (G_rec l fs fl sg HG) | exact (G_rec_hid Ostat l fs fl sg HG)].
Qed.

Lemma stat_c_step l sg s fs fl s' fs' fl' :
        stat_C l sg s fs fl ->
        STEP s fs fl s' fs' fl' ->
        s' <> s ->
                RET Ostat l sg s s' fs' fl'
                \/ (stat_C l sg s' fs' fl'
                     /\ ((stat_M l sg s' fs' fl' < stat_M l sg s fs fl)%nat
                         \/ (exec_eval_step_2 s s' /\ stat_M l sg s' fs' fl' = stat_M l sg s fs fl))).
Proof.
        intros (k & Hr) (Hs1 & _) _.
        pose proof (stat_rc_le _ _ _ _ _ _ Hr) as Hk.
        pose proof (stat_rc_pc _ _ _ _ _ _ Hr) as Hpc.
        assert (Hin : in_code s) by (exists Ostat; exact (stat_in_sec _ s (stat_pc_code k Hk) Hpc)).
        destruct (Hs1 Hin) as ([H1 | H2] & -> & ->).
        - destruct (stat_step_1 l sg k s s' fs fl Hr H1) as [(k' & Hlt & Hr') | Hret].
          + right. split; [exists k'; exact Hr' |]. left. unfold stat_M.
            rewrite (stat_rc_pc _ _ _ _ _ _ Hr'), Hpc, !stat_kof_pc.
            pose proof (stat_rc_le _ _ _ _ _ _ Hr'). lia.
          + left. exact Hret.
        - right. pose proof (stat_tick l sg k s s' fs fl Hr (tick_tla s s' H2)) as Hr'.
          split; [exists k; exact Hr' |]. right. split; [exact H2 |].
          unfold stat_M. rewrite (stat_rc_pc _ _ _ _ _ _ Hr'), Hpc. reflexivity.
Qed.

Lemma stat_c_move l sg s fs fl s' :
        stat_C l sg s fs fl ->
        in_code s ->
        exec_eval_step_1 s s' ->
                _pc_addr s' <> _pc_addr s.
Proof.
        intros (k & Hr) _ H1 E. pose proof (stat_rc_le _ _ _ _ _ _ Hr) as Hk.
        pose proof (stat_rc_pc _ _ _ _ _ _ Hr) as Hpc.
        destruct (stat_step_1 l sg k s s' fs fl Hr H1) as [(k' & Hlt & Hr') | Hret].
        - pose proof (stat_rc_pc _ _ _ _ _ _ Hr') as Hpc'. rewrite Hpc, Hpc' in E.
          pose proof (f_equal stat_kof E) as E'.
          rewrite !stat_kof_pc in E'. lia.
        - destruct Hret as (Hout & _).
          rewrite E, Hpc, (stat_in_log _ (stat_pc_code k Hk)) in Hout. discriminate Hout.
Qed.

Lemma stat_c_abi l sg s fs fl :
        stat_C l sg s fs fl ->
                abi_stepcond l s.
Proof.
        intros (k & _ & (_ & H & _) & _). exact H.
Qed.

Definition contract_stat : contract Ostat :=
        {| C := stat_C ;
           M := stat_M ;
           c_entry := stat_c_entry ;
           c_in := stat_c_in ;
           c_lab := stat_c_lab ;
           c_file := stat_c_file ;
           c_enabled := stat_c_enabled ;
           c_reset := stat_c_reset ;
           c_step := stat_c_step ;
           c_move := stat_c_move ;
           c_abi := stat_c_abi |}.
