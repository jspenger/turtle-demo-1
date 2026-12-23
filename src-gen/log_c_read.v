(* SPDX-License-Identifier: NoAssertionLicense *)
(* GENERATED_BY_AI: CLAUDE_FABLE_5_2 OR OPUS_5_5 *)

(* The contract of tl_log_read. *)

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
Require Import turtle.gen.i_proof.
Require Import turtle.gen.j_proof.
Require Import turtle.gen.k_proof.
Require Import turtle.demo.log.conf_default.
Require Import turtle.demo.log.tl_log_impl.
Require Import turtle.demo.log.tl_log_spec.
Require Import turtle.demo.log.thm_def.
Require Import turtle.demo.log.gen.log_mem.
Require Import turtle.demo.log.gen.log_if.
Require Import turtle.demo.log.gen.log_base.
Require Import turtle.demo.log.gen.log_file.
Require Import turtle.demo.log.gen.ins_read_0.
Require Import turtle.demo.log.gen.ins_read_1.
Require Import turtle.demo.log.gen.ins_read_2.

Module T := rv64d_types.
Module L := turtle.demo.log.tl_log_spec_tla.
Module FT := turtle.demo.log.tl_file_spec_tla.
Module FG := turtle.demo.log.tl_file_spec.

#[local] Open Scope Z_scope.

(* ========================================================================== *)
(* Arithmetic                                                                 *)
(* ========================================================================== *)

(* The value of `lw`: the word, sign extended. *)
Definition read_sx (v : Z) : Z :=
        if v <? 2 ^ 31 then v else v - 2 ^ 32.

Lemma read_sx_lo v :
        v < 2 ^ 31 ->
                read_sx v = v.
Proof.
        intros H. unfold read_sx. destruct (Z.ltb_spec v (2 ^ 31)); [reflexivity | lia].
Qed.

Lemma read_sx_hi v :
        2 ^ 31 <= v ->
                read_sx v = v - 2 ^ 32.
Proof.
        intros H. unfold read_sx. destruct (Z.ltb_spec v (2 ^ 31)); [lia | reflexivity].
Qed.

Lemma read_sx_eq1 v :
        v = 1 ->
                read_sx v mod 2 ^ 64 = 1 mod 2 ^ 64.
Proof.
        intros ->. reflexivity.
Qed.

Lemma read_sx_ne1 v :
        0 <= v < 2 ^ 32 ->
        v <> 1 ->
                read_sx v mod 2 ^ 64 <> 1 mod 2 ^ 64.
Proof.
        intros H E. change (1 mod 2 ^ 64) with 1.
        destruct (Z_lt_le_dec v (2 ^ 31)) as [L1 | L1].
        - rewrite (read_sx_lo v L1). rewrite Z.mod_small by lia. exact E.
        - rewrite (read_sx_hi v L1).
          replace (v - 2 ^ 32) with ((v - 2 ^ 32 + 2 ^ 64) + (-1) * 2 ^ 64) by ring.
          rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. lia.
Qed.

Lemma read_mod_eq0 v :
        v = 0 ->
                v mod 2 ^ 64 = 0 mod 2 ^ 64.
Proof.
        intros ->. reflexivity.
Qed.

Lemma read_mod_ne0 v :
        0 <= v < 2 ^ 64 ->
        v <> 0 ->
                v mod 2 ^ 64 <> 0 mod 2 ^ 64.
Proof.
        intros H E. rewrite (Z.mod_small v) by lia. change (0 mod 2 ^ 64) with 0. exact E.
Qed.

Lemma read_land a :
        Z.land a (RING - 1) = a mod RING.
Proof.
        change (RING - 1) with (Z.ones 19). rewrite Z.land_ones by lia. reflexivity.
Qed.

Lemma read_ring_range o :
        524288 <= ring o < 1048576.
Proof.
        unfold ring, RING. pose proof (Z.mod_pos_bound o 524288 ltac:(lia)). lia.
Qed.

(* Within the ring, without a wrap. *)
Lemma read_ring_add o i :
        0 <= i ->
        o mod RING + i < RING ->
                ring o + i = ring (o + i).
Proof.
        intros H1 H2. unfold ring.
        assert (E : (o + i) mod RING = o mod RING + i).
        { unfold RING in *. pose proof (Z.mod_pos_bound o 524288 ltac:(lia)).
          rewrite Z.add_mod by lia. rewrite (Z.mod_small i) by lia. apply Z.mod_small. lia. }
        rewrite E. lia.
Qed.

(* ========================================================================== *)
(* Regs                                                                       *)
(* ========================================================================== *)

Lemma read_reg_signed rr s :
        reg rr (_state_regs_to_signed_z s rr) s
        /\ - 2 ^ 63 <= _state_regs_to_signed_z s rr < 2 ^ 63.
Proof.
        pose proof (definitions.bv_signed_in_range 64
                (T.register_lookup (T.R_bitvector_64 rr) (st_regs s)) ltac:(discriminate)) as H.
        change (definitions.bv_half_modulus 64) with (2 ^ 63) in H.
        split; [| exact H].
        unfold reg, _state_regs_to_signed_z, st_regs_read, _regs_read.
        apply definitions.bv_eq_signed. rewrite definitions.Z_to_bv_signed.
        rewrite definitions.bv_swrap_small; [reflexivity |].
        change (definitions.bv_half_modulus 64) with (2 ^ 63). exact H.
Qed.

Lemma read_signed_of rr v s :
        reg rr v s ->
        - 2 ^ 63 <= v < 2 ^ 63 ->
                _state_regs_to_signed_z s rr = v.
Proof.
        unfold reg, _state_regs_to_signed_z, st_regs_read, _regs_read. intros H Hv. rewrite H.
        rewrite definitions.Z_to_bv_signed. apply definitions.bv_swrap_small.
        change (definitions.bv_half_modulus 64) with (2 ^ 63). lia.
Qed.

Lemma read_a0 v s :
        reg T.x10 v s ->
        0 <= v < 2 ^ 64 ->
                abi_arg0 s = v.
Proof.
        exact (reg_abi T.x10 v s).
Qed.

Lemma read_a1 v s :
        reg T.x11 v s ->
        0 <= v < 2 ^ 64 ->
                abi_arg1 s = v.
Proof.
        exact (reg_abi T.x11 v s).
Qed.

Lemma read_sa2 v s :
        reg T.x12 v s ->
        - 2 ^ 63 <= v < 2 ^ 63 ->
                abi_signed_arg2 s = v.
Proof.
        exact (read_signed_of T.x12 v s).
Qed.

Lemma read_sres0 v s :
        reg T.x10 v s ->
        - 2 ^ 63 <= v < 2 ^ 63 ->
                abi_signed_res0 s = v.
Proof.
        exact (read_signed_of T.x10 v s).
Qed.

Lemma read_ranges l :
        0 <= abi_arg0 l < 2 ^ 64
        /\ 0 <= abi_arg1 l < 2 ^ 64
        /\ - 2 ^ 63 <= abi_signed_arg2 l < 2 ^ 63
        /\ 0 <= abi_ra l < 2 ^ 64.
Proof.
        split; [exact (abi_range T.x10 l) |].
        split; [exact (abi_range T.x11 l) |].
        split; [exact (proj2 (read_reg_signed T.x12 l)) | exact (abi_range T.x1 l)].
Qed.

(* The clock. *)
Definition read_tk : list T.register :=
        T.R_bitvector_64 T.mcycle :: T.R_bitvector_64 T.mtime :: nil.

Lemma read_tk_trans a b c :
        only read_tk a b ->
        only read_tk b c ->
                only read_tk a c.
Proof.
        intros (H1 & H2) (H3 & H4). split; [congruence |].
        intros r Hr. rewrite (H4 r Hr). exact (H2 r Hr).
Qed.

Lemma read_tk_lab l s :
        only read_tk l s ->
                lab_eq l s.
Proof.
        intros H. pose proof (abi_stepcond_only read_tk l s eq_refl H) as Ha.
        split; [exact Ha |]. split; [exact (abi_stepcond_sym _ _ Ha) |].
        split; [exact (proj1 H) |].
        unfold abi_ra, abi_arg0, abi_arg1, abi_a0, abi_a1, abi_signed_arg2, abi_signed_a2,
                _state_regs_to_z, _state_regs_to_signed_z, st_regs_read, _regs_read.
        rewrite !(proj2 H) by reflexivity. repeat split.
Qed.

Lemma read_args_tk l s :
        only read_tk l s ->
                reg T.x10 (abi_arg0 l) s
                /\ reg T.x11 (abi_arg1 l) s
                /\ reg T.x12 (abi_signed_arg2 l) s.
Proof.
        intros H. split; [| split].
        - exact (reg_only _ _ _ _ _ H (abi_reg T.x10 l) eq_refl).
        - exact (reg_only _ _ _ _ _ H (abi_reg T.x11 l) eq_refl).
        - exact (reg_only _ _ _ _ _ H (proj1 (read_reg_signed T.x12 l)) eq_refl).
Qed.

(* ========================================================================== *)
(* Memory and code                                                            *)
(* ========================================================================== *)

Lemma read_w_range l off :
        0 <= w l off < 2 ^ 32.
Proof.
        exact (mw_range _ _).
Qed.

(* A word of the data of tl_log, read: as at the label. *)
Lemma read_ld l s a off :
        a = TL + off ->
        st_mem s = st_mem l ->
                _mem_read (st_mem s) (definitions.Z_to_bv 64 a) 4 = definitions.Z_to_bv 32 (w l off).
Proof.
        intros -> Hm. apply mem_read_of_mw. rewrite Hm. reflexivity.
Qed.

Lemma read_code_ok l s :
        E_precond e_static l ->
        st_mem s = st_mem l ->
                code_ok s.
Proof.
        intros He Hm.
        destruct He as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & C0 & C1 & C2 & C3 & C4 & C5).
        split; [exact (exec_init_src_1_mem _ _ l s Hm C0) |].
        split; [exact (exec_init_src_1_mem _ _ l s Hm C1) |].
        split; [exact (exec_init_src_1_mem _ _ l s Hm C2) |].
        split; [exact (exec_init_src_1_mem _ _ l s Hm C3) |].
        split; [exact (exec_init_src_1_mem _ _ l s Hm C4) |].
        exact (exec_init_src_1_mem _ _ l s Hm C5).
Qed.

(* The words of `tl_log_read_sec e_static`. *)
Lemma read_words s :
        code_ok s ->
                mem_word 0x11800 1049271 s
                /\ mem_word 0x11804 164499 s
                /\ mem_word 0x11808 172803 s
                /\ mem_word 0x1180c 1049491 s
                /\ mem_word 0x11810 74650723 s
                /\ mem_word 0x11814 67469923 s
                /\ mem_word 0x11818 16950019 s
                /\ mem_word 0x1181c 40259171 s
                /\ mem_word 0x11820 21144323 s
                /\ mem_word 0x11824 40262243 s
                /\ mem_word 0x11828 1086522163 s
                /\ mem_word 0x1182c 11760739 s
                /\ mem_word 0x11830 198035 s
                /\ mem_word 0x11834 527927 s
                /\ mem_word 0x11838 4294837139 s
                /\ mem_word 0x1183c 7762739 s
                /\ mem_word 0x11840 1080951731 s
                /\ mem_word 0x11844 11793507 s
                /\ mem_word 0x11848 230803 s
                /\ mem_word 0x1184c 7210547 s
                /\ mem_word 0x11850 82615 s
                /\ mem_word 0x11854 268599399 s
                /\ mem_word 0x11858 4293920019 s
                /\ mem_word 0x1185c 32871 s.
Proof.
        intros (_ & _ & H & _).
        let v := eval vm_compute in (tl_log_read_sec e_static) in
        change (tl_log_read_sec e_static) with v in H.
        cbn [exec_init_src_1 _init_s_text] in H.
        repeat match goal with H : _ /\ _ |- _ => destruct H end.
        repeat match goal with H : st_mem_read _ _ 4 = _instr_to_bv _ |- _ => instr_word H end.
        repeat match goal with |- _ /\ _ => split end; assumption.
Qed.

Lemma read_sizes :
        _section_size (tl_log_setup_sec e_static) = 220
        /\ _section_size (tl_log_append_sec e_static) = 260
        /\ _section_size (tl_log_read_sec e_static) = 96
        /\ _section_size (tl_log_truncate_prefix_sec e_static) = 56
        /\ _section_size (tl_log_flush_sec e_static) = 232
        /\ _section_size (tl_log_stat_sec e_static) = 84.
Proof.
        vm_compute. repeat split.
Qed.

(* ========================================================================== *)
(* The data of tl_log and the spec                                            *)
(* ========================================================================== *)

Lemma read_GT l fs fl sg :
        G l fs fl sg ->
        w l 0 = 1 ->
                L.st_setup sg = Some true
                /\ w l 16 = L.st_dur_lo sg
                /\ w l 20 = L.st_dur_hi sg
                /\ fs = Some true
                /\ fring fl sg (L.st_dur_lo sg) (L.st_dur_hi sg)
                /\ sbnd sg.
Proof.
        unfold G. intros (Hb & H) H0. destruct (L.st_setup sg) as [[|] |].
        - destruct H as (_ & _ & _ & _ & H16 & H20 & Hfs & _ & Hf & _).
          exact (conj eq_refl (conj H16 (conj H20 (conj Hfs (conj Hf Hb))))).
        - destruct H as (H1 & _). lia.
        - destruct H as (H1 & _). lia.
Qed.

Lemma read_sbnd sg :
        sbnd sg ->
                0 <= L.st_dur_lo sg
                /\ L.st_dur_lo sg <= L.st_dur_hi sg
                /\ L.st_dur_hi sg <= L.log_nxt sg
                /\ L.log_nxt sg < 2 ^ 30.
Proof.
        intros (B0 & B1 & B2 & B3 & B4 & B5). lia.
Qed.

(* `G` reads the fields of the spec, not its operation. *)
Lemma read_G_fields s fs fl sg sg' :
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

Lemma read_hid_eqs sg :
        L.st_setup (hid Oread sg) = L.st_setup sg
        /\ L.st_dur_lo (hid Oread sg) = L.st_dur_lo sg
        /\ L.st_dur_hi (hid Oread sg) = L.st_dur_hi sg
        /\ L.log_nxt (hid Oread sg) = L.log_nxt sg
        /\ L.st_log (hid Oread sg) = L.st_log sg.
Proof.
        exact (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))).
Qed.

(* The preconditions of a read at the label. *)
Lemma read_pre l :
        _pc_addr l = 0x11800 ->
        E_precond e_static l ->
                addr_not_in_tl_log e_static (abi_arg0 l) (abi_arg1 l)
                /\ abi_arg0 l + abi_arg1 l <= 2 ^ 64.
Proof.
        intros H0 (_ & _ & _ & _ & _ & P5 & _ & _ & P8 & _).
        split; [apply P5 | apply P8]; exact H0.
Qed.

Lemma read_precond l s :
        abi_precond l ->
        abi_stepcond l s ->
                abi_precond s.
Proof.
        intros Hp ((H2 & _) & _).
        unfold abi_precond, abi_sp, _state_regs_to_z in *.
        unfold _state_regs_to_bv in H2. rewrite <- H2. exact Hp.
Qed.

(* The data of tl_log is not in the buffer. *)
Lemma read_tl_same l s s' c :
        addr_not_in_tl_log e_static (abi_arg0 l) (abi_arg1 l) ->
        c <= abi_arg1 l ->
        st_mem s = st_mem l ->
        (forall a, (definitions.bv_unsigned a < abi_arg0 l
                    \/ abi_arg0 l + c <= definitions.bv_unsigned a) ->
                st_mem s' a = st_mem s a) ->
                tl_same l s'.
Proof.
        intros Hn Hc Hm Hf a Ha. unfold mb.
        rewrite Hf; [rewrite Hm; reflexivity |].
        assert (Hr : TL <= a < TL + 48).
        { unfold in_tl in Ha. apply andb_true_iff in Ha. destruct Ha as (H1 & H2).
          apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia. }
        rewrite definitions.Z_to_bv_small;
                [| unfold definitions.bv_modulus; change (2 ^ Z.of_N 64) with (2 ^ 64); unfold TL in Hr; lia].
        destruct (Z_lt_le_dec a (abi_arg0 l)) as [E | E]; [left; exact E | right].
        destruct (Z_lt_le_dec a (abi_arg0 l + c)) as [E' | E']; [| exact E'].
        exfalso. apply (Hn a); [lia |]. apply (proj2 (data_sec_in_tl a)). exact Ha.
Qed.

(* ========================================================================== *)
(* What holds in every state of a call                                        *)
(* ========================================================================== *)

(* The facts of the label `l`: fixed during the call. *)
Definition read_fix (l : state) (sg : L.state) (fs : option bool) (fl : FT.log) : Prop :=
        _pc_addr l = 0x11800
        /\ E_precond e_static l
        /\ G l fs fl sg.

(* The conf, the memory, the kept regs, the return address. *)
Definition read_base (l s : state) : Prop :=
        conf_default s
        /\ st_mem s = st_mem l
        /\ abi_stepcond l s
        /\ abi_ra s = abi_ra l.

Lemma read_base_only rl l s s' :
        only rl s s' ->
        read_base l s ->
        forallb (fun r => negb (reg_in rl r)) (abi_keep_regs ++ preserve_conf_regs) = true ->
        reg_in rl (T.R_bitvector_64 T.x1) = false ->
                read_base l s'.
Proof.
        intros Ho (H1 & H2 & H3 & H4) Hf Hr.
        pose proof (abi_stepcond_only rl s s' Hf Ho) as Ha.
        split; [exact (conf_keep s s' (proj2 Ha) H1) |].
        split; [rewrite (proj1 Ho); exact H2 |].
        split; [exact (abi_stepcond_trans _ _ _ H3 Ha) |].
        exact (eq_trans (abi_only rl T.x1 s s' Ho Hr) H4).
Qed.

Lemma read_base_elp rl l s s' :
        only rl s s' ->
        read_base l s ->
        forallb (fun r => negb (reg_in rl r)) (abi_keep_regs ++ preserve_conf_regs_elp) = true ->
        reg_in rl (T.R_bitvector_64 T.x1) = false ->
        T.register_lookup (T.R_bitvector_1 T.elp) (st_regs s') = Values.mword_of_int 0 ->
                read_base l s'.
Proof.
        intros Ho (H1 & H2 & H3 & H4) Hf Hr He.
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
        split; [rewrite (proj1 Ho); exact H2 |].
        split; [exact (abi_stepcond_trans _ _ _ H3 Ha) |].
        exact (eq_trans (abi_only rl T.x1 s s' Ho Hr) H4).
Qed.

(* ========================================================================== *)
(* The points of a call                                                       *)
(* ========================================================================== *)

(* The point `k`: the instruction `k`, or 24, the label of tl_file_pread. *)
Definition read_pc (k : nat) : Z :=
        match k with
                | 0%nat => 0x11800
                | 1%nat => 0x11804
                | 2%nat => 0x11808
                | 3%nat => 0x1180c
                | 4%nat => 0x11810
                | 5%nat => 0x11814
                | 6%nat => 0x11818
                | 7%nat => 0x1181c
                | 8%nat => 0x11820
                | 9%nat => 0x11824
                | 10%nat => 0x11828
                | 11%nat => 0x1182c
                | 12%nat => 0x11830
                | 13%nat => 0x11834
                | 14%nat => 0x11838
                | 15%nat => 0x1183c
                | 16%nat => 0x11840
                | 17%nat => 0x11844
                | 18%nat => 0x11848
                | 19%nat => 0x1184c
                | 20%nat => 0x11850
                | 21%nat => 0x11854
                | 22%nat => 0x11858
                | 23%nat => 0x1185c
                | _ => 0x14100
                end.

Definition read_kof (p : Z) : nat :=
        if Z.eqb p 0x14100 then 24%nat else Z.to_nat ((p - 0x11800) / 4).

Lemma read_kof_pc k :
        (k <= 24)%nat ->
                read_kof (read_pc k) = k.
Proof.
        intros H. do 25 (destruct k as [| k]; [reflexivity |]). lia.
Qed.

Lemma read_pc_range k :
        0 <= read_pc k < 2 ^ 64.
Proof.
        do 24 (destruct k as [| k]; [cbn [read_pc]; lia |]). cbn [read_pc]. lia.
Qed.

Lemma read_pc_code k :
        (k < 24)%nat ->
                0x11800 <= read_pc k < 0x11860.
Proof.
        intros H. do 24 (destruct k as [| k]; [cbn [read_pc]; lia |]). lia.
Qed.

(* The status is 1, the count not 0, the offset in the durable part. *)
Definition read_ok (l : state) (sg : L.state) : Prop :=
        w l 0 = 1
        /\ abi_arg1 l <> 0
        /\ L.st_dur_lo sg <= abi_signed_arg2 l < L.st_dur_hi sg.

(* The count, clamped to the durable part, then to the end of the ring. *)
Definition read_c1 (l : state) (sg : L.state) : Z :=
        Z.min (abi_arg1 l) (L.st_dur_hi sg - abi_signed_arg2 l).

Definition read_c2 (l : state) (sg : L.state) : Z :=
        Z.min (read_c1 l sg) (RING - abi_signed_arg2 l mod RING).

Lemma read_cb l sg :
        read_ok l sg ->
        sbnd sg ->
                0 < read_c1 l sg <= abi_arg1 l
                /\ read_c1 l sg <= L.st_dur_hi sg - abi_signed_arg2 l
                /\ 0 < read_c2 l sg <= read_c1 l sg
                /\ read_c2 l sg <= RING - abi_signed_arg2 l mod RING.
Proof.
        intros (E1 & EN & EO) Hb. pose proof (read_sbnd sg Hb) as Hbd.
        pose proof (read_ranges l) as (_ & RN & _).
        pose proof (Z.mod_pos_bound (abi_signed_arg2 l) RING ltac:(unfold RING; lia)) as Hm.
        unfold read_c2, read_c1. lia.
Qed.

(* The regs at the point `k`. *)
Definition read_pt (l : state) (sg : L.state) (k : nat) (s : state) : Prop :=
        match k with
                | 0%nat => only read_tk l s
                | 1%nat =>
                        reg T.x5 0x100000 s
                        /\ reg T.x10 (abi_arg0 l) s
                        /\ reg T.x11 (abi_arg1 l) s
                        /\ reg T.x12 (abi_signed_arg2 l) s
                | 2%nat =>
                        reg T.x5 0x100000 s
                        /\ reg T.x10 (abi_arg0 l) s
                        /\ reg T.x11 (abi_arg1 l) s
                        /\ reg T.x12 (abi_signed_arg2 l) s
                | 3%nat =>
                        reg T.x5 0x100000 s
                        /\ reg T.x6 (read_sx (w l 0)) s
                        /\ reg T.x10 (abi_arg0 l) s
                        /\ reg T.x11 (abi_arg1 l) s
                        /\ reg T.x12 (abi_signed_arg2 l) s
                | 4%nat =>
                        reg T.x5 0x100000 s
                        /\ reg T.x6 (read_sx (w l 0)) s
                        /\ reg T.x7 1 s
                        /\ reg T.x10 (abi_arg0 l) s
                        /\ reg T.x11 (abi_arg1 l) s
                        /\ reg T.x12 (abi_signed_arg2 l) s
                | 5%nat =>
                        reg T.x5 0x100000 s
                        /\ w l 0 = 1
                        /\ reg T.x10 (abi_arg0 l) s
                        /\ reg T.x11 (abi_arg1 l) s
                        /\ reg T.x12 (abi_signed_arg2 l) s
                | 6%nat =>
                        reg T.x5 0x100000 s
                        /\ w l 0 = 1
                        /\ abi_arg1 l <> 0
                        /\ reg T.x10 (abi_arg0 l) s
                        /\ reg T.x11 (abi_arg1 l) s
                        /\ reg T.x12 (abi_signed_arg2 l) s
                | 7%nat =>
                        reg T.x5 0x100000 s
                        /\ w l 0 = 1
                        /\ abi_arg1 l <> 0
                        /\ reg T.x6 (L.st_dur_lo sg) s
                        /\ reg T.x10 (abi_arg0 l) s
                        /\ reg T.x11 (abi_arg1 l) s
                        /\ reg T.x12 (abi_signed_arg2 l) s
                | 8%nat =>
                        reg T.x5 0x100000 s
                        /\ w l 0 = 1
                        /\ abi_arg1 l <> 0
                        /\ L.st_dur_lo sg <= abi_signed_arg2 l
                        /\ reg T.x10 (abi_arg0 l) s
                        /\ reg T.x11 (abi_arg1 l) s
                        /\ reg T.x12 (abi_signed_arg2 l) s
                | 9%nat =>
                        reg T.x5 0x100000 s
                        /\ w l 0 = 1
                        /\ abi_arg1 l <> 0
                        /\ L.st_dur_lo sg <= abi_signed_arg2 l
                        /\ reg T.x6 (L.st_dur_hi sg) s
                        /\ reg T.x10 (abi_arg0 l) s
                        /\ reg T.x11 (abi_arg1 l) s
                        /\ reg T.x12 (abi_signed_arg2 l) s
                | 10%nat =>
                        read_ok l sg
                        /\ reg T.x6 (L.st_dur_hi sg) s
                        /\ reg T.x10 (abi_arg0 l) s
                        /\ reg T.x11 (abi_arg1 l) s
                        /\ reg T.x12 (abi_signed_arg2 l) s
                | 11%nat =>
                        read_ok l sg
                        /\ reg T.x6 (L.st_dur_hi sg - abi_signed_arg2 l) s
                        /\ reg T.x10 (abi_arg0 l) s
                        /\ reg T.x11 (abi_arg1 l) s
                        /\ reg T.x12 (abi_signed_arg2 l) s
                | 12%nat =>
                        read_ok l sg
                        /\ reg T.x6 (L.st_dur_hi sg - abi_signed_arg2 l) s
                        /\ L.st_dur_hi sg - abi_signed_arg2 l < abi_arg1 l
                        /\ reg T.x10 (abi_arg0 l) s
                        /\ reg T.x11 (abi_arg1 l) s
                        /\ reg T.x12 (abi_signed_arg2 l) s
                | 13%nat =>
                        read_ok l sg
                        /\ reg T.x10 (abi_arg0 l) s
                        /\ reg T.x11 (read_c1 l sg) s
                        /\ reg T.x12 (abi_signed_arg2 l) s
                | 14%nat =>
                        read_ok l sg
                        /\ reg T.x28 RING s
                        /\ reg T.x10 (abi_arg0 l) s
                        /\ reg T.x11 (read_c1 l sg) s
                        /\ reg T.x12 (abi_signed_arg2 l) s
                | 15%nat =>
                        read_ok l sg
                        /\ reg T.x28 RING s
                        /\ reg T.x7 (RING - 1) s
                        /\ reg T.x10 (abi_arg0 l) s
                        /\ reg T.x11 (read_c1 l sg) s
                        /\ reg T.x12 (abi_signed_arg2 l) s
                | 16%nat =>
                        read_ok l sg
                        /\ reg T.x28 RING s
                        /\ reg T.x6 (abi_signed_arg2 l mod RING) s
                        /\ reg T.x10 (abi_arg0 l) s
                        /\ reg T.x11 (read_c1 l sg) s
                | 17%nat =>
                        read_ok l sg
                        /\ reg T.x28 RING s
                        /\ reg T.x6 (abi_signed_arg2 l mod RING) s
                        /\ reg T.x7 (RING - abi_signed_arg2 l mod RING) s
                        /\ reg T.x10 (abi_arg0 l) s
                        /\ reg T.x11 (read_c1 l sg) s
                | 18%nat =>
                        read_ok l sg
                        /\ reg T.x28 RING s
                        /\ reg T.x6 (abi_signed_arg2 l mod RING) s
                        /\ reg T.x7 (RING - abi_signed_arg2 l mod RING) s
                        /\ RING - abi_signed_arg2 l mod RING < read_c1 l sg
                        /\ reg T.x10 (abi_arg0 l) s
                | 19%nat =>
                        read_ok l sg
                        /\ reg T.x28 RING s
                        /\ reg T.x6 (abi_signed_arg2 l mod RING) s
                        /\ reg T.x10 (abi_arg0 l) s
                        /\ reg T.x11 (read_c2 l sg) s
                | 20%nat =>
                        read_ok l sg
                        /\ reg T.x12 (ring (abi_signed_arg2 l)) s
                        /\ reg T.x10 (abi_arg0 l) s
                        /\ reg T.x11 (read_c2 l sg) s
                | 21%nat =>
                        read_ok l sg
                        /\ reg T.x5 0x14000 s
                        /\ reg T.x12 (ring (abi_signed_arg2 l)) s
                        /\ reg T.x10 (abi_arg0 l) s
                        /\ reg T.x11 (read_c2 l sg) s
                | 22%nat => True
                | 23%nat => reg T.x10 (-1) s
                | 24%nat =>
                        read_ok l sg
                        /\ reg T.x12 (ring (abi_signed_arg2 l)) s
                        /\ reg T.x10 (abi_arg0 l) s
                        /\ reg T.x11 (read_c2 l sg) s
                | _ => False
                end.

Definition read_rc (l : state) (sg : L.state) (k : nat) (s : state) (fs : option bool) (fl : FT.log) : Prop :=
        read_fix l sg fs fl
        /\ read_base l s
        /\ reg T.PC (read_pc k) s
        /\ read_pt l sg k s.

Lemma read_rc_le l sg k s fs fl :
        read_rc l sg k s fs fl ->
                (k <= 24)%nat.
Proof.
        intros (_ & _ & _ & Hp).
        do 25 (destruct k as [| k]; [lia |]).
        cbn [read_pt] in Hp. destruct Hp.
Qed.

Lemma read_rc_pc l sg k s fs fl :
        read_rc l sg k s fs fl ->
                _pc_addr s = read_pc k.
Proof.
        intros (_ & _ & Hpc & _). exact (reg_pc _ _ Hpc (read_pc_range k)).
Qed.

(* ========================================================================== *)
(* Where the points are                                                       *)
(* ========================================================================== *)

Lemma read_in_log k :
        (k <= 24)%nat ->
                addr_in_log_sec e_static (read_pc k) = true.
Proof.
        intros H. do 25 (destruct k as [| k]; [vm_compute; reflexivity |]). lia.
Qed.

Lemma read_fop k s :
        (k <= 24)%nat ->
        _pc_addr s = read_pc k ->
                fop_at s = if Nat.eqb k 24 then Some Fpread else None.
Proof.
        intros Hk H. unfold fop_at. rewrite H.
        do 25 (destruct k as [| k]; [reflexivity |]). lia.
Qed.

Lemma read_in_sec k s :
        (k < 24)%nat ->
        _pc_addr s = read_pc k ->
                in_sec Oread s.
Proof.
        intros Hk H. pose proof read_sizes as (_ & _ & S2 & _).
        pose proof (read_pc_code k Hk) as R.
        unfold in_sec. cbn [op_addr sec_of]. rewrite H, S2. lia.
Qed.

Lemma read_not_code s :
        _pc_addr s = 0x14100 ->
                ~ in_code s.
Proof.
        intros H (x & Hx). pose proof read_sizes as (S0 & S1 & S2 & S3 & S4 & S5).
        unfold in_sec in Hx. rewrite H in Hx.
        destruct x; cbn [op_addr sec_of] in Hx; lia.
Qed.

Lemma read_pc_int k s :
        (0 < k <= 24)%nat ->
        _pc_addr s = read_pc k ->
                pc_internal e_static s = true.
Proof.
        intros Hk H. unfold pc_internal, at_label. rewrite H.
        destruct k as [| k]; [lia |].
        do 24 (destruct k as [| k]; [vm_compute; reflexivity |]).
        lia.
Qed.

(* ========================================================================== *)
(* The returns                                                                *)
(* ========================================================================== *)

Lemma read_ret_op_of sg l s' :
        L.log_op_read (hid Oread sg) (abi_arg1 l) (abi_signed_arg2 l) (abi_signed_res0 s')
                (_mem_bytes (zt s') (abi_arg0 l) (abi_signed_res0 s')) ->
                ret_op Oread sg (zt l) (zr Oread l s') (ret_state Oread sg l s').
Proof.
        intros H. exact H.
Qed.

Lemma read_nth_map (f : nat -> Z) n i :
        (i < n)%nat ->
                nth i (map f (seq 0 n)) 0 = f i.
Proof.
        intros H. rewrite (nth_indep _ 0 (f 0%nat)) by (rewrite length_map, length_seq; exact H).
        rewrite map_nth, seq_nth by exact H. reflexivity.
Qed.

(* The bytes of the ring read by pread are those of the log. *)
Lemma read_count_map fl sg o r :
        0 <= r ->
        (forall i, 0 <= i < r -> fbyte fl (ring o + i) = lbyte sg (o + i)) ->
                FT.log_find_count fl (ring o) r
                        = map (fun i => lbyte sg (o + Z.of_nat i)) (seq 0 (Z.to_nat r)).
Proof.
        intros H0 H. apply (nth_ext _ _ 0 0).
        - rewrite find_count_length, length_map, length_seq. reflexivity.
        - intros i Hi. rewrite find_count_length in Hi.
          rewrite (find_count_nth fl (ring o) r i H0 Hi).
          rewrite (read_nth_map _ _ _ Hi).
          apply H. lia.
Qed.

(* The return of an error: `a0 = -1`, the memory unchanged. *)
Lemma read_ret_err l sg s s' fs fl :
        read_rc l sg 23 s fs fl ->
        only (step_regs_elp (T.R_bitvector_64 T.PC)) s s' ->
        T.register_lookup (T.R_bitvector_1 T.elp) (st_regs s') = Values.mword_of_int 0 ->
        reg T.PC (abi_ra l) s' ->
                RET Oread l sg s s' fs fl.
Proof.
        intros ((H0 & He & HG) & Hb & _ & Hp) Hl Hel Hpc'.
        cbn [read_pt] in Hp.
        pose proof (read_base_elp _ _ _ _ Hl Hb eq_refl eq_refl Hel) as (_ & Hm' & Ha' & _).
        pose proof (reg_only _ _ _ _ _ Hl Hp eq_refl) as X10.
        apply ret_intro.
        - exact H0.
        - exact He.
        - exact Ha'.
        - intros a _ _. rewrite Hm'. reflexivity.
        - exact (reg_pc _ _ Hpc' (abi_range T.x1 l)).
        - apply read_ret_op_of. right. exact (read_sres0 _ _ X10 ltac:(lia)).
        - apply (read_G_fields s' fs fl sg); [| reflexivity ..].
          exact (G_tl l s' fs fl sg HG (tl_same_mem l s' Hm')).
Qed.

(* The return of tl_file_pread, called with the clamped count. *)
Lemma read_ret_pread l sg s s' fs fl fs' fl' :
        read_rc l sg 24 s fs fl ->
        fret Fpread s fs fl s' fs' fl' ->
                RET Oread l sg s s' fs' fl'.
Proof.
        intros ((H0 & He & HG) & (Hc & Hm & Ha & Hra) & _ & Hp) Hf.
        cbn [read_pt] in Hp. destruct Hp as (Hok & X12 & X10 & X11).
        pose proof Hok as (E1 & EN & EO).
        destruct (read_GT l fs fl sg HG E1) as (ST & _ & _ & _ & Hring & Hsb).
        pose proof (read_sbnd sg Hsb) as Hbd.
        destruct (read_pre l H0 He) as (Hnot & Hsum).
        pose proof (read_ranges l) as (RA0 & RN & RO & RRA).
        pose proof (read_cb l sg Hok Hsb) as (C1 & C1h & C2 & C2r).
        pose proof (read_ring_range (abi_signed_arg2 l)) as Rr.
        assert (HA0 : abi_arg0 s = abi_arg0 l) by exact (read_a0 _ s X10 RA0).
        assert (HC2 : abi_arg1 s = read_c2 l sg) by exact (read_a1 _ s X11 ltac:(lia)).
        assert (HO2 : abi_signed_arg2 s = ring (abi_signed_arg2 l)) by exact (read_sa2 _ s X12 ltac:(lia)).
        cbn [fret] in Hf. destruct Hf as (Ha' & Hfr & Hret & Hpr & -> & ->).
        rewrite HA0, HC2 in Hfr. rewrite HA0, HC2, HO2 in Hpr.
        assert (Hts : tl_same l s') by exact (read_tl_same l s s' (read_c2 l sg) Hnot ltac:(lia) Hm Hfr).
        apply ret_intro.
        - exact H0.
        - exact He.
        - exact (abi_stepcond_trans _ _ _ Ha Ha').
        - intros a Hx _. rewrite Hfr; [rewrite Hm; reflexivity |]. lia.
        - rewrite <- Hra. exact Hret.
        - apply read_ret_op_of.
          destruct Hpr as [(Hr1 & _ & Hcl) | Hr]; [left | right; exact Hr].
          destruct (read_hid_eqs sg) as (Q1 & Q2 & Q3 & Q4 & Q5).
          rewrite Q1, Q2, Q3, Q4, Q5.
          split; [exact ST |]. split; [exact EO |]. split; [lia |]. split; [lia |].
          assert (Hz : _mem_bytes (zt s') (abi_arg0 l) (abi_signed_res0 s')
                        = _mem_bytes s' (abi_arg0 l) (abi_signed_res0 s')).
          { apply mem_bytes_zt; [lia | lia |]. intros a Ha2. apply Hnot. lia. }
          rewrite Hz. rewrite (lbyte_read sg (abi_signed_arg2 l) (abi_signed_res0 s')) by lia.
          change (_mem_bytes s' (abi_arg0 l) (abi_signed_res0 s'))
                  with (FG._mem_bytes s' (abi_arg0 l) (abi_signed_res0 s')).
          assert (Hcl' : forall o', ring (abi_signed_arg2 l) <= o' < ring (abi_signed_arg2 l) + abi_signed_res0 s' ->
                        FT.le_status (FT.log_find fl o') = FT.les_clean).
          { intros o' Ho'.
            replace o' with (ring (abi_signed_arg2 l) + (o' - ring (abi_signed_arg2 l))) by lia.
            rewrite read_ring_add by lia.
            exact (proj1 (Hring (abi_signed_arg2 l + (o' - ring (abi_signed_arg2 l))) ltac:(lia))). }
          rewrite (Hcl Hcl').
          apply read_count_map; [lia |].
          intros i Hi. rewrite read_ring_add by lia. exact (proj2 (Hring (abi_signed_arg2 l + i) ltac:(lia))).
        - apply (read_G_fields s' fs fl sg); [| reflexivity ..].
          exact (G_tl l s' fs fl sg HG Hts).
Qed.

(* ========================================================================== *)
(* One instruction of a call                                                  *)
(* ========================================================================== *)

(* The rest of a step to the point of the goal, from the facts at
        hand. *)
Ltac read_go Hl :=
        split; [assumption |];
        split; [assumption |];
        split; [assumption |];
        cbn [read_pt]; regs_after Hl.

Lemma read_step l sg k s fs fl :
        read_rc l sg k s fs fl ->
        (k < 24)%nat ->
                forall n b, exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ ((exists k', (k < k')%nat /\ read_rc l sg k' s' fs fl)
                    \/ RET Oread l sg s s' fs fl).
Proof.
        intros Hr Hk n b. pose proof Hr as (Hx & Hb & Hpc & Hp).
        pose proof Hx as (H0 & He & HG).
        pose proof Hb as (Hc & Hm & Ha & Hra).
        pose proof (read_words s (read_code_ok l s He Hm)) as
                (M0 & M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8 & M9 & M10 & M11 &
                 M12 & M13 & M14 & M15 & M16 & M17 & M18 & M19 & M20 & M21 & M22 & M23).
        pose proof (read_ranges l) as (RA0 & RN & RO & RRA).
        destruct k as [| k].
        { (* read + 0: lui t0 *)
          cbn [read_pc read_pt] in Hpc, Hp.
          destruct (read_args_tk l s Hp) as (X10 & X11 & X12).
          destruct (read_0 n b s Hc Hpc M0) as (s' & Ho & Hl & Hpc' & X5').
          pose proof (read_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
          exists s'. split; [exact Ho |]. left. exists 1%nat. split; [lia |]. read_go Hl. }
        destruct k as [| k].
        { (* read + 4: addi t0, t0, 0 *)
          cbn [read_pc read_pt] in Hpc, Hp. destruct Hp as (X5 & X10 & X11 & X12).
          destruct (read_1 n b s _ Hc Hpc X5 M1) as (s' & Ho & Hl & Hpc' & X5').
          pose proof (read_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
          exists s'. split; [exact Ho |]. left. exists 2%nat. split; [lia |]. read_go Hl. }
        destruct k as [| k].
        { (* read + 8: lw t1, 0(t0) *)
          cbn [read_pc read_pt] in Hpc, Hp. destruct Hp as (X5 & X10 & X11 & X12).
          destruct (read_2 n b s (w l 0) Hc Hpc X5 (read_ld l s 0x100000 0 eq_refl Hm)
                  (read_w_range l 0) M2) as (s' & Ho & Hl & Hpc' & X6').
          change (reg T.x6 (read_sx (w l 0)) s') in X6'.
          pose proof (read_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
          exists s'. split; [exact Ho |]. left. exists 3%nat. split; [lia |]. read_go Hl. }
        destruct k as [| k].
        { (* read + 12: addi t2, zero, 1 *)
          cbn [read_pc read_pt] in Hpc, Hp. destruct Hp as (X5 & X6 & X10 & X11 & X12).
          destruct (read_3 n b s Hc Hpc M3) as (s' & Ho & Hl & Hpc' & X7').
          pose proof (read_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
          exists s'. split; [exact Ho |]. left. exists 4%nat. split; [lia |]. read_go Hl. }
        destruct k as [| k].
        { (* read + 16: bne t1, t2 *)
          cbn [read_pc read_pt] in Hpc, Hp. destruct Hp as (X5 & X6 & X7 & X10 & X11 & X12).
          destruct (Z.eq_dec (w l 0) 1) as [E | E].
          - destruct (read_4_n n b s _ _ Hc Hpc X6 X7 (read_sx_eq1 _ E) M4) as (s' & Ho & Hl & Hpc').
            pose proof (read_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
            exists s'. split; [exact Ho |]. left. exists 5%nat. split; [lia |]. read_go Hl.
          - destruct (read_4_t n b s _ _ Hc Hpc X6 X7 (read_sx_ne1 _ (read_w_range l 0) E) M4)
                    as (s' & Ho & Hl & Hpc').
            pose proof (read_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
            exists s'. split; [exact Ho |]. left. exists 22%nat. split; [lia |]. read_go Hl. }
        destruct k as [| k].
        { (* read + 20: beq a1, zero *)
          cbn [read_pc read_pt] in Hpc, Hp. destruct Hp as (X5 & E1 & X10 & X11 & X12).
          destruct (Z.eq_dec (abi_arg1 l) 0) as [E | E].
          - destruct (read_5_t n b s _ Hc Hpc X11 (read_mod_eq0 _ E) M5) as (s' & Ho & Hl & Hpc').
            pose proof (read_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
            exists s'. split; [exact Ho |]. left. exists 22%nat. split; [lia |]. read_go Hl.
          - destruct (read_5_n n b s _ Hc Hpc X11 (read_mod_ne0 _ RN E) M5) as (s' & Ho & Hl & Hpc').
            pose proof (read_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
            exists s'. split; [exact Ho |]. left. exists 6%nat. split; [lia |]. read_go Hl. }
        destruct k as [| k].
        { (* read + 24: lw t1, 16(t0) *)
          cbn [read_pc read_pt] in Hpc, Hp. destruct Hp as (X5 & E1 & EN & X10 & X11 & X12).
          destruct (read_GT l fs fl sg HG E1) as (ST & W16 & W20 & Hfs & Hring & Hsb).
          pose proof (read_sbnd sg Hsb) as Hbd.
          destruct (read_6 n b s (w l 16) Hc Hpc X5 (read_ld l s 0x100010 16 eq_refl Hm)
                  (read_w_range l 16) M6) as (s' & Ho & Hl & Hpc' & X6').
          change (reg T.x6 (read_sx (w l 16)) s') in X6'.
          rewrite W16, read_sx_lo in X6' by lia.
          pose proof (read_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
          exists s'. split; [exact Ho |]. left. exists 7%nat. split; [lia |]. read_go Hl. }
        destruct k as [| k].
        { (* read + 28: blt a2, t1 *)
          cbn [read_pc read_pt] in Hpc, Hp. destruct Hp as (X5 & E1 & EN & X6 & X10 & X11 & X12).
          destruct (read_GT l fs fl sg HG E1) as (ST & W16 & W20 & Hfs & Hring & Hsb).
          pose proof (read_sbnd sg Hsb) as Hbd.
          destruct (Z_lt_le_dec (abi_signed_arg2 l) (L.st_dur_lo sg)) as [E | E].
          - destruct (read_7_t n b s _ _ Hc Hpc X12 RO X6 ltac:(lia) E M7) as (s' & Ho & Hl & Hpc').
            pose proof (read_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
            exists s'. split; [exact Ho |]. left. exists 22%nat. split; [lia |]. read_go Hl.
          - destruct (read_7_n n b s _ _ Hc Hpc X12 RO X6 ltac:(lia) E M7) as (s' & Ho & Hl & Hpc').
            pose proof (read_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
            exists s'. split; [exact Ho |]. left. exists 8%nat. split; [lia |]. read_go Hl. }
        destruct k as [| k].
        { (* read + 32: lw t1, 20(t0) *)
          cbn [read_pc read_pt] in Hpc, Hp. destruct Hp as (X5 & E1 & EN & EL & X10 & X11 & X12).
          destruct (read_GT l fs fl sg HG E1) as (ST & W16 & W20 & Hfs & Hring & Hsb).
          pose proof (read_sbnd sg Hsb) as Hbd.
          destruct (read_8 n b s (w l 20) Hc Hpc X5 (read_ld l s 0x100014 20 eq_refl Hm)
                  (read_w_range l 20) M8) as (s' & Ho & Hl & Hpc' & X6').
          change (reg T.x6 (read_sx (w l 20)) s') in X6'.
          rewrite W20, read_sx_lo in X6' by lia.
          pose proof (read_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
          exists s'. split; [exact Ho |]. left. exists 9%nat. split; [lia |]. read_go Hl. }
        destruct k as [| k].
        { (* read + 36: bge a2, t1 *)
          cbn [read_pc read_pt] in Hpc, Hp. destruct Hp as (X5 & E1 & EN & EL & X6 & X10 & X11 & X12).
          destruct (read_GT l fs fl sg HG E1) as (ST & W16 & W20 & Hfs & Hring & Hsb).
          pose proof (read_sbnd sg Hsb) as Hbd.
          destruct (Z_lt_le_dec (abi_signed_arg2 l) (L.st_dur_hi sg)) as [E | E].
          - destruct (read_9_n n b s _ _ Hc Hpc X12 RO X6 ltac:(lia) E M9) as (s' & Ho & Hl & Hpc').
            pose proof (read_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
            assert (Hok : read_ok l sg) by (split; [exact E1 | split; [exact EN | lia]]).
            exists s'. split; [exact Ho |]. left. exists 10%nat. split; [lia |]. read_go Hl.
          - destruct (read_9_t n b s _ _ Hc Hpc X12 RO X6 ltac:(lia) E M9) as (s' & Ho & Hl & Hpc').
            pose proof (read_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
            exists s'. split; [exact Ho |]. left. exists 22%nat. split; [lia |]. read_go Hl. }
        destruct k as [| k].
        { (* read + 40: sub t1, t1, a2 *)
          cbn [read_pc read_pt] in Hpc, Hp. destruct Hp as (Hok & X6 & X10 & X11 & X12).
          destruct (read_10 n b s _ _ Hc Hpc X6 X12 M10) as (s' & Ho & Hl & Hpc' & X6').
          pose proof (read_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
          exists s'. split; [exact Ho |]. left. exists 11%nat. split; [lia |]. read_go Hl. }
        destruct k as [| k].
        { (* read + 44: bgeu t1, a1 *)
          cbn [read_pc read_pt] in Hpc, Hp. destruct Hp as (Hok & X6 & X10 & X11 & X12).
          pose proof Hok as (E1 & EN & EO).
          destruct (read_GT l fs fl sg HG E1) as (ST & W16 & W20 & Hfs & Hring & Hsb).
          pose proof (read_sbnd sg Hsb) as Hbd.
          destruct (Z_lt_le_dec (L.st_dur_hi sg - abi_signed_arg2 l) (abi_arg1 l)) as [E | E].
          - destruct (read_11_n n b s _ _ Hc Hpc X6 ltac:(lia) X11 RN E M11) as (s' & Ho & Hl & Hpc').
            pose proof (read_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
            exists s'. split; [exact Ho |]. left. exists 12%nat. split; [lia |]. read_go Hl.
          - destruct (read_11_t n b s _ _ Hc Hpc X6 ltac:(lia) X11 RN E M11) as (s' & Ho & Hl & Hpc').
            pose proof (read_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
            assert (Ec : read_c1 l sg = abi_arg1 l) by (unfold read_c1; lia).
            exists s'. split; [exact Ho |]. left. exists 13%nat. split; [lia |].
            split; [assumption |]. split; [assumption |]. split; [assumption |].
            cbn [read_pt]. rewrite Ec. regs_after Hl. }
        destruct k as [| k].
        { (* read + 48: addi a1, t1, 0 *)
          cbn [read_pc read_pt] in Hpc, Hp. destruct Hp as (Hok & X6 & E & X10 & X11 & X12).
          destruct (read_12 n b s _ Hc Hpc X6 M12) as (s' & Ho & Hl & Hpc' & X11').
          pose proof (read_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
          assert (Ec : read_c1 l sg = L.st_dur_hi sg - abi_signed_arg2 l) by (unfold read_c1; lia).
          exists s'. split; [exact Ho |]. left. exists 13%nat. split; [lia |].
          split; [assumption |]. split; [assumption |]. split; [assumption |].
          cbn [read_pt]. rewrite Ec. regs_after Hl. }
        destruct k as [| k].
        { (* read + 52: lui t3, 128 *)
          cbn [read_pc read_pt] in Hpc, Hp. destruct Hp as (Hok & X10 & X11 & X12).
          destruct (read_13 n b s Hc Hpc M13) as (s' & Ho & Hl & Hpc' & X28').
          change (reg T.x28 RING s') in X28'.
          pose proof (read_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
          exists s'. split; [exact Ho |]. left. exists 14%nat. split; [lia |]. read_go Hl. }
        destruct k as [| k].
        { (* read + 56: addi t2, t3, -1 *)
          cbn [read_pc read_pt] in Hpc, Hp. destruct Hp as (Hok & X28 & X10 & X11 & X12).
          destruct (read_14 n b s _ Hc Hpc X28 M14) as (s' & Ho & Hl & Hpc' & X7').
          pose proof (read_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
          exists s'. split; [exact Ho |]. left. exists 15%nat. split; [lia |]. read_go Hl. }
        destruct k as [| k].
        { (* read + 60: and t1, a2, t2 *)
          cbn [read_pc read_pt] in Hpc, Hp. destruct Hp as (Hok & X28 & X7 & X10 & X11 & X12).
          pose proof Hok as (E1 & EN & EO).
          destruct (read_GT l fs fl sg HG E1) as (ST & W16 & W20 & Hfs & Hring & Hsb).
          pose proof (read_sbnd sg Hsb) as Hbd.
          destruct (read_15 n b s _ _ Hc Hpc X12 ltac:(lia) X7 ltac:(unfold RING; lia) M15)
                  as (s' & Ho & Hl & Hpc' & X6').
          rewrite read_land in X6'.
          pose proof (read_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
          exists s'. split; [exact Ho |]. left. exists 16%nat. split; [lia |]. read_go Hl. }
        destruct k as [| k].
        { (* read + 64: sub t2, t3, t1 *)
          cbn [read_pc read_pt] in Hpc, Hp. destruct Hp as (Hok & X28 & X6 & X10 & X11).
          destruct (read_16 n b s _ _ Hc Hpc X28 X6 M16) as (s' & Ho & Hl & Hpc' & X7').
          pose proof (read_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
          exists s'. split; [exact Ho |]. left. exists 17%nat. split; [lia |]. read_go Hl. }
        destruct k as [| k].
        { (* read + 68: bgeu t2, a1 *)
          cbn [read_pc read_pt] in Hpc, Hp. destruct Hp as (Hok & X28 & X6 & X7 & X10 & X11).
          pose proof Hok as (E1 & EN & EO).
          destruct (read_GT l fs fl sg HG E1) as (ST & W16 & W20 & Hfs & Hring & Hsb).
          pose proof (read_cb l sg Hok Hsb) as (C1 & C1h & C2 & C2r).
          pose proof (Z.mod_pos_bound (abi_signed_arg2 l) RING ltac:(unfold RING; lia)) as Hmod.
          assert (HR : RING = 524288) by reflexivity.
          destruct (Z_lt_le_dec (RING - abi_signed_arg2 l mod RING) (read_c1 l sg)) as [E | E].
          - destruct (read_17_n n b s _ _ Hc Hpc X7 ltac:(lia) X11 ltac:(lia) E M17) as (s' & Ho & Hl & Hpc').
            pose proof (read_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
            exists s'. split; [exact Ho |]. left. exists 18%nat. split; [lia |]. read_go Hl.
          - destruct (read_17_t n b s _ _ Hc Hpc X7 ltac:(lia) X11 ltac:(lia) E M17) as (s' & Ho & Hl & Hpc').
            pose proof (read_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
            assert (Ec : read_c2 l sg = read_c1 l sg) by (unfold read_c2; lia).
            exists s'. split; [exact Ho |]. left. exists 19%nat. split; [lia |].
            split; [assumption |]. split; [assumption |]. split; [assumption |].
            cbn [read_pt]. rewrite Ec. regs_after Hl. }
        destruct k as [| k].
        { (* read + 72: addi a1, t2, 0 *)
          cbn [read_pc read_pt] in Hpc, Hp. destruct Hp as (Hok & X28 & X6 & X7 & E & X10).
          destruct (read_18 n b s _ Hc Hpc X7 M18) as (s' & Ho & Hl & Hpc' & X11').
          pose proof (read_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
          assert (Ec : read_c2 l sg = RING - abi_signed_arg2 l mod RING) by (unfold read_c2; lia).
          exists s'. split; [exact Ho |]. left. exists 19%nat. split; [lia |].
          split; [assumption |]. split; [assumption |]. split; [assumption |].
          cbn [read_pt]. rewrite Ec. regs_after Hl. }
        destruct k as [| k].
        { (* read + 76: add a2, t3, t1 *)
          cbn [read_pc read_pt] in Hpc, Hp. destruct Hp as (Hok & X28 & X6 & X10 & X11).
          destruct (read_19 n b s _ _ Hc Hpc X28 X6 M19) as (s' & Ho & Hl & Hpc' & X12').
          change (reg T.x12 (ring (abi_signed_arg2 l)) s') in X12'.
          pose proof (read_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
          exists s'. split; [exact Ho |]. left. exists 20%nat. split; [lia |]. read_go Hl. }
        destruct k as [| k].
        { (* read + 80: lui t0, 20 *)
          cbn [read_pc read_pt] in Hpc, Hp. destruct Hp as (Hok & X12 & X10 & X11).
          destruct (read_20 n b s Hc Hpc M20) as (s' & Ho & Hl & Hpc' & X5').
          pose proof (read_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
          exists s'. split; [exact Ho |]. left. exists 21%nat. split; [lia |]. read_go Hl. }
        destruct k as [| k].
        { (* read + 84: jalr zero, 256(t0): to tl_file_pread *)
          cbn [read_pc read_pt] in Hpc, Hp. destruct Hp as (Hok & X5 & X12 & X10 & X11).
          destruct (read_21 n b s Hc Hpc X5 M21) as (s' & Ho & Hl & Hel & Hpc').
          pose proof (read_base_elp _ _ _ _ Hl Hb eq_refl eq_refl Hel) as Hb'.
          exists s'. split; [exact Ho |]. left. exists 24%nat. split; [lia |]. read_go Hl. }
        destruct k as [| k].
        { (* read + 88: addi a0, zero, -1 *)
          cbn [read_pc read_pt] in Hpc, Hp.
          destruct (read_22 n b s Hc Hpc M22) as (s' & Ho & Hl & Hpc' & X10').
          pose proof (read_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
          exists s'. split; [exact Ho |]. left. exists 23%nat. split; [lia |]. read_go Hl. }
        destruct k as [| k].
        { (* read + 92: jalr zero, 0(ra) *)
          cbn [read_pc read_pt] in Hpc, Hp.
          assert (XRA : reg T.x1 (abi_ra l) s) by (rewrite <- Hra; exact (abi_reg T.x1 s)).
          destruct (read_23 n b s (abi_ra l) Hc Hpc XRA (proj1 (proj2 (proj2 He))) M23)
                  as (s' & Ho & Hl & Hel & Hpc').
          exists s'. split; [exact Ho |]. right.
          exact (read_ret_err l sg s s' fs fl Hr Hl Hel Hpc'). }
        lia.
Qed.

Lemma read_step_1 l sg k s s' fs fl :
        read_rc l sg k s fs fl ->
        (k < 24)%nat ->
        exec_eval_step_1 s s' ->
                (exists k', (k < k')%nat /\ read_rc l sg k' s' fs fl)
                \/ RET Oread l sg s s' fs fl.
Proof.
        intros Hr Hk. exact (proj1 (step_tla s _ (read_step l sg k s fs fl Hr Hk)) s').
Qed.

(* A tick keeps the point. *)
Lemma read_tick l sg k s s' fs fl :
        read_rc l sg k s fs fl ->
        only read_tk s s' ->
                read_rc l sg k s' fs fl.
Proof.
        intros (Hx & Hb & Hpc & Hp) Hl.
        pose proof (read_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
        pose proof (reg_only _ _ _ _ _ Hl Hpc eq_refl) as Hpc'.
        split; [exact Hx |]. split; [exact Hb' |]. split; [exact Hpc' |].
        destruct k as [| k].
        - cbn [read_pt] in *. exact (read_tk_trans _ _ _ Hp Hl).
        - do 24 (destruct k as [| k];
                  [ cbn [read_pt] in *;
                    repeat match goal with H : _ /\ _ |- _ => destruct H end;
                    regs_after Hl | ]).
          cbn [read_pt] in Hp. destruct Hp.
Qed.

(* ========================================================================== *)
(* The contract                                                               *)
(* ========================================================================== *)

Definition read_C (l : state) (sg : L.state) (s : state) (fs : option bool) (fl : FT.log) : Prop :=
        exists k, read_rc l sg k s fs fl.

Definition read_M (l : state) (sg : L.state) (s : state) (fs : option bool) (fl : FT.log) : nat :=
        (25 - read_kof (_pc_addr s))%nat.

(* At the label of tl_file_pread: its precondition. *)
Lemma read_file_pre l sg s fs fl :
        read_rc l sg 24 s fs fl ->
                fpre Fpread s fs /\ abi_ra s <> _pc_addr s.
Proof.
        intros Hr. pose proof (read_rc_pc _ _ _ _ _ _ Hr) as Hpc.
        destruct Hr as ((H0 & He & HG) & (Hc & Hm & Ha & Hra) & _ & Hp).
        cbn [read_pt] in Hp. destruct Hp as (Hok & X12 & X10 & X11).
        pose proof Hok as (E1 & EN & EO).
        destruct (read_GT l fs fl sg HG E1) as (ST & _ & _ & Hfs & _ & Hsb).
        destruct (read_pre l H0 He) as (Hnot & Hsum).
        pose proof (read_ranges l) as (RA0 & RN & RO & RRA).
        pose proof (read_cb l sg Hok Hsb) as (C1 & C1h & C2 & C2r).
        split; [split; [| split] |].
        - exact (read_precond l s (proj1 He) Ha).
        - exact Hfs.
        - rewrite (read_a0 _ s X10 RA0), (read_a1 _ s X11 ltac:(lia)). lia.
        - rewrite Hra, Hpc. intros E.
          pose proof (proj1 (proj2 (proj2 (proj2 He)))) as P3.
          rewrite E, (read_in_log 24 (le_n 24)) in P3. discriminate P3.
Qed.

Lemma read_c_entry l sg fs fl :
        _pc_addr l = op_addr Oread ->
        E_precond e_static l ->
        G l fs fl sg ->
        L.st_arg sg = arg_of Oread (zt l) ->
                read_C l sg l fs fl.
Proof.
        intros H0 He HG _. exists 0%nat.
        split; [split; [exact H0 | split; [exact He | exact HG]] |].
        split; [| split; [exact (pc_reg _ _ H0) | exact (only_refl _ _)]].
        split; [exact (proj1 (proj2 He)) |]. split; [reflexivity |].
        split; [exact (abi_stepcond_refl l) | reflexivity].
Qed.

Lemma read_c_in l sg s fs fl :
        read_C l sg s fs fl ->
                (in_sec Oread s \/ fop_at s <> None)
                /\ conf_default s
                /\ code_ok s
                /\ (pc_internal e_static s = true \/ _pc_addr s = op_addr Oread).
Proof.
        intros (k & Hr). pose proof (read_rc_le _ _ _ _ _ _ Hr) as Hk.
        pose proof (read_rc_pc _ _ _ _ _ _ Hr) as Hpc.
        destruct Hr as ((H0 & He & HG) & (Hc & Hm & Ha & Hra) & _ & _).
        split; [| split; [exact Hc | split; [exact (read_code_ok l s He Hm) |]]].
        - destruct (Nat.eq_dec k 24) as [-> | Hn].
          + right. rewrite (read_fop 24 s Hk Hpc). cbn. discriminate.
          + left. exact (read_in_sec k s ltac:(lia) Hpc).
        - destruct k as [| k].
          + right. exact Hpc.
          + left. exact (read_pc_int (S k) s ltac:(lia) Hpc).
Qed.

Lemma read_c_lab l sg s fs fl :
        read_C l sg s fs fl ->
        _pc_addr s = op_addr Oread ->
                lab_eq l s.
Proof.
        intros (k & Hr) H. pose proof (read_rc_le _ _ _ _ _ _ Hr) as Hk.
        pose proof (read_rc_pc _ _ _ _ _ _ Hr) as Hpc.
        destruct k as [| k].
        - destruct Hr as (_ & _ & _ & Hp). cbn [read_pt] in Hp. exact (read_tk_lab l s Hp).
        - exfalso. pose proof (read_kof_pc (S k) Hk) as E.
          rewrite <- Hpc, H in E. vm_compute in E. discriminate E.
Qed.

Lemma read_c_file l sg s fs fl y :
        read_C l sg s fs fl ->
        fop_at s = Some y ->
                fpre y s fs /\ abi_ra s <> _pc_addr s.
Proof.
        intros (k & Hr) Hy. pose proof (read_rc_le _ _ _ _ _ _ Hr) as Hk.
        pose proof (read_rc_pc _ _ _ _ _ _ Hr) as Hpc.
        rewrite (read_fop k s Hk Hpc) in Hy.
        destruct (Nat.eqb_spec k 24) as [-> | Hn]; [| discriminate Hy].
        injection Hy as Hy. subst y. exact (read_file_pre l sg s fs fl Hr).
Qed.

Lemma read_c_enabled l sg s fs fl :
        read_C l sg s fs fl ->
        in_code s ->
                exists s', exec_eval_step_1 s s' /\ s' <> s.
Proof.
        intros (k & Hr) Hin. pose proof (read_rc_le _ _ _ _ _ _ Hr) as Hk.
        pose proof (read_rc_pc _ _ _ _ _ _ Hr) as Hpc.
        destruct (Nat.eq_dec k 24) as [-> | Hn].
        - exfalso. exact (read_not_code s Hpc Hin).
        - destruct (proj2 (step_tla s _ (read_step l sg k s fs fl Hr ltac:(lia)))) as (s' & H1 & Hs').
          exists s'. split; [exact H1 |]. intros ->.
          destruct Hs' as [(k' & Hlt & Hr') | Hret].
          + pose proof (read_rc_pc _ _ _ _ _ _ Hr') as Hpc'. rewrite Hpc in Hpc'.
            pose proof (f_equal read_kof Hpc') as E.
            rewrite (read_kof_pc k Hk), (read_kof_pc k' (read_rc_le _ _ _ _ _ _ Hr')) in E. lia.
          + destruct Hret as (Hout & _). rewrite Hpc, (read_in_log k Hk) in Hout. discriminate Hout.
Qed.

Lemma read_c_reset l sg s fs fl :
        read_C l sg s fs fl ->
                rec_ok fl (if Z.eqb (_pc_addr s) (op_addr Oread) then sg else hid Oread sg).
Proof.
        intros (k & (_ & _ & HG) & _).
        destruct (Z.eqb _ _); [exact (G_rec l fs fl sg HG) | exact (G_rec_hid Oread l fs fl sg HG)].
Qed.

Lemma read_c_step l sg s fs fl s' fs' fl' :
        read_C l sg s fs fl ->
        STEP s fs fl s' fs' fl' ->
        s' <> s ->
                RET Oread l sg s s' fs' fl'
                \/ (read_C l sg s' fs' fl'
                     /\ ((read_M l sg s' fs' fl' < read_M l sg s fs fl)%nat
                         \/ (exec_eval_step_2 s s' /\ read_M l sg s' fs' fl' = read_M l sg s fs fl))).
Proof.
        intros (k & Hr) (Hs1 & Hs2) _.
        pose proof (read_rc_le _ _ _ _ _ _ Hr) as Hk.
        pose proof (read_rc_pc _ _ _ _ _ _ Hr) as Hpc.
        destruct (Nat.eq_dec k 24) as [-> | Hn].
        - left. apply (read_ret_pread l sg s s' fs fl fs' fl' Hr).
          apply Hs2; [rewrite (read_fop 24 s Hk Hpc); reflexivity |].
          exact (proj1 (read_file_pre l sg s fs fl Hr)).
        - assert (Hin : in_code s) by (exists Oread; exact (read_in_sec k s ltac:(lia) Hpc)).
          destruct (Hs1 Hin) as ([H1 | H2] & -> & ->).
          + destruct (read_step_1 l sg k s s' fs fl Hr ltac:(lia) H1) as [(k' & Hlt & Hr') | Hret].
            * right. split; [exists k'; exact Hr' |]. left. unfold read_M.
              rewrite (read_rc_pc _ _ _ _ _ _ Hr'), Hpc.
              rewrite (read_kof_pc k' (read_rc_le _ _ _ _ _ _ Hr')), (read_kof_pc k Hk). lia.
            * left. exact Hret.
          + right. pose proof (read_tick l sg k s s' fs fl Hr (tick_tla s s' H2)) as Hr'.
            split; [exists k; exact Hr' |]. right. split; [exact H2 |].
            unfold read_M. rewrite (read_rc_pc _ _ _ _ _ _ Hr'), Hpc. reflexivity.
Qed.

Lemma read_c_move l sg s fs fl s' :
        read_C l sg s fs fl ->
        in_code s ->
        exec_eval_step_1 s s' ->
                _pc_addr s' <> _pc_addr s.
Proof.
        intros (k & Hr) Hin H1. pose proof (read_rc_le _ _ _ _ _ _ Hr) as Hk.
        pose proof (read_rc_pc _ _ _ _ _ _ Hr) as Hpc.
        destruct (Nat.eq_dec k 24) as [-> | Hn].
        - exfalso. exact (read_not_code s Hpc Hin).
        - intros E. destruct (read_step_1 l sg k s s' fs fl Hr ltac:(lia) H1) as [(k' & Hlt & Hr') | Hret].
          + pose proof (read_rc_pc _ _ _ _ _ _ Hr') as Hpc'. rewrite E, Hpc in Hpc'.
            pose proof (f_equal read_kof Hpc') as E'.
            rewrite (read_kof_pc k Hk), (read_kof_pc k' (read_rc_le _ _ _ _ _ _ Hr')) in E'. lia.
          + destruct Hret as (Hout & _). rewrite E, Hpc, (read_in_log k Hk) in Hout. discriminate Hout.
Qed.

Lemma read_c_abi l sg s fs fl :
        read_C l sg s fs fl ->
                abi_stepcond l s.
Proof.
        intros (k & _ & (_ & _ & H & _) & _). exact H.
Qed.

Definition contract_read : contract Oread :=
        {| C := read_C ;
           M := read_M ;
           c_entry := read_c_entry ;
           c_in := read_c_in ;
           c_lab := read_c_lab ;
           c_file := read_c_file ;
           c_enabled := read_c_enabled ;
           c_reset := read_c_reset ;
           c_step := read_c_step ;
           c_move := read_c_move ;
           c_abi := read_c_abi |}.
