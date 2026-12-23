(* SPDX-License-Identifier: NoAssertionLicense *)
(* GENERATED_BY_AI: CLAUDE_FABLE_5_2 OR OPUS_5_5 *)

(* The contract of tl_log_truncate_prefix. *)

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
Require Import turtle.demo.log.gen.ins_truncate_0.
Require Import turtle.demo.log.gen.ins_truncate_1.

Module T := rv64d_types.
Module L := turtle.demo.log.tl_log_spec_tla.
Module FT := turtle.demo.log.tl_file_spec_tla.
Module FG := turtle.demo.log.tl_file_spec.

#[local] Open Scope Z_scope.

(* ========================================================================== *)
(* Arithmetic                                                                 *)
(* ========================================================================== *)

(* The value of `lw`: the word, sign extended. *)
Definition trunc_sx (v : Z) : Z :=
        if v <? 2 ^ 31 then v else v - 2 ^ 32.

Lemma trunc_sx_lo v :
        v < 2 ^ 31 ->
                trunc_sx v = v.
Proof.
        intros H. unfold trunc_sx. destruct (Z.ltb_spec v (2 ^ 31)); [reflexivity | lia].
Qed.

Lemma trunc_sx_hi v :
        2 ^ 31 <= v ->
                trunc_sx v = v - 2 ^ 32.
Proof.
        intros H. unfold trunc_sx. destruct (Z.ltb_spec v (2 ^ 31)); [lia | reflexivity].
Qed.

Lemma trunc_sx_eq1 v :
        v = 1 ->
                trunc_sx v mod 2 ^ 64 = 1 mod 2 ^ 64.
Proof.
        intros ->. reflexivity.
Qed.

Lemma trunc_sx_ne1 v :
        0 <= v < 2 ^ 32 ->
        v <> 1 ->
                trunc_sx v mod 2 ^ 64 <> 1 mod 2 ^ 64.
Proof.
        intros H E. change (1 mod 2 ^ 64) with 1.
        destruct (Z_lt_le_dec v (2 ^ 31)) as [L1 | L1].
        - rewrite (trunc_sx_lo v L1). rewrite Z.mod_small by lia. exact E.
        - rewrite (trunc_sx_hi v L1).
          replace (v - 2 ^ 32) with ((v - 2 ^ 32 + 2 ^ 64) + (-1) * 2 ^ 64) by ring.
          rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. lia.
Qed.

(* ========================================================================== *)
(* Regs                                                                       *)
(* ========================================================================== *)

Lemma trunc_reg_signed rr s :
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

Lemma trunc_signed_of rr v s :
        reg rr v s ->
        - 2 ^ 63 <= v < 2 ^ 63 ->
                _state_regs_to_signed_z s rr = v.
Proof.
        unfold reg, _state_regs_to_signed_z, st_regs_read, _regs_read. intros H Hv. rewrite H.
        rewrite definitions.Z_to_bv_signed. apply definitions.bv_swrap_small.
        change (definitions.bv_half_modulus 64) with (2 ^ 63). lia.
Qed.

Lemma trunc_sres0 v s :
        reg T.x10 v s ->
        - 2 ^ 63 <= v < 2 ^ 63 ->
                abi_signed_res0 s = v.
Proof.
        exact (trunc_signed_of T.x10 v s).
Qed.

(* The offset, the argument of the call. *)
Lemma trunc_sa0 l :
        reg T.x10 (abi_signed_arg0 l) l
        /\ - 2 ^ 63 <= abi_signed_arg0 l < 2 ^ 63.
Proof.
        exact (trunc_reg_signed T.x10 l).
Qed.

(* The clock. *)
Definition trunc_tk : list T.register :=
        T.R_bitvector_64 T.mcycle :: T.R_bitvector_64 T.mtime :: nil.

Lemma trunc_tk_trans a b c :
        only trunc_tk a b ->
        only trunc_tk b c ->
                only trunc_tk a c.
Proof.
        intros (H1 & H2) (H3 & H4). split; [congruence |].
        intros r Hr. rewrite (H4 r Hr). exact (H2 r Hr).
Qed.

Lemma trunc_tk_lab l s :
        only trunc_tk l s ->
                lab_eq l s.
Proof.
        intros H. pose proof (abi_stepcond_only trunc_tk l s eq_refl H) as Ha.
        split; [exact Ha |]. split; [exact (abi_stepcond_sym _ _ Ha) |].
        split; [exact (proj1 H) |].
        unfold abi_ra, abi_arg0, abi_arg1, abi_a0, abi_a1, abi_signed_arg2, abi_signed_a2,
                _state_regs_to_z, _state_regs_to_signed_z, st_regs_read, _regs_read.
        rewrite !(proj2 H) by reflexivity. repeat split.
Qed.

Lemma trunc_a0_tk l s :
        only trunc_tk l s ->
                reg T.x10 (abi_signed_arg0 l) s.
Proof.
        intros H. exact (reg_only _ _ _ _ _ H (proj1 (trunc_sa0 l)) eq_refl).
Qed.

(* ========================================================================== *)
(* Memory                                                                     *)
(* ========================================================================== *)

Lemma trunc_w_range l off :
        0 <= w l off < 2 ^ 32.
Proof.
        exact (mw_range _ _).
Qed.

(* A word of the data of tl_log, read: as at the label. *)
Lemma trunc_ld l s a off :
        a = TL + off ->
        st_mem s = st_mem l ->
                _mem_read (st_mem s) (definitions.Z_to_bv 64 a) 4 = definitions.Z_to_bv 32 (w l off).
Proof.
        intros -> Hm. apply mem_read_of_mw. rewrite Hm. reflexivity.
Qed.

(* The memory after `sw a0, 8(t0)`. *)
Definition trunc_mem (l : state) : memory :=
        _mem_write (st_mem l) (definitions.Z_to_bv 64 0x100008) 4
                (definitions.Z_to_bv 32 (abi_signed_arg0 l)).

(* The memory at the point `k`. *)
Definition trunc_mk (l : state) (k : nat) : memory :=
        match k with
                | 10%nat | 11%nat => trunc_mem l
                | _ => st_mem l
                end.

Lemma trunc_mk_cases l k :
        trunc_mk l k = st_mem l \/ trunc_mk l k = trunc_mem l.
Proof.
        unfold trunc_mk. destruct k as [|[|[|[|[|[|[|[|[|[|[|[| k]]]]]]]]]]]];
                first [left; reflexivity | right; reflexivity].
Qed.

Lemma trunc_bv_range (a : definitions.bv 64) :
        0 <= definitions.bv_unsigned a < 2 ^ 64.
Proof.
        pose proof (definitions.bv_unsigned_in_range _ a) as Hr.
        unfold definitions.bv_modulus in Hr. exact Hr.
Qed.

Lemma trunc_write_out l x :
        in_tl (definitions.bv_unsigned x) = false ->
                trunc_mem l x = st_mem l x.
Proof.
        intros Hx. unfold in_tl, TL in Hx. unfold trunc_mem.
        pose proof (trunc_bv_range x) as Hr.
        assert (Ho : definitions.bv_unsigned x < 0x100008 \/ 0x100008 + 4 <= definitions.bv_unsigned x).
        { apply andb_false_iff in Hx. destruct Hx as [Hx | Hx];
                  [apply Z.leb_gt in Hx | apply Z.ltb_ge in Hx]; lia. }
        pose proof (mem_write_out (st_mem l) 0x100008 (definitions.Z_to_bv 32 (abi_signed_arg0 l))
                (definitions.bv_unsigned x) ltac:(lia) ltac:(lia) Hr Ho) as H.
        unfold mb in H. rewrite definitions.Z_to_bv_bv_unsigned in H.
        apply definitions.bv_eq. exact H.
Qed.

Lemma trunc_mk_lo l k a :
        definitions.bv_unsigned a < TL ->
                trunc_mk l k a = st_mem l a.
Proof.
        intros Ha. destruct (trunc_mk_cases l k) as [E | E]; rewrite E; [reflexivity |].
        apply trunc_write_out. unfold in_tl. apply andb_false_iff. left. apply Z.leb_gt. exact Ha.
Qed.

Lemma trunc_w_other l s' k :
        st_mem s' = trunc_mem l ->
        (0 <= k <= 4 \/ 12 <= k <= 44) ->
                w s' k = w l k.
Proof.
        intros Hm Hk. unfold w, TL. rewrite Hm. unfold trunc_mem.
        apply mw_write_other; lia.
Qed.

Lemma trunc_w_same l s' :
        st_mem s' = trunc_mem l ->
        0 <= abi_signed_arg0 l < 2 ^ 32 ->
                w s' 8 = abi_signed_arg0 l.
Proof.
        intros Hm Hv. unfold w, TL. rewrite Hm. unfold trunc_mem.
        change (0x100000 + 8) with 0x100008.
        rewrite mw_write_same by lia. apply Z.mod_small. exact Hv.
Qed.

(* ========================================================================== *)
(* Code                                                                       *)
(* ========================================================================== *)

(* The code of tl_log stays where the memory below the data stays. *)
Lemma trunc_text_kept stmnts addr s s' :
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
            { intros a Ha. apply Hm. pose proof (trunc_bv_range a) as Hr.
              destruct (Z_lt_le_dec (definitions.bv_unsigned a) TL) as [E | E]; [exact E |].
              exfalso. apply Ha. split; [exact E | apply Hr]. }
            pose proof (mem_word_kept TL (2 ^ 64) addr _ s s' Hk H0
                    ltac:(unfold TL in *; lia) ltac:(unfold TL in *; lia) Hw) as Hw'.
            unfold mem_word in Hw'. unfold st_mem_read. rewrite Hw'.
            apply definitions.Z_to_bv_bv_unsigned.
Qed.

Lemma trunc_src_kept sec addr s s' :
        (forall a, definitions.bv_unsigned a < TL -> st_mem s' a = st_mem s a) ->
        0 <= addr ->
        addr + _section_size sec <= TL ->
        exec_init_src_1 sec addr s ->
                exec_init_src_1 sec addr s'.
Proof.
        intros Hm H0 H1. destruct sec as [l | l]; cbn [exec_init_src_1 _section_size] in *.
        - apply trunc_text_kept; [exact Hm | exact H0 | lia].
        - apply init_s_data_bytes; [lia | unfold TL in H1; lia |].
          intros a Ha. apply Hm. lia.
Qed.

Lemma trunc_code_ok l s :
        E_precond e_static l ->
        (forall a, definitions.bv_unsigned a < TL -> st_mem s a = st_mem l a) ->
                code_ok s.
Proof.
        intros He Hm.
        destruct He as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & C0 & C1 & C2 & C3 & C4 & C5).
        unfold code_ok.
        refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
        all: apply (trunc_src_kept _ _ l s Hm); [lia | vm_compute; congruence | assumption].
Qed.

(* The words of `tl_log_truncate_prefix_sec e_static`. *)
Lemma trunc_words s :
        code_ok s ->
                mem_word 0x11c00 1049271 s
                /\ mem_word 0x11c04 164499 s
                /\ mem_word 0x11c08 172803 s
                /\ mem_word 0x11c0c 1049491 s
                /\ mem_word 0x11c10 41095267 s
                /\ mem_word 0x11c14 8561411 s
                /\ mem_word 0x11c18 6638691 s
                /\ mem_word 0x11c1c 21144323 s
                /\ mem_word 0x11c20 10700899 s
                /\ mem_word 0x11c24 10658851 s
                /\ mem_word 0x11c28 1299 s
                /\ mem_word 0x11c2c 32871 s
                /\ mem_word 0x11c30 4293920019 s
                /\ mem_word 0x11c34 32871 s.
Proof.
        intros (_ & _ & _ & H & _).
        let v := eval vm_compute in (tl_log_truncate_prefix_sec e_static) in
        change (tl_log_truncate_prefix_sec e_static) with v in H.
        cbn [exec_init_src_1 _init_s_text] in H.
        repeat match goal with H : _ /\ _ |- _ => destruct H end.
        repeat match goal with H : st_mem_read _ _ 4 = _instr_to_bv _ |- _ => instr_word H end.
        repeat match goal with |- _ /\ _ => split end; assumption.
Qed.

Lemma trunc_size :
        _section_size (tl_log_truncate_prefix_sec e_static) = 56.
Proof.
        vm_compute. reflexivity.
Qed.

(* ========================================================================== *)
(* The data of tl_log and the spec                                            *)
(* ========================================================================== *)

Lemma trunc_GT l fs fl sg :
        G l fs fl sg ->
        w l 0 = 1 ->
                L.st_setup sg = Some true
                /\ w l 8 = L.st_truncate_offset sg
                /\ w l 20 = L.st_dur_hi sg
                /\ sbnd sg.
Proof.
        unfold G. intros (Hb & H) H0. destruct (L.st_setup sg) as [[|] |].
        - destruct H as (_ & _ & H8 & _ & _ & H20 & _).
          exact (conj eq_refl (conj H8 (conj H20 Hb))).
        - destruct H as (H1 & _). lia.
        - destruct H as (H1 & _). lia.
Qed.

Lemma trunc_sbnd sg :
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
Lemma trunc_G_fields s fs fl sg sg' :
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

(* `G` after the store of the new truncate offset. *)
Lemma trunc_G_store l s' fs fl sg sg' :
        G l fs fl sg ->
        w l 0 = 1 ->
        L.st_truncate_offset sg <= abi_signed_arg0 l <= L.st_dur_hi sg ->
        st_mem s' = trunc_mem l ->
        L.st_setup sg' = L.st_setup sg ->
        L.st_log sg' = L.st_log sg ->
        L.st_truncate_offset sg' = abi_signed_arg0 l ->
        L.st_dur_lo sg' = L.st_dur_lo sg ->
        L.st_dur_hi sg' = L.st_dur_hi sg ->
                G s' fs fl sg'.
Proof.
        intros HG E1 Hv Hm Q1 Q2 Q3 Q4 Q5.
        destruct (trunc_GT l fs fl sg HG E1) as (ST & _ & _ & Hsb).
        pose proof (trunc_sbnd sg Hsb) as Hbd.
        assert (EN : L.log_nxt sg' = L.log_nxt sg) by (unfold L.log_nxt; rewrite Q2; reflexivity).
        assert (EB : forall o, lbyte sg' o = lbyte sg o) by (intros o; unfold lbyte; rewrite EN, Q2; reflexivity).
        unfold G in HG. destruct HG as (Hb & H). rewrite ST in H.
        destruct H as (H0 & H4 & _ & H12 & H16 & H20 & Hfs & Hmk & Hf & Hx).
        unfold G. split.
        - unfold sbnd in *. rewrite EN, Q3, Q4, Q5. lia.
        - rewrite Q1, ST, Q4, Q5, EN.
          refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj Hfs (conj Hmk (conj _ _))))))))).
          + rewrite (trunc_w_other l s' 0 Hm ltac:(lia)). exact H0.
          + rewrite (trunc_w_other l s' 4 Hm ltac:(lia)). exact H4.
          + rewrite Q3. apply (trunc_w_same l s' Hm). lia.
          + rewrite (trunc_w_other l s' 12 Hm ltac:(lia)). exact H12.
          + rewrite (trunc_w_other l s' 16 Hm ltac:(lia)). exact H16.
          + rewrite (trunc_w_other l s' 20 Hm ltac:(lia)). exact H20.
          + unfold fring in *. intros o Ho. rewrite EB. exact (Hf o Ho).
          + intros o Ho. rewrite EB. exact (Hx o Ho).
Qed.

(* The fields of the spec state after the return. *)
Lemma trunc_ret_fields sg l s' :
        L.st_arg sg = arg_of Otrunc (zt l) ->
                L.st_setup (ret_state Otrunc sg l s') = L.st_setup sg
                /\ L.st_log (ret_state Otrunc sg l s') = L.st_log sg
                /\ L.st_truncate_offset (ret_state Otrunc sg l s')
                        = (if Z.eqb (abi_signed_res0 s') 0 then abi_signed_arg0 l else L.st_truncate_offset sg)
                /\ L.st_dur_lo (ret_state Otrunc sg l s') = L.st_dur_lo sg
                /\ L.st_dur_hi (ret_state Otrunc sg l s') = L.st_dur_hi sg.
Proof.
        intros Ha. unfold ret_state, ret_abs. rewrite Ha.
        cbn [arg_of L.st_setup L.st_log L.st_truncate_offset L.st_dur_lo L.st_dur_hi].
        repeat split.
Qed.

(* ========================================================================== *)
(* What holds in every state of a call                                        *)
(* ========================================================================== *)

(* The facts of the label `l`: fixed during the call. *)
Definition trunc_fix (l : state) (sg : L.state) (fs : option bool) (fl : FT.log) : Prop :=
        _pc_addr l = 0x11c00
        /\ E_precond e_static l
        /\ G l fs fl sg
        /\ L.st_arg sg = arg_of Otrunc (zt l).

(* The conf, the kept regs, the return address. *)
Definition trunc_base (l s : state) : Prop :=
        conf_default s
        /\ abi_stepcond l s
        /\ abi_ra s = abi_ra l.

Lemma trunc_base_only rl l s s' :
        only rl s s' ->
        trunc_base l s ->
        forallb (fun r => negb (reg_in rl r)) (abi_keep_regs ++ preserve_conf_regs) = true ->
        reg_in rl (T.R_bitvector_64 T.x1) = false ->
                trunc_base l s'.
Proof.
        intros Ho (H1 & H3 & H4) Hf Hr.
        pose proof (abi_stepcond_only rl s s' Hf Ho) as Ha.
        split; [exact (conf_keep s s' (proj2 Ha) H1) |].
        split; [exact (abi_stepcond_trans _ _ _ H3 Ha) |].
        exact (eq_trans (abi_only rl T.x1 s s' Ho Hr) H4).
Qed.

Lemma trunc_base_elp rl l s s' :
        only rl s s' ->
        trunc_base l s ->
        forallb (fun r => negb (reg_in rl r)) (abi_keep_regs ++ preserve_conf_regs_elp) = true ->
        reg_in rl (T.R_bitvector_64 T.x1) = false ->
        T.register_lookup (T.R_bitvector_1 T.elp) (st_regs s') = Values.mword_of_int 0 ->
                trunc_base l s'.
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
Definition trunc_pc (k : nat) : Z :=
        match k with
                | 0%nat => 0x11c00
                | 1%nat => 0x11c04
                | 2%nat => 0x11c08
                | 3%nat => 0x11c0c
                | 4%nat => 0x11c10
                | 5%nat => 0x11c14
                | 6%nat => 0x11c18
                | 7%nat => 0x11c1c
                | 8%nat => 0x11c20
                | 9%nat => 0x11c24
                | 10%nat => 0x11c28
                | 11%nat => 0x11c2c
                | 12%nat => 0x11c30
                | _ => 0x11c34
                end.

Definition trunc_kof (p : Z) : nat :=
        Z.to_nat ((p - 0x11c00) / 4).

Lemma trunc_kof_pc k :
        (k <= 13)%nat ->
                trunc_kof (trunc_pc k) = k.
Proof.
        intros H. do 14 (destruct k as [| k]; [reflexivity |]). lia.
Qed.

Lemma trunc_pc_code k :
        0x11c00 <= trunc_pc k < 0x11c38.
Proof.
        do 13 (destruct k as [| k]; [cbn [trunc_pc]; lia |]). cbn [trunc_pc]. lia.
Qed.

Lemma trunc_pc_range k :
        0 <= trunc_pc k < 2 ^ 64.
Proof.
        pose proof (trunc_pc_code k). lia.
Qed.

(* The status is 1, the offset between the truncate offset and dur_hi. *)
Definition trunc_ok (l : state) (sg : L.state) : Prop :=
        w l 0 = 1
        /\ L.st_truncate_offset sg <= abi_signed_arg0 l <= L.st_dur_hi sg.

(* The regs at the point `k`. *)
Definition trunc_pt (l : state) (sg : L.state) (k : nat) (s : state) : Prop :=
        match k with
                | 0%nat => only trunc_tk l s
                | 1%nat =>
                        reg T.x5 0x100000 s
                        /\ reg T.x10 (abi_signed_arg0 l) s
                | 2%nat =>
                        reg T.x5 0x100000 s
                        /\ reg T.x10 (abi_signed_arg0 l) s
                | 3%nat =>
                        reg T.x5 0x100000 s
                        /\ reg T.x6 (trunc_sx (w l 0)) s
                        /\ reg T.x10 (abi_signed_arg0 l) s
                | 4%nat =>
                        reg T.x5 0x100000 s
                        /\ reg T.x6 (trunc_sx (w l 0)) s
                        /\ reg T.x7 1 s
                        /\ reg T.x10 (abi_signed_arg0 l) s
                | 5%nat =>
                        reg T.x5 0x100000 s
                        /\ w l 0 = 1
                        /\ reg T.x10 (abi_signed_arg0 l) s
                | 6%nat =>
                        reg T.x5 0x100000 s
                        /\ w l 0 = 1
                        /\ reg T.x6 (L.st_truncate_offset sg) s
                        /\ reg T.x10 (abi_signed_arg0 l) s
                | 7%nat =>
                        reg T.x5 0x100000 s
                        /\ w l 0 = 1
                        /\ L.st_truncate_offset sg <= abi_signed_arg0 l
                        /\ reg T.x10 (abi_signed_arg0 l) s
                | 8%nat =>
                        reg T.x5 0x100000 s
                        /\ w l 0 = 1
                        /\ L.st_truncate_offset sg <= abi_signed_arg0 l
                        /\ reg T.x6 (L.st_dur_hi sg) s
                        /\ reg T.x10 (abi_signed_arg0 l) s
                | 9%nat =>
                        reg T.x5 0x100000 s
                        /\ trunc_ok l sg
                        /\ reg T.x10 (abi_signed_arg0 l) s
                | 10%nat => trunc_ok l sg
                | 11%nat =>
                        trunc_ok l sg
                        /\ reg T.x10 0 s
                | 12%nat => True
                | 13%nat => reg T.x10 (-1) s
                | _ => False
                end.

Definition trunc_rc (l : state) (sg : L.state) (k : nat) (s : state) (fs : option bool) (fl : FT.log) : Prop :=
        trunc_fix l sg fs fl
        /\ trunc_base l s
        /\ reg T.PC (trunc_pc k) s
        /\ st_mem s = trunc_mk l k
        /\ trunc_pt l sg k s.

Lemma trunc_rc_le l sg k s fs fl :
        trunc_rc l sg k s fs fl ->
                (k <= 13)%nat.
Proof.
        intros (_ & _ & _ & _ & Hp).
        do 14 (destruct k as [| k]; [lia |]).
        cbn [trunc_pt] in Hp. destruct Hp.
Qed.

Lemma trunc_rc_pc l sg k s fs fl :
        trunc_rc l sg k s fs fl ->
                _pc_addr s = trunc_pc k.
Proof.
        intros (_ & _ & Hpc & _). exact (reg_pc _ _ Hpc (trunc_pc_range k)).
Qed.

Lemma trunc_rc_code l sg k s fs fl :
        trunc_rc l sg k s fs fl ->
                code_ok s.
Proof.
        intros ((_ & He & _) & _ & _ & Hm & _).
        apply (trunc_code_ok l s He). intros a Ha. rewrite Hm. exact (trunc_mk_lo l k a Ha).
Qed.

(* ========================================================================== *)
(* Where the points are                                                       *)
(* ========================================================================== *)

Lemma trunc_in_log k :
        (k <= 13)%nat ->
                addr_in_log_sec e_static (trunc_pc k) = true.
Proof.
        intros H. do 14 (destruct k as [| k]; [vm_compute; reflexivity |]). lia.
Qed.

Lemma trunc_fop k s :
        (k <= 13)%nat ->
        _pc_addr s = trunc_pc k ->
                fop_at s = None.
Proof.
        intros Hk H. unfold fop_at. rewrite H.
        do 14 (destruct k as [| k]; [reflexivity |]). lia.
Qed.

Lemma trunc_in_sec k s :
        _pc_addr s = trunc_pc k ->
                in_sec Otrunc s.
Proof.
        intros H. pose proof (trunc_pc_code k) as R.
        unfold in_sec. cbn [op_addr sec_of]. rewrite H, trunc_size. lia.
Qed.

Lemma trunc_pc_int k s :
        (0 < k <= 13)%nat ->
        _pc_addr s = trunc_pc k ->
                pc_internal e_static s = true.
Proof.
        intros Hk H. unfold pc_internal, at_label. rewrite H.
        destruct k as [| k]; [lia |].
        do 13 (destruct k as [| k]; [vm_compute; reflexivity |]).
        lia.
Qed.

(* ========================================================================== *)
(* The returns                                                                *)
(* ========================================================================== *)

(* The return of 0: the new truncate offset stored. *)
Lemma trunc_ret_ok l sg s s' fs fl :
        trunc_rc l sg 11 s fs fl ->
        only (step_regs_elp (T.R_bitvector_64 T.PC)) s s' ->
        T.register_lookup (T.R_bitvector_1 T.elp) (st_regs s') = Values.mword_of_int 0 ->
        reg T.PC (abi_ra l) s' ->
                RET Otrunc l sg s s' fs fl.
Proof.
        intros ((H0 & He & HG & Harg) & Hb & _ & Hm & Hp) Hl Hel Hpc'.
        cbn [trunc_pt trunc_mk] in Hp, Hm. destruct Hp as ((E1 & T1) & X10).
        pose proof (trunc_base_elp _ _ _ _ Hl Hb eq_refl eq_refl Hel) as (_ & Ha' & _).
        pose proof (reg_only _ _ _ _ _ Hl X10 eq_refl) as X10'.
        assert (Hm' : st_mem s' = trunc_mem l) by (rewrite (proj1 Hl); exact Hm).
        assert (Hr : abi_signed_res0 s' = 0) by exact (trunc_sres0 _ _ X10' ltac:(lia)).
        destruct (trunc_GT l fs fl sg HG E1) as (ST & _ & _ & Hsb).
        destruct (trunc_ret_fields sg l s' Harg) as (Q1 & Q2 & Q3 & Q4 & Q5).
        rewrite Hr in Q3.
        apply ret_intro.
        - exact H0.
        - exact He.
        - exact Ha'.
        - cbn [mem_frame]. intros a Ha. rewrite Hm'. exact (trunc_write_out l a Ha).
        - exact (reg_pc _ _ Hpc' (abi_range T.x1 l)).
        - change (L.log_op_truncate_prefix (hid Otrunc sg) (abi_signed_arg0 l) (abi_signed_res0 s')
                  (ret_state Otrunc sg l s')).
          rewrite Hr. left.
          split; [exact ST |]. split; [exact T1 |]. split; [reflexivity |]. exact Q3.
        - exact (trunc_G_store l s' fs fl sg _ HG E1 T1 Hm' Q1 Q2 Q3 Q4 Q5).
Qed.

(* The return of -1: nothing changed. *)
Lemma trunc_ret_err l sg s s' fs fl :
        trunc_rc l sg 13 s fs fl ->
        only (step_regs_elp (T.R_bitvector_64 T.PC)) s s' ->
        T.register_lookup (T.R_bitvector_1 T.elp) (st_regs s') = Values.mword_of_int 0 ->
        reg T.PC (abi_ra l) s' ->
                RET Otrunc l sg s s' fs fl.
Proof.
        intros ((H0 & He & HG & Harg) & Hb & _ & Hm & Hp) Hl Hel Hpc'.
        cbn [trunc_pt trunc_mk] in Hp, Hm.
        pose proof (trunc_base_elp _ _ _ _ Hl Hb eq_refl eq_refl Hel) as (_ & Ha' & _).
        pose proof (reg_only _ _ _ _ _ Hl Hp eq_refl) as X10'.
        assert (Hm' : st_mem s' = st_mem l) by (rewrite (proj1 Hl); exact Hm).
        assert (Hr : abi_signed_res0 s' = -1) by exact (trunc_sres0 _ _ X10' ltac:(lia)).
        destruct (trunc_ret_fields sg l s' Harg) as (Q1 & Q2 & Q3 & Q4 & Q5).
        rewrite Hr in Q3.
        apply ret_intro.
        - exact H0.
        - exact He.
        - exact Ha'.
        - cbn [mem_frame]. intros a _. rewrite Hm'. reflexivity.
        - exact (reg_pc _ _ Hpc' (abi_range T.x1 l)).
        - change (L.log_op_truncate_prefix (hid Otrunc sg) (abi_signed_arg0 l) (abi_signed_res0 s')
                  (ret_state Otrunc sg l s')).
          rewrite Hr. right. split; [reflexivity | exact Q3].
        - apply (trunc_G_fields s' fs fl sg); [| exact Q1 | exact Q2 | exact Q3 | exact Q4 | exact Q5].
          exact (G_tl l s' fs fl sg HG (tl_same_mem l s' Hm')).
Qed.

(* ========================================================================== *)
(* One instruction of a call                                                  *)
(* ========================================================================== *)

(* The rest of a step to the point of the goal, from the facts at
        hand. *)
Ltac trunc_go Hl :=
        split; [assumption |];
        split; [assumption |];
        split; [assumption |];
        split; [cbn [trunc_mk]; rewrite (proj1 Hl); assumption |];
        cbn [trunc_pt]; regs_after Hl.

Lemma trunc_step l sg k s fs fl :
        trunc_rc l sg k s fs fl ->
                forall n b, exists s',
                outcome (rv64d.try_step n b) s (res_val false s')
                /\ ((exists k', (k < k')%nat /\ trunc_rc l sg k' s' fs fl)
                    \/ RET Otrunc l sg s s' fs fl).
Proof.
        intros Hr n b. pose proof (trunc_rc_le _ _ _ _ _ _ Hr) as Hk.
        pose proof Hr as (Hx & Hb & Hpc & Hm & Hp).
        pose proof Hx as (H0 & He & HG & Harg).
        pose proof Hb as (Hc & Ha & Hra).
        pose proof (trunc_words s (trunc_rc_code _ _ _ _ _ _ Hr)) as
                (M0 & M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8 & M9 & M10 & M11 & M12 & M13).
        pose proof (trunc_sa0 l) as (_ & RA).
        destruct k as [| k].
        { (* truncate + 0: lui t0 *)
          cbn [trunc_pc trunc_pt trunc_mk] in Hpc, Hp, Hm.
          pose proof (trunc_a0_tk l s Hp) as X10.
          destruct (truncate_0 n b s Hc Hpc M0) as (s' & Ho & Hl & Hpc' & X5').
          pose proof (trunc_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
          exists s'. split; [exact Ho |]. left. exists 1%nat. split; [lia |]. trunc_go Hl. }
        destruct k as [| k].
        { (* truncate + 4: addi t0, t0, 0 *)
          cbn [trunc_pc trunc_pt trunc_mk] in Hpc, Hp, Hm. destruct Hp as (X5 & X10).
          destruct (truncate_1 n b s _ Hc Hpc X5 M1) as (s' & Ho & Hl & Hpc' & X5').
          pose proof (trunc_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
          exists s'. split; [exact Ho |]. left. exists 2%nat. split; [lia |]. trunc_go Hl. }
        destruct k as [| k].
        { (* truncate + 8: lw t1, 0(t0) *)
          cbn [trunc_pc trunc_pt trunc_mk] in Hpc, Hp, Hm. destruct Hp as (X5 & X10).
          destruct (truncate_2 n b s (w l 0) Hc Hpc X5 (trunc_ld l s 0x100000 0 eq_refl Hm)
                  (trunc_w_range l 0) M2) as (s' & Ho & Hl & Hpc' & X6').
          change (reg T.x6 (trunc_sx (w l 0)) s') in X6'.
          pose proof (trunc_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
          exists s'. split; [exact Ho |]. left. exists 3%nat. split; [lia |]. trunc_go Hl. }
        destruct k as [| k].
        { (* truncate + 12: addi t2, zero, 1 *)
          cbn [trunc_pc trunc_pt trunc_mk] in Hpc, Hp, Hm. destruct Hp as (X5 & X6 & X10).
          destruct (truncate_3 n b s Hc Hpc M3) as (s' & Ho & Hl & Hpc' & X7').
          pose proof (trunc_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
          exists s'. split; [exact Ho |]. left. exists 4%nat. split; [lia |]. trunc_go Hl. }
        destruct k as [| k].
        { (* truncate + 16: bne t1, t2 *)
          cbn [trunc_pc trunc_pt trunc_mk] in Hpc, Hp, Hm. destruct Hp as (X5 & X6 & X7 & X10).
          destruct (Z.eq_dec (w l 0) 1) as [E | E].
          - destruct (truncate_4_n n b s _ _ Hc Hpc X6 X7 (trunc_sx_eq1 _ E) M4) as (s' & Ho & Hl & Hpc').
            pose proof (trunc_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
            exists s'. split; [exact Ho |]. left. exists 5%nat. split; [lia |]. trunc_go Hl.
          - destruct (truncate_4_t n b s _ _ Hc Hpc X6 X7 (trunc_sx_ne1 _ (trunc_w_range l 0) E) M4)
                    as (s' & Ho & Hl & Hpc').
            pose proof (trunc_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
            exists s'. split; [exact Ho |]. left. exists 12%nat. split; [lia |]. trunc_go Hl. }
        destruct k as [| k].
        { (* truncate + 20: lw t1, 8(t0) *)
          cbn [trunc_pc trunc_pt trunc_mk] in Hpc, Hp, Hm. destruct Hp as (X5 & E1 & X10).
          destruct (trunc_GT l fs fl sg HG E1) as (ST & W8 & W20 & Hsb).
          pose proof (trunc_sbnd sg Hsb) as Hbd.
          destruct (truncate_5 n b s (w l 8) Hc Hpc X5 (trunc_ld l s 0x100008 8 eq_refl Hm)
                  (trunc_w_range l 8) M5) as (s' & Ho & Hl & Hpc' & X6').
          change (reg T.x6 (trunc_sx (w l 8)) s') in X6'.
          rewrite W8, trunc_sx_lo in X6' by lia.
          pose proof (trunc_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
          exists s'. split; [exact Ho |]. left. exists 6%nat. split; [lia |]. trunc_go Hl. }
        destruct k as [| k].
        { (* truncate + 24: blt a0, t1 *)
          cbn [trunc_pc trunc_pt trunc_mk] in Hpc, Hp, Hm. destruct Hp as (X5 & E1 & X6 & X10).
          destruct (trunc_GT l fs fl sg HG E1) as (ST & W8 & W20 & Hsb).
          pose proof (trunc_sbnd sg Hsb) as Hbd.
          destruct (Z_lt_le_dec (abi_signed_arg0 l) (L.st_truncate_offset sg)) as [E | E].
          - destruct (truncate_6_t n b s _ _ Hc Hpc X10 RA X6 ltac:(lia) E M6) as (s' & Ho & Hl & Hpc').
            pose proof (trunc_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
            exists s'. split; [exact Ho |]. left. exists 12%nat. split; [lia |]. trunc_go Hl.
          - destruct (truncate_6_n n b s _ _ Hc Hpc X10 RA X6 ltac:(lia) E M6) as (s' & Ho & Hl & Hpc').
            pose proof (trunc_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
            exists s'. split; [exact Ho |]. left. exists 7%nat. split; [lia |]. trunc_go Hl. }
        destruct k as [| k].
        { (* truncate + 28: lw t1, 20(t0) *)
          cbn [trunc_pc trunc_pt trunc_mk] in Hpc, Hp, Hm. destruct Hp as (X5 & E1 & E7 & X10).
          destruct (trunc_GT l fs fl sg HG E1) as (ST & W8 & W20 & Hsb).
          pose proof (trunc_sbnd sg Hsb) as Hbd.
          destruct (truncate_7 n b s (w l 20) Hc Hpc X5 (trunc_ld l s 0x100014 20 eq_refl Hm)
                  (trunc_w_range l 20) M7) as (s' & Ho & Hl & Hpc' & X6').
          change (reg T.x6 (trunc_sx (w l 20)) s') in X6'.
          rewrite W20, trunc_sx_lo in X6' by lia.
          pose proof (trunc_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
          exists s'. split; [exact Ho |]. left. exists 8%nat. split; [lia |]. trunc_go Hl. }
        destruct k as [| k].
        { (* truncate + 32: blt t1, a0 *)
          cbn [trunc_pc trunc_pt trunc_mk] in Hpc, Hp, Hm. destruct Hp as (X5 & E1 & E7 & X6 & X10).
          destruct (trunc_GT l fs fl sg HG E1) as (ST & W8 & W20 & Hsb).
          pose proof (trunc_sbnd sg Hsb) as Hbd.
          destruct (Z_lt_le_dec (L.st_dur_hi sg) (abi_signed_arg0 l)) as [E | E].
          - destruct (truncate_8_t n b s _ _ Hc Hpc X6 ltac:(lia) X10 RA E M8) as (s' & Ho & Hl & Hpc').
            pose proof (trunc_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
            exists s'. split; [exact Ho |]. left. exists 12%nat. split; [lia |]. trunc_go Hl.
          - destruct (truncate_8_n n b s _ _ Hc Hpc X6 ltac:(lia) X10 RA E M8) as (s' & Ho & Hl & Hpc').
            pose proof (trunc_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
            assert (Hok : trunc_ok l sg) by (split; [exact E1 | split; [exact E7 | exact E]]).
            exists s'. split; [exact Ho |]. left. exists 9%nat. split; [lia |]. trunc_go Hl. }
        destruct k as [| k].
        { (* truncate + 36: sw a0, 8(t0) *)
          cbn [trunc_pc trunc_pt trunc_mk] in Hpc, Hp, Hm. destruct Hp as (X5 & Hok & X10).
          destruct (truncate_9 n b s (abi_signed_arg0 l) Hc Hpc X5 X10 M9) as (s' & Ho & Hl & Hpc').
          pose proof (trunc_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
          exists s'. split; [exact Ho |]. left. exists 10%nat. split; [lia |].
          split; [assumption |]. split; [assumption |]. split; [assumption |].
          split; [| cbn [trunc_pt]; exact Hok].
          cbn [trunc_mk]. rewrite (proj1 Hl). unfold trunc_mem. rewrite <- Hm. reflexivity. }
        destruct k as [| k].
        { (* truncate + 40: addi a0, zero, 0 *)
          cbn [trunc_pc trunc_pt trunc_mk] in Hpc, Hp, Hm.
          destruct (truncate_10 n b s Hc Hpc M10) as (s' & Ho & Hl & Hpc' & X10').
          pose proof (trunc_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
          exists s'. split; [exact Ho |]. left. exists 11%nat. split; [lia |]. trunc_go Hl. }
        destruct k as [| k].
        { (* truncate + 44: jalr zero, 0(ra) *)
          cbn [trunc_pc trunc_pt trunc_mk] in Hpc, Hp, Hm.
          assert (XRA : reg T.x1 (abi_ra l) s) by (rewrite <- Hra; exact (abi_reg T.x1 s)).
          destruct (truncate_11 n b s (abi_ra l) Hc Hpc XRA (proj1 (proj2 (proj2 He))) M11)
                  as (s' & Ho & Hl & Hel & Hpc').
          exists s'. split; [exact Ho |]. right.
          exact (trunc_ret_ok l sg s s' fs fl Hr Hl Hel Hpc'). }
        destruct k as [| k].
        { (* truncate + 48: addi a0, zero, -1 *)
          cbn [trunc_pc trunc_pt trunc_mk] in Hpc, Hp, Hm.
          destruct (truncate_12 n b s Hc Hpc M12) as (s' & Ho & Hl & Hpc' & X10').
          pose proof (trunc_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
          exists s'. split; [exact Ho |]. left. exists 13%nat. split; [lia |]. trunc_go Hl. }
        destruct k as [| k].
        { (* truncate + 52: jalr zero, 0(ra) *)
          cbn [trunc_pc trunc_pt trunc_mk] in Hpc, Hp, Hm.
          assert (XRA : reg T.x1 (abi_ra l) s) by (rewrite <- Hra; exact (abi_reg T.x1 s)).
          destruct (truncate_13 n b s (abi_ra l) Hc Hpc XRA (proj1 (proj2 (proj2 He))) M13)
                  as (s' & Ho & Hl & Hel & Hpc').
          exists s'. split; [exact Ho |]. right.
          exact (trunc_ret_err l sg s s' fs fl Hr Hl Hel Hpc'). }
        lia.
Qed.

Lemma trunc_step_1 l sg k s s' fs fl :
        trunc_rc l sg k s fs fl ->
        exec_eval_step_1 s s' ->
                (exists k', (k < k')%nat /\ trunc_rc l sg k' s' fs fl)
                \/ RET Otrunc l sg s s' fs fl.
Proof.
        intros Hr. exact (proj1 (step_tla s _ (trunc_step l sg k s fs fl Hr)) s').
Qed.

(* A tick keeps the point. *)
Lemma trunc_tick l sg k s s' fs fl :
        trunc_rc l sg k s fs fl ->
        only trunc_tk s s' ->
                trunc_rc l sg k s' fs fl.
Proof.
        intros (Hx & Hb & Hpc & Hm & Hp) Hl.
        pose proof (trunc_base_only _ _ _ _ Hl Hb eq_refl eq_refl) as Hb'.
        pose proof (reg_only _ _ _ _ _ Hl Hpc eq_refl) as Hpc'.
        split; [exact Hx |]. split; [exact Hb' |]. split; [exact Hpc' |].
        split; [rewrite (proj1 Hl); exact Hm |].
        destruct k as [| k].
        - cbn [trunc_pt] in *. exact (trunc_tk_trans _ _ _ Hp Hl).
        - do 13 (destruct k as [| k];
                  [ cbn [trunc_pt] in *;
                    repeat match goal with H : _ /\ _ |- _ => destruct H end;
                    regs_after Hl | ]).
          cbn [trunc_pt] in Hp. destruct Hp.
Qed.

(* ========================================================================== *)
(* The contract                                                               *)
(* ========================================================================== *)

Definition trunc_C (l : state) (sg : L.state) (s : state) (fs : option bool) (fl : FT.log) : Prop :=
        exists k, trunc_rc l sg k s fs fl.

Definition trunc_M (l : state) (sg : L.state) (s : state) (fs : option bool) (fl : FT.log) : nat :=
        (14 - trunc_kof (_pc_addr s))%nat.

Lemma trunc_c_entry l sg fs fl :
        _pc_addr l = op_addr Otrunc ->
        E_precond e_static l ->
        G l fs fl sg ->
        L.st_arg sg = arg_of Otrunc (zt l) ->
                trunc_C l sg l fs fl.
Proof.
        intros H0 He HG Ha. exists 0%nat.
        split; [exact (conj H0 (conj He (conj HG Ha))) |].
        split; [exact (conj (proj1 (proj2 He)) (conj (abi_stepcond_refl l) eq_refl)) |].
        split; [exact (pc_reg _ _ H0) |].
        split; [reflexivity |].
        exact (only_refl _ _).
Qed.

Lemma trunc_c_in l sg s fs fl :
        trunc_C l sg s fs fl ->
                (in_sec Otrunc s \/ fop_at s <> None)
                /\ conf_default s
                /\ code_ok s
                /\ (pc_internal e_static s = true \/ _pc_addr s = op_addr Otrunc).
Proof.
        intros (k & Hr). pose proof (trunc_rc_le _ _ _ _ _ _ Hr) as Hk.
        pose proof (trunc_rc_pc _ _ _ _ _ _ Hr) as Hpc.
        pose proof (trunc_rc_code _ _ _ _ _ _ Hr) as Hco.
        destruct Hr as (_ & (Hc & _) & _).
        split; [left; exact (trunc_in_sec k s Hpc) |].
        split; [exact Hc |]. split; [exact Hco |].
        destruct k as [| k].
        - right. exact Hpc.
        - left. exact (trunc_pc_int (S k) s ltac:(lia) Hpc).
Qed.

Lemma trunc_c_lab l sg s fs fl :
        trunc_C l sg s fs fl ->
        _pc_addr s = op_addr Otrunc ->
                lab_eq l s.
Proof.
        intros (k & Hr) H. pose proof (trunc_rc_le _ _ _ _ _ _ Hr) as Hk.
        pose proof (trunc_rc_pc _ _ _ _ _ _ Hr) as Hpc.
        destruct k as [| k].
        - destruct Hr as (_ & _ & _ & _ & Hp). cbn [trunc_pt] in Hp. exact (trunc_tk_lab l s Hp).
        - exfalso. pose proof (trunc_kof_pc (S k) Hk) as E.
          rewrite <- Hpc, H in E. vm_compute in E. discriminate E.
Qed.

Lemma trunc_c_file l sg s fs fl y :
        trunc_C l sg s fs fl ->
        fop_at s = Some y ->
                fpre y s fs /\ abi_ra s <> _pc_addr s.
Proof.
        intros (k & Hr) Hy. pose proof (trunc_rc_le _ _ _ _ _ _ Hr) as Hk.
        pose proof (trunc_rc_pc _ _ _ _ _ _ Hr) as Hpc.
        rewrite (trunc_fop k s Hk Hpc) in Hy. discriminate Hy.
Qed.

Lemma trunc_c_enabled l sg s fs fl :
        trunc_C l sg s fs fl ->
        in_code s ->
                exists s', exec_eval_step_1 s s' /\ s' <> s.
Proof.
        intros (k & Hr) _. pose proof (trunc_rc_le _ _ _ _ _ _ Hr) as Hk.
        pose proof (trunc_rc_pc _ _ _ _ _ _ Hr) as Hpc.
        destruct (proj2 (step_tla s _ (trunc_step l sg k s fs fl Hr))) as (s' & H1 & Hs').
        exists s'. split; [exact H1 |]. intros ->.
        destruct Hs' as [(k' & Hlt & Hr') | Hret].
        - pose proof (trunc_rc_pc _ _ _ _ _ _ Hr') as Hpc'. rewrite Hpc in Hpc'.
          pose proof (f_equal trunc_kof Hpc') as E.
          rewrite (trunc_kof_pc k Hk), (trunc_kof_pc k' (trunc_rc_le _ _ _ _ _ _ Hr')) in E. lia.
        - destruct Hret as (Hout & _). rewrite Hpc, (trunc_in_log k Hk) in Hout. discriminate Hout.
Qed.

Lemma trunc_c_reset l sg s fs fl :
        trunc_C l sg s fs fl ->
                rec_ok fl (if Z.eqb (_pc_addr s) (op_addr Otrunc) then sg else hid Otrunc sg).
Proof.
        intros (k & (_ & _ & HG & _) & _).
        destruct (Z.eqb _ _); [exact (G_rec l fs fl sg HG) | exact (G_rec_hid Otrunc l fs fl sg HG)].
Qed.

Lemma trunc_c_step l sg s fs fl s' fs' fl' :
        trunc_C l sg s fs fl ->
        STEP s fs fl s' fs' fl' ->
        s' <> s ->
                RET Otrunc l sg s s' fs' fl'
                \/ (trunc_C l sg s' fs' fl'
                     /\ ((trunc_M l sg s' fs' fl' < trunc_M l sg s fs fl)%nat
                         \/ (exec_eval_step_2 s s' /\ trunc_M l sg s' fs' fl' = trunc_M l sg s fs fl))).
Proof.
        intros (k & Hr) (Hs1 & _) _.
        pose proof (trunc_rc_le _ _ _ _ _ _ Hr) as Hk.
        pose proof (trunc_rc_pc _ _ _ _ _ _ Hr) as Hpc.
        assert (Hin : in_code s) by (exists Otrunc; exact (trunc_in_sec k s Hpc)).
        destruct (Hs1 Hin) as ([H1 | H2] & -> & ->).
        - destruct (trunc_step_1 l sg k s s' fs fl Hr H1) as [(k' & Hlt & Hr') | Hret].
          + right. split; [exists k'; exact Hr' |]. left. unfold trunc_M.
            rewrite (trunc_rc_pc _ _ _ _ _ _ Hr'), Hpc.
            rewrite (trunc_kof_pc k' (trunc_rc_le _ _ _ _ _ _ Hr')), (trunc_kof_pc k Hk). lia.
          + left. exact Hret.
        - right. pose proof (trunc_tick l sg k s s' fs fl Hr (tick_tla s s' H2)) as Hr'.
          split; [exists k; exact Hr' |]. right. split; [exact H2 |].
          unfold trunc_M. rewrite (trunc_rc_pc _ _ _ _ _ _ Hr'), Hpc. reflexivity.
Qed.

Lemma trunc_c_move l sg s fs fl s' :
        trunc_C l sg s fs fl ->
        in_code s ->
        exec_eval_step_1 s s' ->
                _pc_addr s' <> _pc_addr s.
Proof.
        intros (k & Hr) _ H1 E. pose proof (trunc_rc_le _ _ _ _ _ _ Hr) as Hk.
        pose proof (trunc_rc_pc _ _ _ _ _ _ Hr) as Hpc.
        destruct (trunc_step_1 l sg k s s' fs fl Hr H1) as [(k' & Hlt & Hr') | Hret].
        - pose proof (trunc_rc_pc _ _ _ _ _ _ Hr') as Hpc'. rewrite Hpc, Hpc' in E.
          pose proof (f_equal trunc_kof E) as E'.
          rewrite (trunc_kof_pc k' (trunc_rc_le _ _ _ _ _ _ Hr')), (trunc_kof_pc k Hk) in E'. lia.
        - destruct Hret as (Hout & _). rewrite E, Hpc, (trunc_in_log k Hk) in Hout. discriminate Hout.
Qed.

Lemma trunc_c_abi l sg s fs fl :
        trunc_C l sg s fs fl ->
                abi_stepcond l s.
Proof.
        intros (k & _ & (_ & H & _) & _). exact H.
Qed.

Definition contract_trunc : contract Otrunc :=
        {| C := trunc_C ;
           M := trunc_M ;
           c_entry := trunc_c_entry ;
           c_in := trunc_c_in ;
           c_lab := trunc_c_lab ;
           c_file := trunc_c_file ;
           c_enabled := trunc_c_enabled ;
           c_reset := trunc_c_reset ;
           c_step := trunc_c_step ;
           c_move := trunc_c_move ;
           c_abi := trunc_c_abi |}.
