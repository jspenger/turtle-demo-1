(* SPDX-License-Identifier: NoAssertionLicense *)
(* GENERATED_BY_AI: CLAUDE_FABLE_5_2 OR OPUS_5_5 *)

(* The stages of main (thm_2_def.main_sec e_linked), generic over `code`, a
        predicate on the memory kept by `m_keep` (`keeps code`): `code_ok`
        (the code of tl_log) in the implementation, `True` in the spec.
        - m_stage code k s, k < 72: k < 63 the instruction at 0x10000 + 4k;
          m_op k = Some x (63, 66..70) the label of tl_log x; 64, 65
          getrandom; 71 exit. m_meas k s: a measure, the loop counter s1
          first.
        - m_start, m_start_exec, code_ok_init: the start of main is stage 0.
        - main_step (outcome form), m_step1, m_enabled: an instruction of
          main moves the PC, keeps the memory, ends in m_after (a stage with
          a smaller measure); m_in_main: its PC is in main.
        - m_tick: a tick keeps the stage, the measure and the memory.
        - m_call_at: E_precond at a label, given code_ok; m_call_ret: from the return
          (pc = ra, abi_stepcond, conf_default, mem_frame) stage m_ret k.
        - m_getrandom_at, m_getrandom_ret (keeps .tl_log), m_getrandom_step
          (getrandom can return), m_exit_at.
        - m_kinds, m_stage_pc, m_shown, m_out, m_lab, m_sp, m_prog. *)

Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Strings.String.

Require Import turtle.tla.TLA.
Require Import turtle.compat.sail.riscv.prelude_all.
Require Import turtle.compat.sail.riscv.lib.unsafe.extern.prelude_all.
Require Import turtle.compat.sail.riscv.lib.unsafe.libc.prelude_all.
Require Import turtle.compat.sail.riscv.lib.conf.preserve_conf.
Require Import turtle.gen.e_proof.
Require Import turtle.gen.f_proof.
Require Import turtle.gen.i_proof.
Require Import turtle.gen.j_proof.
Require Import turtle.gen.k_proof.
Require Import turtle.gen.l_proof.
Require Import turtle.demo.log.conf_default.
Require Import turtle.demo.log.tl_log_impl.
Require Import turtle.demo.log.tl_log_spec.
Require Import turtle.demo.log.thm_def.
Require Import turtle.demo.log.thm_2_def.
Require Import turtle.demo.log.gen.log_if.
Require Import turtle.demo.log.gen.log_base.
Require Import turtle.demo.log.gen.ins_main_0.
Require Import turtle.demo.log.gen.ins_main_1.
Require Import turtle.demo.log.gen.ins_main_2.
Require Import turtle.demo.log.gen.ins_main_3.
Require Import turtle.demo.log.gen.ins_main_4.
Require Import turtle.demo.log.gen.ins_main_5.
Require Import turtle.demo.log.gen.ins_main_6.
Require Import turtle.demo.log.gen.ins_main_7.
Require Import turtle.demo.log.gen.ins_main_8.
Require Import turtle.demo.log.gen.ins_main_9.
Require Import turtle.demo.log.gen.ins_main_10.
Require Import turtle.demo.log.gen.ins_main_11.
Require Import turtle.demo.log.gen.ins_main_12.
Require Import turtle.demo.log.gen.ins_main_13.
Require Import turtle.demo.log.gen.ins_main_14.
Require Import turtle.demo.log.gen.ins_main_15.
Require Import turtle.demo.log.gen.ins_main_16.
Require Import turtle.demo.log.gen.ins_main_17.

Module T := rv64d_types.

#[local] Open Scope Z_scope.

(* ========================================================================== *)
(* The memory                                                                 *)
(* ========================================================================== *)

(* The memory outside the data of tl_log and the stack frame of main. *)
Definition m_keep (s s' : state) : Prop :=
        forall a,
        in_tl (definitions.bv_unsigned a) = false ->
        ~ (0x3fffffffd0 <= definitions.bv_unsigned a < 0x4000000000) ->
                st_mem s' a = st_mem s a.

Definition keeps (code : state -> Prop) : Prop :=
        forall s s', m_keep s s' -> code s -> code s'.

Lemma only_keep l s s' :
        only l s s' ->
                m_keep s s'.
Proof.
        intros (Hm & _) a _ _. rewrite Hm. reflexivity.
Qed.

Lemma keep_low s s' a :
        m_keep s s' ->
        definitions.bv_unsigned a < 0x100000 ->
                st_mem s' a = st_mem s a.
Proof.
        intros Hk Ha. apply Hk; [| lia].
        unfold in_tl, TL. destruct (Z.leb_spec 0x100000 (definitions.bv_unsigned a)); [lia | reflexivity].
Qed.

Lemma mem_word_same a w s s' :
        0 <= a ->
        a + 4 <= 2 ^ 64 ->
        (forall b, a <= definitions.bv_unsigned b < a + 4 -> st_mem s' b = st_mem s b) ->
        mem_word a w s ->
                mem_word a w s'.
Proof.
        intros H0 H1 Hm. unfold mem_word, _mem_read. intros <-.
        f_equal. f_equal. apply map_ext_in. intros b Hb.
        change (definitions.bv_seq (definitions.Z_to_bv 64 a) (Z.of_N 4))
                with (definitions.bv_add_Z (definitions.Z_to_bv 64 a) 0
                        :: definitions.bv_add_Z (definitions.Z_to_bv 64 a) 1
                        :: definitions.bv_add_Z (definitions.Z_to_bv 64 a) 2
                        :: definitions.bv_add_Z (definitions.Z_to_bv 64 a) 3
                        :: nil) in Hb.
        apply Hm.
        destruct Hb as [<- | [<- | [<- | [<- | [ ]]]]];
                rewrite definitions.bv_add_Z_unsigned, definitions.Z_to_bv_unsigned;
                rewrite (definitions.bv_wrap_small 64 a)
                        by (unfold definitions.bv_modulus; cbn; lia);
                rewrite definitions.bv_wrap_small
                        by (unfold definitions.bv_modulus; cbn; lia);
                lia.
Qed.

Lemma init_text_same stmnts addr s s' :
        0 <= addr ->
        addr + 4 * Z.of_nat (List.length stmnts) <= 2 ^ 64 ->
        (forall b, addr <= definitions.bv_unsigned b < addr + 4 * Z.of_nat (List.length stmnts) ->
                st_mem s' b = st_mem s b) ->
        _init_s_text stmnts addr s ->
                _init_s_text stmnts addr s'.
Proof.
        revert addr. induction stmnts as [| [ins] stmnts IH]; intros addr H0 H1 Hm H.
        - exact I.
        - cbn [List.length] in H1, Hm. destruct H as (Ht & Hw). split.
          + apply IH; [lia | lia | | exact Ht]. intros b Hb. apply Hm. lia.
          + assert (Hm' : mem_word addr (definitions.bv_unsigned (_instr_to_bv ins)) s').
            { apply (mem_word_same addr _ s s' H0); [lia | | exact (instr_mem_word ins addr s Hw)].
              intros b Hb. apply Hm. lia. }
            unfold mem_word in Hm'. unfold st_mem_read. rewrite Hm'.
            apply definitions.Z_to_bv_bv_unsigned.
Qed.

Lemma src_same sec addr s s' :
        0 <= addr ->
        addr + _section_size sec <= 2 ^ 64 ->
        (forall b, addr <= definitions.bv_unsigned b < addr + _section_size sec ->
                st_mem s' b = st_mem s b) ->
        exec_init_src_1 sec addr s ->
                exec_init_src_1 sec addr s'.
Proof.
        intros H0 H1 Hm. destruct sec as [l | l]; cbn [exec_init_src_1 _section_size] in *.
        - apply init_text_same; [lia | lia |]. intros b Hb. apply Hm. lia.
        - apply init_s_data_bytes; [lia | lia | exact Hm].
Qed.

(* A section below the data of tl_log. *)
Lemma src_keep sec addr s s' :
        m_keep s s' ->
        0 <= addr ->
        addr + _section_size sec <= 0x100000 ->
        exec_init_src_1 sec addr s ->
                exec_init_src_1 sec addr s'.
Proof.
        intros Hk H0 H1. apply src_same; [lia | lia |].
        intros b Hb. apply (keep_low s s' b Hk). lia.
Qed.

Lemma code_ok_keep s s' :
        m_keep s s' ->
        code_ok s ->
                code_ok s'.
Proof.
        intros Hk (H1 & H2 & H3 & H4 & H5 & H6).
        assert (S1 : _section_size (tl_log_setup_sec e_static) = 220) by (vm_compute; reflexivity).
        assert (S2 : _section_size (tl_log_append_sec e_static) = 260) by (vm_compute; reflexivity).
        assert (S3 : _section_size (tl_log_read_sec e_static) = 96) by (vm_compute; reflexivity).
        assert (S4 : _section_size (tl_log_truncate_prefix_sec e_static) = 56) by (vm_compute; reflexivity).
        assert (S5 : _section_size (tl_log_flush_sec e_static) = 232) by (vm_compute; reflexivity).
        assert (S6 : _section_size (tl_log_stat_sec e_static) = 84) by (vm_compute; reflexivity).
        split; [apply (src_keep _ _ s s' Hk); [lia | rewrite S1; lia | exact H1] |].
        split; [apply (src_keep _ _ s s' Hk); [lia | rewrite S2; lia | exact H2] |].
        split; [apply (src_keep _ _ s s' Hk); [lia | rewrite S3; lia | exact H3] |].
        split; [apply (src_keep _ _ s s' Hk); [lia | rewrite S4; lia | exact H4] |].
        split; [apply (src_keep _ _ s s' Hk); [lia | rewrite S5; lia | exact H5] |].
        apply (src_keep _ _ s s' Hk); [lia | rewrite S6; lia | exact H6].
Qed.

Lemma main_size :
        _section_size (main_sec e_linked) = 252.
Proof.
        vm_compute. reflexivity.
Qed.

(* The conf, main and `code`. *)
Definition prog (code : state -> Prop) (s : state) : Prop :=
        conf_default s
        /\ exec_init_src_1 (main_sec e_linked) (e_linked "main"%string) s
        /\ code s.

Lemma prog_keep code (Hc : keeps code) s s' :
        m_keep s s' ->
        conf_default s' ->
        prog code s ->
                prog code s'.
Proof.
        intros Hk Hi (_ & Hm & Hx).
        split; [exact Hi |].
        split; [| exact (Hc s s' Hk Hx)].
        change (e_linked "main"%string) with 0x10000 in *.
        apply (src_keep _ _ s s' Hk); [lia | rewrite main_size; lia | exact Hm].
Qed.

Lemma conf_only_elp l s s' :
        forallb (fun r => negb (reg_in l r)) preserve_conf_regs_elp = true ->
        only l s s' ->
        T.register_lookup (T.R_bitvector_1 T.elp) (st_regs s') = Values.mword_of_int 0 ->
        conf_default s ->
                conf_default s'.
Proof.
        intros Hl Ho He Hi. apply (conf_keep s s'); [| exact Hi].
        apply (preserve_conf_only_elp l s s' Hl Ho). rewrite He. symmetry.
        destruct Hi as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E0 & _). exact E0.
Qed.

Lemma prog_only code (Hc : keeps code) l s s' :
        only l s s' ->
        forallb (fun r => negb (reg_in l r)) preserve_conf_regs = true ->
        prog code s ->
                prog code s'.
Proof.
        intros Ho Hl Hp. apply (prog_keep code Hc s s' (only_keep l s s' Ho)); [| exact Hp].
        exact (conf_default_only l s s' Hl Ho (proj1 Hp)).
Qed.

Lemma prog_only_elp code (Hc : keeps code) l s s' :
        only l s s' ->
        forallb (fun r => negb (reg_in l r)) preserve_conf_regs_elp = true ->
        T.register_lookup (T.R_bitvector_1 T.elp) (st_regs s') = Values.mword_of_int 0 ->
        prog code s ->
                prog code s'.
Proof.
        intros Ho Hl He Hp. apply (prog_keep code Hc s s' (only_keep l s s' Ho)); [| exact Hp].
        exact (conf_only_elp l s s' Hl Ho He (proj1 Hp)).
Qed.

(* ========================================================================== *)
(* Regs                                                                       *)
(* ========================================================================== *)

Lemma reg_pc_ne a a' s s' :
        reg T.PC a s ->
        reg T.PC a' s' ->
        0 <= a < 2 ^ 64 ->
        0 <= a' < 2 ^ 64 ->
        a' <> a ->
                _pc_addr s' <> _pc_addr s.
Proof.
        intros Hpc Hpc' Ha Ha' Hne. rewrite (reg_pc _ _ Hpc Ha), (reg_pc _ _ Hpc' Ha'). exact Hne.
Qed.

Lemma eq_mod r s v :
        _state_regs_to_z s r = v ->
                _state_regs_to_z s r mod 2 ^ 64 = v mod 2 ^ 64.
Proof.
        intros ->. reflexivity.
Qed.

Lemma ne_mod r s v :
        _state_regs_to_z s r <> v ->
        0 <= v < 2 ^ 64 ->
                _state_regs_to_z s r mod 2 ^ 64 <> v mod 2 ^ 64.
Proof.
        intros Hn Hv. pose proof (abi_range r s).
        rewrite !Z.mod_small by lia. exact Hn.
Qed.

Lemma mem_any a s :
        _mem_read (st_mem s) (definitions.Z_to_bv 64 a) 4
                = definitions.Z_to_bv 32
                        (definitions.bv_unsigned (_mem_read (st_mem s) (definitions.Z_to_bv 64 a) 4)).
Proof.
        symmetry. apply definitions.Z_to_bv_bv_unsigned.
Qed.

Lemma land_cnt x s r :
        0 <= x ->
        reg r (Z.land x 1023) s ->
                0 <= _state_regs_to_z s r <= 1023.
Proof.
        intros Hx Hr.
        assert (E0 : Z.land x 1023 = x mod 1024).
        { change 1023 with (Z.ones 10). rewrite Z.land_ones by lia. reflexivity. }
        rewrite E0 in Hr. pose proof (Z.mod_pos_bound x 1024 ltac:(lia)).
        rewrite (reg_abi _ _ _ Hr) by lia. lia.
Qed.

Lemma cnt_keep s s' :
        abi_stepcond s s' ->
                _state_regs_to_z s' T.x9 = _state_regs_to_z s T.x9.
Proof.
        intros (Hr & _).
        exact (reg_abi _ _ _ (reg_preserved T.x9 _ s s' Hr eq_refl (abi_reg T.x9 s)) (abi_range T.x9 s)).
Qed.

Ltac rewrite_regs :=
        repeat match goal with
                | H : reg ?r ?v ?s |- context [_state_regs_to_z ?s ?r] =>
                        rewrite (reg_abi r v s H ltac:(lia))
                end.

Ltac rewrite_regs_in H :=
        repeat match goal with
                | R : reg ?r ?v ?s |- _ =>
                        lazymatch type of H with
                                | context [_state_regs_to_z s r] =>
                                        rewrite (reg_abi r v s R ltac:(lia)) in H
                                end
                end.

(* ========================================================================== *)
(* The stages                                                                 *)
(* ========================================================================== *)

(* The words of main. *)
Definition m_word (k : nat) : Z :=
        (match k with
                | 0%nat => 4244701459
                | 1%nat => 69815
                | 2%nat => 32999
                | 3%nat => 235213411
                | 4%nat => 66835
                | 5%nat => 8390035
                | 6%nat => 1555
                | 7%nat => 86199
                | 8%nat => 536903911
                | 9%nat => 8389267
                | 10%nat => 206902371
                | 11%nat => 74883
                | 12%nat => 1073018003
                | 13%nat => 168069219
                | 14%nat => 4294214803
                | 15%nat => 66835
                | 16%nat => 8390035
                | 17%nat => 1555
                | 18%nat => 86199
                | 19%nat => 536903911
                | 20%nat => 8389267
                | 21%nat => 139796067
                | 22%nat => 74371
                | 23%nat => 7533203
                | 24%nat => 1049363
                | 25%nat => 40011875
                | 26%nat => 2097939
                | 27%nat => 73564771
                | 28%nat => 3146515
                | 29%nat => 73566307
                | 30%nat => 4195091
                | 31%nat => 73567331
                | 32%nat => 66835
                | 33%nat => 8390035
                | 34%nat => 69815
                | 35%nat => 1073774823
                | 36%nat => 4200591471
                | 37%nat => 8455443
                | 38%nat => 8390035
                | 39%nat => 4269571
                | 40%nat => 1073116691
                | 41%nat => 73911
                | 42%nat => 2147516647
                | 43%nat => 4171231343
                | 44%nat => 4269315
                | 45%nat => 1073050899
                | 46%nat => 73911
                | 47%nat => 3221258471
                | 48%nat => 4150259823
                | 49%nat => 73911
                | 50%nat => 32999
                | 51%nat => 33886819
                | 52%nat => 4133482607
                | 53%nat => 16844051
                | 54%nat => 73911
                | 55%nat => 1073774823
                | 56%nat => 4116705391
                | 57%nat => 1299
                | 58%nat => 86199
                | 59%nat => 268468455
                | 60%nat => 1049875
                | 61%nat => 86199
                | 62%nat => 268468455
                | _ => 0
                end)%Z.

Definition m_pc (k : nat) : Z :=
        (match k with
                | 0%nat => 0x10000
                | 1%nat => 0x10004
                | 2%nat => 0x10008
                | 3%nat => 0x1000c
                | 4%nat => 0x10010
                | 5%nat => 0x10014
                | 6%nat => 0x10018
                | 7%nat => 0x1001c
                | 8%nat => 0x10020
                | 9%nat => 0x10024
                | 10%nat => 0x10028
                | 11%nat => 0x1002c
                | 12%nat => 0x10030
                | 13%nat => 0x10034
                | 14%nat => 0x10038
                | 15%nat => 0x1003c
                | 16%nat => 0x10040
                | 17%nat => 0x10044
                | 18%nat => 0x10048
                | 19%nat => 0x1004c
                | 20%nat => 0x10050
                | 21%nat => 0x10054
                | 22%nat => 0x10058
                | 23%nat => 0x1005c
                | 24%nat => 0x10060
                | 25%nat => 0x10064
                | 26%nat => 0x10068
                | 27%nat => 0x1006c
                | 28%nat => 0x10070
                | 29%nat => 0x10074
                | 30%nat => 0x10078
                | 31%nat => 0x1007c
                | 32%nat => 0x10080
                | 33%nat => 0x10084
                | 34%nat => 0x10088
                | 35%nat => 0x1008c
                | 36%nat => 0x10090
                | 37%nat => 0x10094
                | 38%nat => 0x10098
                | 39%nat => 0x1009c
                | 40%nat => 0x100a0
                | 41%nat => 0x100a4
                | 42%nat => 0x100a8
                | 43%nat => 0x100ac
                | 44%nat => 0x100b0
                | 45%nat => 0x100b4
                | 46%nat => 0x100b8
                | 47%nat => 0x100bc
                | 48%nat => 0x100c0
                | 49%nat => 0x100c4
                | 50%nat => 0x100c8
                | 51%nat => 0x100cc
                | 52%nat => 0x100d0
                | 53%nat => 0x100d4
                | 54%nat => 0x100d8
                | 55%nat => 0x100dc
                | 56%nat => 0x100e0
                | 57%nat => 0x100e4
                | 58%nat => 0x100e8
                | 59%nat => 0x100ec
                | 60%nat => 0x100f0
                | 61%nat => 0x100f4
                | 62%nat => 0x100f8
                | 63%nat => 0x11000
                | 64%nat => 0x15200
                | 65%nat => 0x15200
                | 66%nat => 0x11400
                | 67%nat => 0x11800
                | 68%nat => 0x11c00
                | 69%nat => 0x12000
                | 70%nat => 0x12400
                | 71%nat => 0x15100
                | _ => 0
                end)%Z.

(* What the steps from stage `k` need: sp, s1 in the loop, the arguments. *)
Definition m_regs (k : nat) (s : state) : Prop :=
        (match k with
                | 0%nat => reg T.x2 0x4000000000 s
                | 1%nat => reg T.x2 0x3fffffffd0 s
                | 2%nat => reg T.x2 0x3fffffffd0 s
                        /\ reg T.x1 0x11000 s
                | 3%nat => reg T.x2 0x3fffffffd0 s
                | 4%nat => reg T.x2 0x3fffffffd0 s
                | 5%nat => reg T.x2 0x3fffffffd0 s
                        /\ reg T.x10 0x3fffffffd0 s
                | 6%nat => reg T.x2 0x3fffffffd0 s
                        /\ reg T.x10 0x3fffffffd0 s
                        /\ reg T.x11 0x8 s
                | 7%nat => reg T.x2 0x3fffffffd0 s
                        /\ reg T.x10 0x3fffffffd0 s
                        /\ reg T.x11 0x8 s
                        /\ reg T.x12 0x0 s
                | 8%nat => reg T.x2 0x3fffffffd0 s
                        /\ reg T.x10 0x3fffffffd0 s
                        /\ reg T.x11 0x8 s
                        /\ reg T.x12 0x0 s
                        /\ reg T.x1 0x15000 s
                | 9%nat => reg T.x2 0x3fffffffd0 s
                | 10%nat => reg T.x2 0x3fffffffd0 s
                        /\ reg T.x5 0x8 s
                | 11%nat => reg T.x2 0x3fffffffd0 s
                | 12%nat => reg T.x2 0x3fffffffd0 s
                | 13%nat => reg T.x2 0x3fffffffd0 s
                        /\ 0 <= _state_regs_to_z s T.x9 <= 1023
                | 14%nat => reg T.x2 0x3fffffffd0 s
                        /\ 1 <= _state_regs_to_z s T.x9 <= 1023
                | 15%nat => reg T.x2 0x3fffffffd0 s
                        /\ 0 <= _state_regs_to_z s T.x9 <= 1023
                | 16%nat => reg T.x2 0x3fffffffd0 s
                        /\ 0 <= _state_regs_to_z s T.x9 <= 1023
                        /\ reg T.x10 0x3fffffffd0 s
                | 17%nat => reg T.x2 0x3fffffffd0 s
                        /\ 0 <= _state_regs_to_z s T.x9 <= 1023
                        /\ reg T.x10 0x3fffffffd0 s
                        /\ reg T.x11 0x8 s
                | 18%nat => reg T.x2 0x3fffffffd0 s
                        /\ 0 <= _state_regs_to_z s T.x9 <= 1023
                        /\ reg T.x10 0x3fffffffd0 s
                        /\ reg T.x11 0x8 s
                        /\ reg T.x12 0x0 s
                | 19%nat => reg T.x2 0x3fffffffd0 s
                        /\ 0 <= _state_regs_to_z s T.x9 <= 1023
                        /\ reg T.x10 0x3fffffffd0 s
                        /\ reg T.x11 0x8 s
                        /\ reg T.x12 0x0 s
                        /\ reg T.x1 0x15000 s
                | 20%nat => reg T.x2 0x3fffffffd0 s
                        /\ 0 <= _state_regs_to_z s T.x9 <= 1023
                | 21%nat => reg T.x2 0x3fffffffd0 s
                        /\ 0 <= _state_regs_to_z s T.x9 <= 1023
                        /\ reg T.x5 0x8 s
                | 22%nat => reg T.x2 0x3fffffffd0 s
                        /\ 0 <= _state_regs_to_z s T.x9 <= 1023
                | 23%nat => reg T.x2 0x3fffffffd0 s
                        /\ 0 <= _state_regs_to_z s T.x9 <= 1023
                | 24%nat => reg T.x2 0x3fffffffd0 s
                        /\ 0 <= _state_regs_to_z s T.x9 <= 1023
                | 25%nat => reg T.x2 0x3fffffffd0 s
                        /\ 0 <= _state_regs_to_z s T.x9 <= 1023
                        /\ reg T.x6 0x1 s
                | 26%nat => reg T.x2 0x3fffffffd0 s
                        /\ 0 <= _state_regs_to_z s T.x9 <= 1023
                | 27%nat => reg T.x2 0x3fffffffd0 s
                        /\ 0 <= _state_regs_to_z s T.x9 <= 1023
                        /\ reg T.x6 0x2 s
                | 28%nat => reg T.x2 0x3fffffffd0 s
                        /\ 0 <= _state_regs_to_z s T.x9 <= 1023
                | 29%nat => reg T.x2 0x3fffffffd0 s
                        /\ 0 <= _state_regs_to_z s T.x9 <= 1023
                        /\ reg T.x6 0x3 s
                | 30%nat => reg T.x2 0x3fffffffd0 s
                        /\ 0 <= _state_regs_to_z s T.x9 <= 1023
                | 31%nat => reg T.x2 0x3fffffffd0 s
                        /\ 0 <= _state_regs_to_z s T.x9 <= 1023
                        /\ reg T.x6 0x4 s
                | 32%nat => reg T.x2 0x3fffffffd0 s
                        /\ 0 <= _state_regs_to_z s T.x9 <= 1023
                | 33%nat => reg T.x2 0x3fffffffd0 s
                        /\ 0 <= _state_regs_to_z s T.x9 <= 1023
                        /\ reg T.x10 0x3fffffffd0 s
                | 34%nat => reg T.x2 0x3fffffffd0 s
                        /\ 0 <= _state_regs_to_z s T.x9 <= 1023
                        /\ reg T.x10 0x3fffffffd0 s
                        /\ reg T.x11 0x8 s
                | 35%nat => reg T.x2 0x3fffffffd0 s
                        /\ 0 <= _state_regs_to_z s T.x9 <= 1023
                        /\ reg T.x10 0x3fffffffd0 s
                        /\ reg T.x11 0x8 s
                        /\ reg T.x1 0x11000 s
                | 36%nat => reg T.x2 0x3fffffffd0 s
                        /\ 0 <= _state_regs_to_z s T.x9 <= 1023
                | 37%nat => reg T.x2 0x3fffffffd0 s
                        /\ 0 <= _state_regs_to_z s T.x9 <= 1023
                | 38%nat => reg T.x2 0x3fffffffd0 s
                        /\ 0 <= _state_regs_to_z s T.x9 <= 1023
                        /\ reg T.x10 0x3fffffffd8 s
                | 39%nat => reg T.x2 0x3fffffffd0 s
                        /\ 0 <= _state_regs_to_z s T.x9 <= 1023
                        /\ reg T.x10 0x3fffffffd8 s
                        /\ reg T.x11 0x8 s
                | 40%nat => reg T.x2 0x3fffffffd0 s
                        /\ 0 <= _state_regs_to_z s T.x9 <= 1023
                        /\ reg T.x10 0x3fffffffd8 s
                        /\ reg T.x11 0x8 s
                | 41%nat => reg T.x2 0x3fffffffd0 s
                        /\ 0 <= _state_regs_to_z s T.x9 <= 1023
                        /\ reg T.x10 0x3fffffffd8 s
                        /\ reg T.x11 0x8 s
                | 42%nat => reg T.x2 0x3fffffffd0 s
                        /\ 0 <= _state_regs_to_z s T.x9 <= 1023
                        /\ reg T.x10 0x3fffffffd8 s
                        /\ reg T.x11 0x8 s
                        /\ reg T.x1 0x12000 s
                | 43%nat => reg T.x2 0x3fffffffd0 s
                        /\ 0 <= _state_regs_to_z s T.x9 <= 1023
                | 44%nat => reg T.x2 0x3fffffffd0 s
                        /\ 0 <= _state_regs_to_z s T.x9 <= 1023
                | 45%nat => reg T.x2 0x3fffffffd0 s
                        /\ 0 <= _state_regs_to_z s T.x9 <= 1023
                | 46%nat => reg T.x2 0x3fffffffd0 s
                        /\ 0 <= _state_regs_to_z s T.x9 <= 1023
                | 47%nat => reg T.x2 0x3fffffffd0 s
                        /\ 0 <= _state_regs_to_z s T.x9 <= 1023
                        /\ reg T.x1 0x12000 s
                | 48%nat => reg T.x2 0x3fffffffd0 s
                        /\ 0 <= _state_regs_to_z s T.x9 <= 1023
                | 49%nat => reg T.x2 0x3fffffffd0 s
                        /\ 0 <= _state_regs_to_z s T.x9 <= 1023
                | 50%nat => reg T.x2 0x3fffffffd0 s
                        /\ 0 <= _state_regs_to_z s T.x9 <= 1023
                        /\ reg T.x1 0x12000 s
                | 51%nat => reg T.x2 0x3fffffffd0 s
                        /\ 0 <= _state_regs_to_z s T.x9 <= 1023
                | 52%nat => reg T.x2 0x3fffffffd0 s
                        /\ 0 <= _state_regs_to_z s T.x9 <= 1023
                | 53%nat => reg T.x2 0x3fffffffd0 s
                        /\ 0 <= _state_regs_to_z s T.x9 <= 1023
                | 54%nat => reg T.x2 0x3fffffffd0 s
                        /\ 0 <= _state_regs_to_z s T.x9 <= 1023
                        /\ reg T.x10 0x3fffffffe0 s
                | 55%nat => reg T.x2 0x3fffffffd0 s
                        /\ 0 <= _state_regs_to_z s T.x9 <= 1023
                        /\ reg T.x10 0x3fffffffe0 s
                        /\ reg T.x1 0x12000 s
                | 56%nat => reg T.x2 0x3fffffffd0 s
                        /\ 0 <= _state_regs_to_z s T.x9 <= 1023
                | 57%nat => reg T.x2 0x3fffffffd0 s
                | 58%nat => reg T.x2 0x3fffffffd0 s
                | 59%nat => reg T.x2 0x3fffffffd0 s
                        /\ reg T.x1 0x15000 s
                | 60%nat => reg T.x2 0x3fffffffd0 s
                | 61%nat => reg T.x2 0x3fffffffd0 s
                | 62%nat => reg T.x2 0x3fffffffd0 s
                        /\ reg T.x1 0x15000 s
                | 63%nat => reg T.x2 0x3fffffffd0 s
                        /\ reg T.x1 0x1000c s
                | 64%nat => reg T.x2 0x3fffffffd0 s
                        /\ reg T.x10 0x3fffffffd0 s
                        /\ reg T.x11 0x8 s
                        /\ reg T.x12 0x0 s
                        /\ reg T.x1 0x10024 s
                | 65%nat => reg T.x2 0x3fffffffd0 s
                        /\ 0 <= _state_regs_to_z s T.x9 <= 1023
                        /\ reg T.x10 0x3fffffffd0 s
                        /\ reg T.x11 0x8 s
                        /\ reg T.x12 0x0 s
                        /\ reg T.x1 0x10050 s
                | 66%nat => reg T.x2 0x3fffffffd0 s
                        /\ 0 <= _state_regs_to_z s T.x9 <= 1023
                        /\ reg T.x10 0x3fffffffd0 s
                        /\ reg T.x11 0x8 s
                        /\ reg T.x1 0x10090 s
                | 67%nat => reg T.x2 0x3fffffffd0 s
                        /\ 0 <= _state_regs_to_z s T.x9 <= 1023
                        /\ reg T.x10 0x3fffffffd8 s
                        /\ reg T.x11 0x8 s
                        /\ reg T.x1 0x100ac s
                | 68%nat => reg T.x2 0x3fffffffd0 s
                        /\ 0 <= _state_regs_to_z s T.x9 <= 1023
                        /\ reg T.x1 0x100c0 s
                | 69%nat => reg T.x2 0x3fffffffd0 s
                        /\ 0 <= _state_regs_to_z s T.x9 <= 1023
                        /\ reg T.x1 0x100cc s
                | 70%nat => reg T.x2 0x3fffffffd0 s
                        /\ 0 <= _state_regs_to_z s T.x9 <= 1023
                        /\ reg T.x10 0x3fffffffe0 s
                        /\ reg T.x1 0x100e0 s
                | 71%nat => reg T.x2 0x3fffffffd0 s
                | _ => False
                end)%Z.

Definition m_stage (code : state -> Prop) (k : nat) (s : state) : Prop :=
        prog code s
        /\ reg T.PC (m_pc k) s
        /\ m_regs k s.

(* The measure: 26 per round of the loop, and the steps left in a round. *)
Definition m_cnt (k : nat) (s : state) : Z :=
        (match k with
                | 14%nat => _state_regs_to_z s T.x9 - 1
                | 13%nat => _state_regs_to_z s T.x9
                | 15%nat => _state_regs_to_z s T.x9
                | 16%nat => _state_regs_to_z s T.x9
                | 17%nat => _state_regs_to_z s T.x9
                | 18%nat => _state_regs_to_z s T.x9
                | 19%nat => _state_regs_to_z s T.x9
                | 20%nat => _state_regs_to_z s T.x9
                | 21%nat => _state_regs_to_z s T.x9
                | 22%nat => _state_regs_to_z s T.x9
                | 23%nat => _state_regs_to_z s T.x9
                | 24%nat => _state_regs_to_z s T.x9
                | 25%nat => _state_regs_to_z s T.x9
                | 26%nat => _state_regs_to_z s T.x9
                | 27%nat => _state_regs_to_z s T.x9
                | 28%nat => _state_regs_to_z s T.x9
                | 29%nat => _state_regs_to_z s T.x9
                | 30%nat => _state_regs_to_z s T.x9
                | 31%nat => _state_regs_to_z s T.x9
                | 32%nat => _state_regs_to_z s T.x9
                | 33%nat => _state_regs_to_z s T.x9
                | 34%nat => _state_regs_to_z s T.x9
                | 35%nat => _state_regs_to_z s T.x9
                | 36%nat => _state_regs_to_z s T.x9
                | 37%nat => _state_regs_to_z s T.x9
                | 38%nat => _state_regs_to_z s T.x9
                | 39%nat => _state_regs_to_z s T.x9
                | 40%nat => _state_regs_to_z s T.x9
                | 41%nat => _state_regs_to_z s T.x9
                | 42%nat => _state_regs_to_z s T.x9
                | 43%nat => _state_regs_to_z s T.x9
                | 44%nat => _state_regs_to_z s T.x9
                | 45%nat => _state_regs_to_z s T.x9
                | 46%nat => _state_regs_to_z s T.x9
                | 47%nat => _state_regs_to_z s T.x9
                | 48%nat => _state_regs_to_z s T.x9
                | 49%nat => _state_regs_to_z s T.x9
                | 50%nat => _state_regs_to_z s T.x9
                | 51%nat => _state_regs_to_z s T.x9
                | 52%nat => _state_regs_to_z s T.x9
                | 53%nat => _state_regs_to_z s T.x9
                | 54%nat => _state_regs_to_z s T.x9
                | 55%nat => _state_regs_to_z s T.x9
                | 56%nat => _state_regs_to_z s T.x9
                | 65%nat => _state_regs_to_z s T.x9
                | 66%nat => _state_regs_to_z s T.x9
                | 67%nat => _state_regs_to_z s T.x9
                | 68%nat => _state_regs_to_z s T.x9
                | 69%nat => _state_regs_to_z s T.x9
                | 70%nat => _state_regs_to_z s T.x9
                | _ => 0
                end)%Z.

Definition m_left (k : nat) : Z :=
        (match k with
                | 0%nat => 26642
                | 1%nat => 26641
                | 2%nat => 26640
                | 3%nat => 26638
                | 4%nat => 26637
                | 5%nat => 26636
                | 6%nat => 26635
                | 7%nat => 26634
                | 8%nat => 26633
                | 9%nat => 26631
                | 10%nat => 26630
                | 11%nat => 26629
                | 12%nat => 26628
                | 13%nat => 4
                | 14%nat => 29
                | 15%nat => 28
                | 16%nat => 27
                | 17%nat => 26
                | 18%nat => 25
                | 19%nat => 24
                | 20%nat => 22
                | 21%nat => 21
                | 22%nat => 20
                | 23%nat => 19
                | 24%nat => 18
                | 25%nat => 17
                | 26%nat => 16
                | 27%nat => 15
                | 28%nat => 14
                | 29%nat => 13
                | 30%nat => 12
                | 31%nat => 11
                | 32%nat => 10
                | 33%nat => 9
                | 34%nat => 8
                | 35%nat => 7
                | 36%nat => 5
                | 37%nat => 12
                | 38%nat => 11
                | 39%nat => 10
                | 40%nat => 9
                | 41%nat => 8
                | 42%nat => 7
                | 43%nat => 5
                | 44%nat => 10
                | 45%nat => 9
                | 46%nat => 8
                | 47%nat => 7
                | 48%nat => 5
                | 49%nat => 9
                | 50%nat => 8
                | 51%nat => 6
                | 52%nat => 5
                | 53%nat => 9
                | 54%nat => 8
                | 55%nat => 7
                | 56%nat => 5
                | 57%nat => 3
                | 58%nat => 2
                | 59%nat => 1
                | 60%nat => 3
                | 61%nat => 2
                | 62%nat => 1
                | 63%nat => 26639
                | 64%nat => 26632
                | 65%nat => 23
                | 66%nat => 6
                | 67%nat => 6
                | 68%nat => 6
                | 69%nat => 7
                | 70%nat => 6
                | 71%nat => 0
                | _ => 0
                end)%Z.

Definition m_val (k : nat) (s : state) : Z :=
        m_cnt k s * 26 + m_left k.

Definition m_meas (k : nat) (s : state) : nat :=
        Z.to_nat (m_val k s).

(* The call of tl_log at stage `k`. *)
Definition m_op (k : nat) : option op :=
        match k with
                | 63%nat => Some Osetup
                | 66%nat => Some Oappend
                | 67%nat => Some Oread
                | 68%nat => Some Otrunc
                | 69%nat => Some Oflush
                | 70%nat => Some Ostat
                | _ => None
                end.

(* The stage after the return of a call. *)
Definition m_ret (k : nat) : nat :=
        match k with
                | 63%nat => 3
                | 64%nat => 9
                | 65%nat => 20
                | 66%nat => 36
                | 67%nat => 43
                | 68%nat => 48
                | 69%nat => 51
                | 70%nat => 56
                | _ => 0
                end.

Definition m_after (code : state -> Prop) (k : nat) (s s' : state) : Prop :=
        exists k',
        (k' < 72)%nat
        /\ (m_meas k' s' < m_meas k s)%nat
        /\ m_stage code k' s'.

Definition m_moves (code : state -> Prop) (k : nat) (s : state) : Prop :=
        forall n b, exists s',
        outcome (rv64d.try_step n b) s (res_val false s')
        /\ _pc_addr s' <> _pc_addr s
        /\ st_mem s' = st_mem s
        /\ m_after code k s s'.

Lemma main_code_word k s :
        (k < 63)%nat ->
        exec_init_src_1 (main_sec e_linked) (e_linked "main"%string) s ->
                mem_word (m_pc k) (m_word k) s.
Proof.
        intros Hk H.
        let l := eval vm_compute in (main_sec e_linked) in
        change (main_sec e_linked) with l in H.
        change (e_linked "main"%string) with 0x10000 in H.
        cbn [exec_init_src_1 _init_s_text] in H.
        repeat match goal with Hc : _ /\ _ |- _ => destruct Hc end.
        repeat match goal with Hw : st_mem_read _ _ 4 = _instr_to_bv _ |- _ => instr_word Hw end.
        do 63 (destruct k as [| k]; [cbn [m_pc m_word]; assumption |]).
        lia.
Qed.

Lemma m_pc_range k :
        0 <= m_pc k <= 0x15200.
Proof.
        do 72 (destruct k as [| k]; [cbn [m_pc]; lia |]). cbn [m_pc]. lia.
Qed.

Lemma m_pc_main k :
        (k < 63)%nat ->
                m_pc k = 0x10000 + 4 * Z.of_nat k.
Proof.
        intros Hk. do 63 (destruct k as [| k]; [reflexivity |]). lia.
Qed.

Lemma m_stage_pc code k s :
        m_stage code k s ->
                _pc_addr s = m_pc k.
Proof.
        intros (_ & Hpc & _). apply (reg_pc _ _ Hpc). pose proof (m_pc_range k). lia.
Qed.

Lemma m_prog code k s :
        m_stage code k s ->
                conf_default s
                /\ exec_init_src_1 (main_sec e_linked) (e_linked "main"%string) s
                /\ code s.
Proof.
        intros (Hp & _). exact Hp.
Qed.

(* ========================================================================== *)
(* The instructions of main                                                   *)
(* ========================================================================== *)

Ltac regs_tac Hl :=
        repeat match goal with |- _ /\ _ => split end;
        first
                [ assumption
                | (eapply reg_only; [exact Hl | eassumption | reflexivity])
                | (rewrite (abi_only _ T.x9 _ _ Hl eq_refl); lia)
                | lia ].

Ltac meas_tac Hl :=
        unfold m_meas, m_val; cbn [m_cnt m_left];
        try rewrite (abi_only _ T.x9 _ _ Hl eq_refl);
        lia.

Ltac fin K Ho Hl Hpc Hpc' Hp' :=
        lazymatch type of Ho with
                | outcome _ _ (res_val false ?s') =>
                        exists s'; split; [exact Ho |];
                        split; [exact (reg_pc_ne _ _ _ _ Hpc Hpc' ltac:(lia) ltac:(lia) ltac:(lia)) |];
                        split; [exact (proj1 Hl) |];
                        unfold m_after; exists K; split; [lia |];
                        split; [meas_tac Hl |];
                        split; [exact Hp' |];
                        split; [exact Hpc' |];
                        cbn [m_regs]; regs_tac Hl
                end.

(* main + 0 *)
Lemma ms_0 code (Hc : keeps code) s :
        m_stage code 0 s ->
                m_moves code 0 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 0 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        rename Hx into X2.
        destruct (main_0 n b s Hi Hpc X2 Mw) as (s' & Ho & Hl & Hpc' & Hx').
        pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
        fin 1%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 4 *)
Lemma ms_1 code (Hc : keeps code) s :
        m_stage code 1 s ->
                m_moves code 1 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 1 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        rename Hx into X2.
        destruct (main_1 n b s Hi Hpc Mw) as (s' & Ho & Hl & Hpc' & Hx').
        pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
        fin 2%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 8 *)
Lemma ms_2 code (Hc : keeps code) s :
        m_stage code 2 s ->
                m_moves code 2 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 2 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & X1).
        destruct (main_2 n b s Hi Hpc X1 Mw) as (s' & Ho & Hl & He' & Hpc' & Hx').
        pose proof (prog_only_elp code Hc _ _ _ Hl eq_refl He' Hp) as Hp'.
        fin 63%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 12 *)
Lemma ms_3 code (Hc : keeps code) s :
        m_stage code 3 s ->
                m_moves code 3 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 3 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        rename Hx into X2.
        destruct (Z.eq_dec (_state_regs_to_z s T.x10) 0) as [Eq | Eq].
        - destruct (main_3_n n b s _ Hi Hpc (abi_reg T.x10 s) (eq_mod T.x10 s 0 Eq) Mw) as (s' & Ho & Hl & Hpc').
          pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
          fin 4%nat Ho Hl Hpc Hpc' Hp'.
        - destruct (main_3_t n b s _ Hi Hpc (abi_reg T.x10 s) (ne_mod T.x10 s 0 Eq ltac:(lia)) Mw) as (s' & Ho & Hl & Hpc').
          pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
          fin 60%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 16 *)
Lemma ms_4 code (Hc : keeps code) s :
        m_stage code 4 s ->
                m_moves code 4 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 4 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        rename Hx into X2.
        destruct (main_4 n b s Hi Hpc X2 Mw) as (s' & Ho & Hl & Hpc' & Hx').
        pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
        fin 5%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 20 *)
Lemma ms_5 code (Hc : keeps code) s :
        m_stage code 5 s ->
                m_moves code 5 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 5 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & X10).
        destruct (main_5 n b s Hi Hpc Mw) as (s' & Ho & Hl & Hpc' & Hx').
        pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
        fin 6%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 24 *)
Lemma ms_6 code (Hc : keeps code) s :
        m_stage code 6 s ->
                m_moves code 6 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 6 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & X10 & X11).
        destruct (main_6 n b s Hi Hpc Mw) as (s' & Ho & Hl & Hpc' & Hx').
        pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
        fin 7%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 28 *)
Lemma ms_7 code (Hc : keeps code) s :
        m_stage code 7 s ->
                m_moves code 7 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 7 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & X10 & X11 & X12).
        destruct (main_7 n b s Hi Hpc Mw) as (s' & Ho & Hl & Hpc' & Hx').
        pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
        fin 8%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 32 *)
Lemma ms_8 code (Hc : keeps code) s :
        m_stage code 8 s ->
                m_moves code 8 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 8 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & X10 & X11 & X12 & X1).
        destruct (main_8 n b s Hi Hpc X1 Mw) as (s' & Ho & Hl & He' & Hpc' & Hx').
        pose proof (prog_only_elp code Hc _ _ _ Hl eq_refl He' Hp) as Hp'.
        fin 64%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 36 *)
Lemma ms_9 code (Hc : keeps code) s :
        m_stage code 9 s ->
                m_moves code 9 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 9 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        rename Hx into X2.
        destruct (main_9 n b s Hi Hpc Mw) as (s' & Ho & Hl & Hpc' & Hx').
        pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
        fin 10%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 40 *)
Lemma ms_10 code (Hc : keeps code) s :
        m_stage code 10 s ->
                m_moves code 10 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 10 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & X5).
        destruct (Z.eq_dec (_state_regs_to_z s T.x10) 8) as [Eq | Eq].
        - destruct (main_10_n n b s _ _ Hi Hpc (abi_reg T.x10 s) X5 (eq_mod T.x10 s 8 Eq) Mw) as (s' & Ho & Hl & Hpc').
          pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
          fin 11%nat Ho Hl Hpc Hpc' Hp'.
        - destruct (main_10_t n b s _ _ Hi Hpc (abi_reg T.x10 s) X5 (ne_mod T.x10 s 8 Eq ltac:(lia)) Mw) as (s' & Ho & Hl & Hpc').
          pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
          fin 60%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 44 *)
Lemma ms_11 code (Hc : keeps code) s :
        m_stage code 11 s ->
                m_moves code 11 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 11 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        rename Hx into X2.
        destruct (main_11 n b s _ Hi Hpc X2 (mem_any 0x3fffffffd0 s) Mw) as (s' & Ho & Hl & Hpc').
        pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
        fin 12%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 48 *)
Lemma ms_12 code (Hc : keeps code) s :
        m_stage code 12 s ->
                m_moves code 12 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 12 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        rename Hx into X2.
        destruct (main_12 n b s _ Hi Hpc (abi_reg T.x9 s) (abi_range T.x9 s) Mw) as (s' & Ho & Hl & Hpc' & Hx').
        pose proof (land_cnt _ _ _ (proj1 (abi_range T.x9 s)) Hx') as Cn'.
        pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
        fin 13%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 52 *)
Lemma ms_13 code (Hc : keeps code) s :
        m_stage code 13 s ->
                m_moves code 13 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 13 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & Cn).
        destruct (Z.eq_dec (_state_regs_to_z s T.x9) 0) as [Eq | Eq].
        - destruct (main_13_t n b s _ Hi Hpc (abi_reg T.x9 s) (eq_mod T.x9 s 0 Eq) Mw) as (s' & Ho & Hl & Hpc').
          pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
          fin 57%nat Ho Hl Hpc Hpc' Hp'.
        - destruct (main_13_n n b s _ Hi Hpc (abi_reg T.x9 s) (ne_mod T.x9 s 0 Eq ltac:(lia)) Mw) as (s' & Ho & Hl & Hpc').
          pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
          fin 14%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 56 *)
Lemma ms_14 code (Hc : keeps code) s :
        m_stage code 14 s ->
                m_moves code 14 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 14 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & Cn).
        destruct (main_14 n b s _ Hi Hpc (abi_reg T.x9 s) Mw) as (s' & Ho & Hl & Hpc' & Hx').
        pose proof (reg_abi _ _ _ Hx' ltac:(lia)) as Cn'.
        pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
        fin 15%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 60 *)
Lemma ms_15 code (Hc : keeps code) s :
        m_stage code 15 s ->
                m_moves code 15 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 15 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & Cn).
        destruct (main_15 n b s Hi Hpc X2 Mw) as (s' & Ho & Hl & Hpc' & Hx').
        pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
        fin 16%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 64 *)
Lemma ms_16 code (Hc : keeps code) s :
        m_stage code 16 s ->
                m_moves code 16 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 16 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & Cn & X10).
        destruct (main_16 n b s Hi Hpc Mw) as (s' & Ho & Hl & Hpc' & Hx').
        pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
        fin 17%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 68 *)
Lemma ms_17 code (Hc : keeps code) s :
        m_stage code 17 s ->
                m_moves code 17 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 17 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & Cn & X10 & X11).
        destruct (main_17 n b s Hi Hpc Mw) as (s' & Ho & Hl & Hpc' & Hx').
        pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
        fin 18%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 72 *)
Lemma ms_18 code (Hc : keeps code) s :
        m_stage code 18 s ->
                m_moves code 18 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 18 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & Cn & X10 & X11 & X12).
        destruct (main_18 n b s Hi Hpc Mw) as (s' & Ho & Hl & Hpc' & Hx').
        pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
        fin 19%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 76 *)
Lemma ms_19 code (Hc : keeps code) s :
        m_stage code 19 s ->
                m_moves code 19 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 19 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & Cn & X10 & X11 & X12 & X1).
        destruct (main_19 n b s Hi Hpc X1 Mw) as (s' & Ho & Hl & He' & Hpc' & Hx').
        pose proof (prog_only_elp code Hc _ _ _ Hl eq_refl He' Hp) as Hp'.
        fin 65%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 80 *)
Lemma ms_20 code (Hc : keeps code) s :
        m_stage code 20 s ->
                m_moves code 20 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 20 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & Cn).
        destruct (main_20 n b s Hi Hpc Mw) as (s' & Ho & Hl & Hpc' & Hx').
        pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
        fin 21%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 84 *)
Lemma ms_21 code (Hc : keeps code) s :
        m_stage code 21 s ->
                m_moves code 21 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 21 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & Cn & X5).
        destruct (Z.eq_dec (_state_regs_to_z s T.x10) 8) as [Eq | Eq].
        - destruct (main_21_n n b s _ _ Hi Hpc (abi_reg T.x10 s) X5 (eq_mod T.x10 s 8 Eq) Mw) as (s' & Ho & Hl & Hpc').
          pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
          fin 22%nat Ho Hl Hpc Hpc' Hp'.
        - destruct (main_21_t n b s _ _ Hi Hpc (abi_reg T.x10 s) X5 (ne_mod T.x10 s 8 Eq ltac:(lia)) Mw) as (s' & Ho & Hl & Hpc').
          pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
          fin 60%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 88 *)
Lemma ms_22 code (Hc : keeps code) s :
        m_stage code 22 s ->
                m_moves code 22 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 22 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & Cn).
        destruct (main_22 n b s _ Hi Hpc X2 (mem_any 0x3fffffffd0 s) Mw) as (s' & Ho & Hl & Hpc').
        pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
        fin 23%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 92 *)
Lemma ms_23 code (Hc : keeps code) s :
        m_stage code 23 s ->
                m_moves code 23 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 23 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & Cn).
        destruct (main_23 n b s _ Hi Hpc (abi_reg T.x5 s) (abi_range T.x5 s) Mw) as (s' & Ho & Hl & Hpc' & Hx').
        pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
        fin 24%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 96 *)
Lemma ms_24 code (Hc : keeps code) s :
        m_stage code 24 s ->
                m_moves code 24 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 24 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & Cn).
        destruct (main_24 n b s Hi Hpc Mw) as (s' & Ho & Hl & Hpc' & Hx').
        pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
        fin 25%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 100 *)
Lemma ms_25 code (Hc : keeps code) s :
        m_stage code 25 s ->
                m_moves code 25 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 25 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & Cn & X6).
        destruct (Z.eq_dec (_state_regs_to_z s T.x5) 1) as [Eq | Eq].
        - destruct (main_25_t n b s _ _ Hi Hpc (abi_reg T.x5 s) X6 (eq_mod T.x5 s 1 Eq) Mw) as (s' & Ho & Hl & Hpc').
          pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
          fin 37%nat Ho Hl Hpc Hpc' Hp'.
        - destruct (main_25_n n b s _ _ Hi Hpc (abi_reg T.x5 s) X6 (ne_mod T.x5 s 1 Eq ltac:(lia)) Mw) as (s' & Ho & Hl & Hpc').
          pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
          fin 26%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 104 *)
Lemma ms_26 code (Hc : keeps code) s :
        m_stage code 26 s ->
                m_moves code 26 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 26 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & Cn).
        destruct (main_26 n b s Hi Hpc Mw) as (s' & Ho & Hl & Hpc' & Hx').
        pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
        fin 27%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 108 *)
Lemma ms_27 code (Hc : keeps code) s :
        m_stage code 27 s ->
                m_moves code 27 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 27 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & Cn & X6).
        destruct (Z.eq_dec (_state_regs_to_z s T.x5) 2) as [Eq | Eq].
        - destruct (main_27_t n b s _ _ Hi Hpc (abi_reg T.x5 s) X6 (eq_mod T.x5 s 2 Eq) Mw) as (s' & Ho & Hl & Hpc').
          pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
          fin 44%nat Ho Hl Hpc Hpc' Hp'.
        - destruct (main_27_n n b s _ _ Hi Hpc (abi_reg T.x5 s) X6 (ne_mod T.x5 s 2 Eq ltac:(lia)) Mw) as (s' & Ho & Hl & Hpc').
          pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
          fin 28%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 112 *)
Lemma ms_28 code (Hc : keeps code) s :
        m_stage code 28 s ->
                m_moves code 28 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 28 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & Cn).
        destruct (main_28 n b s Hi Hpc Mw) as (s' & Ho & Hl & Hpc' & Hx').
        pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
        fin 29%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 116 *)
Lemma ms_29 code (Hc : keeps code) s :
        m_stage code 29 s ->
                m_moves code 29 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 29 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & Cn & X6).
        destruct (Z.eq_dec (_state_regs_to_z s T.x5) 3) as [Eq | Eq].
        - destruct (main_29_t n b s _ _ Hi Hpc (abi_reg T.x5 s) X6 (eq_mod T.x5 s 3 Eq) Mw) as (s' & Ho & Hl & Hpc').
          pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
          fin 49%nat Ho Hl Hpc Hpc' Hp'.
        - destruct (main_29_n n b s _ _ Hi Hpc (abi_reg T.x5 s) X6 (ne_mod T.x5 s 3 Eq ltac:(lia)) Mw) as (s' & Ho & Hl & Hpc').
          pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
          fin 30%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 120 *)
Lemma ms_30 code (Hc : keeps code) s :
        m_stage code 30 s ->
                m_moves code 30 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 30 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & Cn).
        destruct (main_30 n b s Hi Hpc Mw) as (s' & Ho & Hl & Hpc' & Hx').
        pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
        fin 31%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 124 *)
Lemma ms_31 code (Hc : keeps code) s :
        m_stage code 31 s ->
                m_moves code 31 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 31 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & Cn & X6).
        destruct (Z.eq_dec (_state_regs_to_z s T.x5) 4) as [Eq | Eq].
        - destruct (main_31_t n b s _ _ Hi Hpc (abi_reg T.x5 s) X6 (eq_mod T.x5 s 4 Eq) Mw) as (s' & Ho & Hl & Hpc').
          pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
          fin 53%nat Ho Hl Hpc Hpc' Hp'.
        - destruct (main_31_n n b s _ _ Hi Hpc (abi_reg T.x5 s) X6 (ne_mod T.x5 s 4 Eq ltac:(lia)) Mw) as (s' & Ho & Hl & Hpc').
          pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
          fin 32%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 128 *)
Lemma ms_32 code (Hc : keeps code) s :
        m_stage code 32 s ->
                m_moves code 32 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 32 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & Cn).
        destruct (main_32 n b s Hi Hpc X2 Mw) as (s' & Ho & Hl & Hpc' & Hx').
        pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
        fin 33%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 132 *)
Lemma ms_33 code (Hc : keeps code) s :
        m_stage code 33 s ->
                m_moves code 33 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 33 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & Cn & X10).
        destruct (main_33 n b s Hi Hpc Mw) as (s' & Ho & Hl & Hpc' & Hx').
        pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
        fin 34%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 136 *)
Lemma ms_34 code (Hc : keeps code) s :
        m_stage code 34 s ->
                m_moves code 34 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 34 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & Cn & X10 & X11).
        destruct (main_34 n b s Hi Hpc Mw) as (s' & Ho & Hl & Hpc' & Hx').
        pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
        fin 35%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 140 *)
Lemma ms_35 code (Hc : keeps code) s :
        m_stage code 35 s ->
                m_moves code 35 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 35 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & Cn & X10 & X11 & X1).
        destruct (main_35 n b s Hi Hpc X1 Mw) as (s' & Ho & Hl & He' & Hpc' & Hx').
        pose proof (prog_only_elp code Hc _ _ _ Hl eq_refl He' Hp) as Hp'.
        fin 66%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 144 *)
Lemma ms_36 code (Hc : keeps code) s :
        m_stage code 36 s ->
                m_moves code 36 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 36 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & Cn).
        destruct (main_36 n b s Hi Hpc Mw) as (s' & Ho & Hl & Hpc').
        pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
        fin 13%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 148 *)
Lemma ms_37 code (Hc : keeps code) s :
        m_stage code 37 s ->
                m_moves code 37 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 37 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & Cn).
        destruct (main_37 n b s Hi Hpc X2 Mw) as (s' & Ho & Hl & Hpc' & Hx').
        pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
        fin 38%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 152 *)
Lemma ms_38 code (Hc : keeps code) s :
        m_stage code 38 s ->
                m_moves code 38 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 38 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & Cn & X10).
        destruct (main_38 n b s Hi Hpc Mw) as (s' & Ho & Hl & Hpc' & Hx').
        pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
        fin 39%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 156 *)
Lemma ms_39 code (Hc : keeps code) s :
        m_stage code 39 s ->
                m_moves code 39 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 39 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & Cn & X10 & X11).
        destruct (main_39 n b s _ Hi Hpc X2 (mem_any 0x3fffffffd4 s) Mw) as (s' & Ho & Hl & Hpc').
        pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
        fin 40%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 160 *)
Lemma ms_40 code (Hc : keeps code) s :
        m_stage code 40 s ->
                m_moves code 40 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 40 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & Cn & X10 & X11).
        destruct (main_40 n b s _ Hi Hpc (abi_reg T.x12 s) (abi_range T.x12 s) Mw) as (s' & Ho & Hl & Hpc' & Hx').
        pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
        fin 41%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 164 *)
Lemma ms_41 code (Hc : keeps code) s :
        m_stage code 41 s ->
                m_moves code 41 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 41 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & Cn & X10 & X11).
        destruct (main_41 n b s Hi Hpc Mw) as (s' & Ho & Hl & Hpc' & Hx').
        pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
        fin 42%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 168 *)
Lemma ms_42 code (Hc : keeps code) s :
        m_stage code 42 s ->
                m_moves code 42 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 42 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & Cn & X10 & X11 & X1).
        destruct (main_42 n b s Hi Hpc X1 Mw) as (s' & Ho & Hl & He' & Hpc' & Hx').
        pose proof (prog_only_elp code Hc _ _ _ Hl eq_refl He' Hp) as Hp'.
        fin 67%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 172 *)
Lemma ms_43 code (Hc : keeps code) s :
        m_stage code 43 s ->
                m_moves code 43 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 43 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & Cn).
        destruct (main_43 n b s Hi Hpc Mw) as (s' & Ho & Hl & Hpc').
        pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
        fin 13%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 176 *)
Lemma ms_44 code (Hc : keeps code) s :
        m_stage code 44 s ->
                m_moves code 44 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 44 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & Cn).
        destruct (main_44 n b s _ Hi Hpc X2 (mem_any 0x3fffffffd4 s) Mw) as (s' & Ho & Hl & Hpc').
        pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
        fin 45%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 180 *)
Lemma ms_45 code (Hc : keeps code) s :
        m_stage code 45 s ->
                m_moves code 45 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 45 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & Cn).
        destruct (main_45 n b s _ Hi Hpc (abi_reg T.x10 s) (abi_range T.x10 s) Mw) as (s' & Ho & Hl & Hpc' & Hx').
        pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
        fin 46%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 184 *)
Lemma ms_46 code (Hc : keeps code) s :
        m_stage code 46 s ->
                m_moves code 46 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 46 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & Cn).
        destruct (main_46 n b s Hi Hpc Mw) as (s' & Ho & Hl & Hpc' & Hx').
        pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
        fin 47%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 188 *)
Lemma ms_47 code (Hc : keeps code) s :
        m_stage code 47 s ->
                m_moves code 47 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 47 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & Cn & X1).
        destruct (main_47 n b s Hi Hpc X1 Mw) as (s' & Ho & Hl & He' & Hpc' & Hx').
        pose proof (prog_only_elp code Hc _ _ _ Hl eq_refl He' Hp) as Hp'.
        fin 68%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 192 *)
Lemma ms_48 code (Hc : keeps code) s :
        m_stage code 48 s ->
                m_moves code 48 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 48 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & Cn).
        destruct (main_48 n b s Hi Hpc Mw) as (s' & Ho & Hl & Hpc').
        pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
        fin 13%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 196 *)
Lemma ms_49 code (Hc : keeps code) s :
        m_stage code 49 s ->
                m_moves code 49 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 49 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & Cn).
        destruct (main_49 n b s Hi Hpc Mw) as (s' & Ho & Hl & Hpc' & Hx').
        pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
        fin 50%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 200 *)
Lemma ms_50 code (Hc : keeps code) s :
        m_stage code 50 s ->
                m_moves code 50 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 50 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & Cn & X1).
        destruct (main_50 n b s Hi Hpc X1 Mw) as (s' & Ho & Hl & He' & Hpc' & Hx').
        pose proof (prog_only_elp code Hc _ _ _ Hl eq_refl He' Hp) as Hp'.
        fin 69%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 204 *)
Lemma ms_51 code (Hc : keeps code) s :
        m_stage code 51 s ->
                m_moves code 51 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 51 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & Cn).
        destruct (Z.eq_dec (_state_regs_to_z s T.x10) 0) as [Eq | Eq].
        - destruct (main_51_n n b s _ Hi Hpc (abi_reg T.x10 s) (eq_mod T.x10 s 0 Eq) Mw) as (s' & Ho & Hl & Hpc').
          pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
          fin 52%nat Ho Hl Hpc Hpc' Hp'.
        - destruct (main_51_t n b s _ Hi Hpc (abi_reg T.x10 s) (ne_mod T.x10 s 0 Eq ltac:(lia)) Mw) as (s' & Ho & Hl & Hpc').
          pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
          fin 60%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 208 *)
Lemma ms_52 code (Hc : keeps code) s :
        m_stage code 52 s ->
                m_moves code 52 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 52 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & Cn).
        destruct (main_52 n b s Hi Hpc Mw) as (s' & Ho & Hl & Hpc').
        pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
        fin 13%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 212 *)
Lemma ms_53 code (Hc : keeps code) s :
        m_stage code 53 s ->
                m_moves code 53 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 53 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & Cn).
        destruct (main_53 n b s Hi Hpc X2 Mw) as (s' & Ho & Hl & Hpc' & Hx').
        pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
        fin 54%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 216 *)
Lemma ms_54 code (Hc : keeps code) s :
        m_stage code 54 s ->
                m_moves code 54 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 54 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & Cn & X10).
        destruct (main_54 n b s Hi Hpc Mw) as (s' & Ho & Hl & Hpc' & Hx').
        pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
        fin 55%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 220 *)
Lemma ms_55 code (Hc : keeps code) s :
        m_stage code 55 s ->
                m_moves code 55 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 55 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & Cn & X10 & X1).
        destruct (main_55 n b s Hi Hpc X1 Mw) as (s' & Ho & Hl & He' & Hpc' & Hx').
        pose proof (prog_only_elp code Hc _ _ _ Hl eq_refl He' Hp) as Hp'.
        fin 70%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 224 *)
Lemma ms_56 code (Hc : keeps code) s :
        m_stage code 56 s ->
                m_moves code 56 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 56 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & Cn).
        destruct (main_56 n b s Hi Hpc Mw) as (s' & Ho & Hl & Hpc').
        pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
        fin 13%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 228 *)
Lemma ms_57 code (Hc : keeps code) s :
        m_stage code 57 s ->
                m_moves code 57 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 57 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        rename Hx into X2.
        destruct (main_57 n b s Hi Hpc Mw) as (s' & Ho & Hl & Hpc' & Hx').
        pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
        fin 58%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 232 *)
Lemma ms_58 code (Hc : keeps code) s :
        m_stage code 58 s ->
                m_moves code 58 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 58 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        rename Hx into X2.
        destruct (main_58 n b s Hi Hpc Mw) as (s' & Ho & Hl & Hpc' & Hx').
        pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
        fin 59%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 236 *)
Lemma ms_59 code (Hc : keeps code) s :
        m_stage code 59 s ->
                m_moves code 59 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 59 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & X1).
        destruct (main_59 n b s Hi Hpc X1 Mw) as (s' & Ho & Hl & He' & Hpc' & Hx').
        pose proof (prog_only_elp code Hc _ _ _ Hl eq_refl He' Hp) as Hp'.
        fin 71%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 240 *)
Lemma ms_60 code (Hc : keeps code) s :
        m_stage code 60 s ->
                m_moves code 60 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 60 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        rename Hx into X2.
        destruct (main_60 n b s Hi Hpc Mw) as (s' & Ho & Hl & Hpc' & Hx').
        pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
        fin 61%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 244 *)
Lemma ms_61 code (Hc : keeps code) s :
        m_stage code 61 s ->
                m_moves code 61 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 61 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        rename Hx into X2.
        destruct (main_61 n b s Hi Hpc Mw) as (s' & Ho & Hl & Hpc' & Hx').
        pose proof (prog_only code Hc _ _ _ Hl eq_refl Hp) as Hp'.
        fin 62%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* main + 248 *)
Lemma ms_62 code (Hc : keeps code) s :
        m_stage code 62 s ->
                m_moves code 62 s.
Proof.
        intros (Hp & Hpc & Hx) n b. pose proof Hp as (Hi & Hm & _).
        pose proof (main_code_word 62 s ltac:(lia) Hm) as Mw.
        cbn [m_pc m_word m_regs] in Hpc, Mw, Hx.
        destruct Hx as (X2 & X1).
        destruct (main_62 n b s Hi Hpc X1 Mw) as (s' & Ho & Hl & He' & Hpc' & Hx').
        pose proof (prog_only_elp code Hc _ _ _ Hl eq_refl He' Hp) as Hp'.
        fin 71%nat Ho Hl Hpc Hpc' Hp'.
Qed.

(* An instruction of main. *)
Lemma main_step code (Hc : keeps code) k s :
        (k < 63)%nat ->
        m_stage code k s ->
                m_moves code k s.
Proof.
        intros Hk.
        destruct k as [| k]; [exact (ms_0 code Hc s) |].
        destruct k as [| k]; [exact (ms_1 code Hc s) |].
        destruct k as [| k]; [exact (ms_2 code Hc s) |].
        destruct k as [| k]; [exact (ms_3 code Hc s) |].
        destruct k as [| k]; [exact (ms_4 code Hc s) |].
        destruct k as [| k]; [exact (ms_5 code Hc s) |].
        destruct k as [| k]; [exact (ms_6 code Hc s) |].
        destruct k as [| k]; [exact (ms_7 code Hc s) |].
        destruct k as [| k]; [exact (ms_8 code Hc s) |].
        destruct k as [| k]; [exact (ms_9 code Hc s) |].
        destruct k as [| k]; [exact (ms_10 code Hc s) |].
        destruct k as [| k]; [exact (ms_11 code Hc s) |].
        destruct k as [| k]; [exact (ms_12 code Hc s) |].
        destruct k as [| k]; [exact (ms_13 code Hc s) |].
        destruct k as [| k]; [exact (ms_14 code Hc s) |].
        destruct k as [| k]; [exact (ms_15 code Hc s) |].
        destruct k as [| k]; [exact (ms_16 code Hc s) |].
        destruct k as [| k]; [exact (ms_17 code Hc s) |].
        destruct k as [| k]; [exact (ms_18 code Hc s) |].
        destruct k as [| k]; [exact (ms_19 code Hc s) |].
        destruct k as [| k]; [exact (ms_20 code Hc s) |].
        destruct k as [| k]; [exact (ms_21 code Hc s) |].
        destruct k as [| k]; [exact (ms_22 code Hc s) |].
        destruct k as [| k]; [exact (ms_23 code Hc s) |].
        destruct k as [| k]; [exact (ms_24 code Hc s) |].
        destruct k as [| k]; [exact (ms_25 code Hc s) |].
        destruct k as [| k]; [exact (ms_26 code Hc s) |].
        destruct k as [| k]; [exact (ms_27 code Hc s) |].
        destruct k as [| k]; [exact (ms_28 code Hc s) |].
        destruct k as [| k]; [exact (ms_29 code Hc s) |].
        destruct k as [| k]; [exact (ms_30 code Hc s) |].
        destruct k as [| k]; [exact (ms_31 code Hc s) |].
        destruct k as [| k]; [exact (ms_32 code Hc s) |].
        destruct k as [| k]; [exact (ms_33 code Hc s) |].
        destruct k as [| k]; [exact (ms_34 code Hc s) |].
        destruct k as [| k]; [exact (ms_35 code Hc s) |].
        destruct k as [| k]; [exact (ms_36 code Hc s) |].
        destruct k as [| k]; [exact (ms_37 code Hc s) |].
        destruct k as [| k]; [exact (ms_38 code Hc s) |].
        destruct k as [| k]; [exact (ms_39 code Hc s) |].
        destruct k as [| k]; [exact (ms_40 code Hc s) |].
        destruct k as [| k]; [exact (ms_41 code Hc s) |].
        destruct k as [| k]; [exact (ms_42 code Hc s) |].
        destruct k as [| k]; [exact (ms_43 code Hc s) |].
        destruct k as [| k]; [exact (ms_44 code Hc s) |].
        destruct k as [| k]; [exact (ms_45 code Hc s) |].
        destruct k as [| k]; [exact (ms_46 code Hc s) |].
        destruct k as [| k]; [exact (ms_47 code Hc s) |].
        destruct k as [| k]; [exact (ms_48 code Hc s) |].
        destruct k as [| k]; [exact (ms_49 code Hc s) |].
        destruct k as [| k]; [exact (ms_50 code Hc s) |].
        destruct k as [| k]; [exact (ms_51 code Hc s) |].
        destruct k as [| k]; [exact (ms_52 code Hc s) |].
        destruct k as [| k]; [exact (ms_53 code Hc s) |].
        destruct k as [| k]; [exact (ms_54 code Hc s) |].
        destruct k as [| k]; [exact (ms_55 code Hc s) |].
        destruct k as [| k]; [exact (ms_56 code Hc s) |].
        destruct k as [| k]; [exact (ms_57 code Hc s) |].
        destruct k as [| k]; [exact (ms_58 code Hc s) |].
        destruct k as [| k]; [exact (ms_59 code Hc s) |].
        destruct k as [| k]; [exact (ms_60 code Hc s) |].
        destruct k as [| k]; [exact (ms_61 code Hc s) |].
        destruct k as [| k]; [exact (ms_62 code Hc s) |].
        lia.
Qed.

Lemma m_step1 code (Hc : keeps code) k s s' :
        (k < 63)%nat ->
        m_stage code k s ->
        exec_eval_step_1 s s' ->
                _pc_addr s' <> _pc_addr s
                /\ st_mem s' = st_mem s
                /\ m_after code k s s'.
Proof.
        intros Hk Hst H1.
        exact (proj1 (step_tla s _ (main_step code Hc k s Hk Hst)) s' H1).
Qed.

Lemma m_enabled code (Hc : keeps code) k s :
        (k < 63)%nat ->
        m_stage code k s ->
                exists s', exec_eval_step_1 s s' /\ s' <> s.
Proof.
        intros Hk Hst.
        destruct (proj2 (step_tla s _ (main_step code Hc k s Hk Hst))) as (s' & H1 & Hne & _).
        exists s'. split; [exact H1 |]. intros ->. exact (Hne eq_refl).
Qed.

Lemma m_in_main code k s :
        (k < 63)%nat ->
        m_stage code k s ->
                at_pc (main_sec e_linked) (e_linked "main"%string) s.
Proof.
        intros Hk Hst. unfold at_pc. rewrite (m_stage_pc code k s Hst), (m_pc_main k Hk), main_size.
        change (e_linked "main"%string) with 0x10000. lia.
Qed.

Lemma m_val_x9 k s s' :
        _state_regs_to_z s' T.x9 = _state_regs_to_z s T.x9 ->
                m_val k s' = m_val k s.
Proof.
        intros E0. unfold m_val, m_cnt. rewrite E0. reflexivity.
Qed.

(* A tick. *)
Lemma m_tick code (Hc : keeps code) k s s' :
        m_stage code k s ->
        exec_eval_step_2 s s' ->
                m_stage code k s'
                /\ m_meas k s' = m_meas k s
                /\ st_mem s' = st_mem s.
Proof.
        intros (Hp & Hpc & Hx) H2.
        pose proof (tick_tla s s' H2) as Hl.
        pose proof (abi_only _ T.x9 _ _ Hl eq_refl) as Cx.
        split; [| split; [unfold m_meas; rewrite (m_val_x9 k s s' Cx); reflexivity | exact (proj1 Hl)]].
        split; [exact (prog_only code Hc _ _ _ Hl eq_refl Hp) |].
        split; [exact (reg_only _ _ _ _ _ Hl Hpc eq_refl) |].
        do 72 (destruct k as [| k];
                [ cbn [m_regs] in Hx |- *;
                  repeat match goal with H : _ /\ _ |- _ => destruct H end;
                  regs_tac Hl | ]).
        cbn [m_regs] in Hx. destruct Hx.
Qed.

(* ========================================================================== *)
(* The start                                                                  *)
(* ========================================================================== *)

Lemma m_start code s :
        conf_default s ->
        exec_init_pc_1 (e_linked "main"%string) s ->
        exec_init_sp_1 (conf_stack_addr + conf_stack_size) s ->
        exec_init_src_1 (main_sec e_linked) (e_linked "main"%string) s ->
        code s ->
                m_stage code 0 s.
Proof.
        intros Hi Hpc Hsp Hm Hx.
        split; [exact (conj Hi (conj Hm Hx)) |].
        unfold exec_init_pc_1 in Hpc. change (e_linked "main"%string) with 0x10000 in Hpc.
        split; [cbn [m_pc]; exact (pc_reg _ _ Hpc) |].
        cbn [m_regs]. unfold exec_init_sp_1, st_regs_read, _regs_read in Hsp. unfold reg.
        change (conf_stack_addr + conf_stack_size) with 0x4000000000 in Hsp.
        rewrite <- Hsp. symmetry. apply definitions.Z_to_bv_bv_unsigned.
Qed.

(* The start, from the formulas of exec. *)
Lemma code_ok_init (beh : behavior state) :
        exec_init_src e_static (tl_log_impl_s e_static) beh ->
                code_ok (beh 0%nat).
Proof.
        intros H. cbn [tl_log_impl_s exec_init_src] in H.
        destruct H as (((((((_ & H6) & H5) & H4) & H3) & H2) & H1) & _).
        exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 H6))))).
Qed.

Lemma m_start_exec code (beh : behavior state) :
        exec conf_default e_linked (Some "main"%string) (Some (conf_stack_addr + conf_stack_size)) main_s beh ->
        code (beh 0%nat) ->
                m_stage code 0 (beh 0%nat).
Proof.
        intros (Hi & Hpc & Hsp & Hs & _) Hx. destruct Hs as (_ & Hm).
        exact (m_start code (beh 0%nat) Hi Hpc Hsp Hm Hx).
Qed.

(* ========================================================================== *)
(* The calls of tl_log                                                        *)
(* ========================================================================== *)

Lemma buf_out a n :
        0x100030 <= a ->
                addr_not_in_tl_log e_static a n.
Proof.
        intros Ha b Hb Hd. unfold addr_in_data_sec in Hd.
        change (e_static ".tl_log"%string) with 0x100000 in Hd.
        change (_section_size _tl_log_sec) with 48 in Hd. lia.
Qed.

Lemma epre_intro s :
        abi_sp s mod 16 = 0 ->
        conf_default s ->
        abi_ra s mod 2 = 0 ->
        addr_in_log_sec e_static (abi_ra s) = false ->
        (_pc_addr s = 0x11400 ->
                addr_not_in_tl_log e_static (abi_arg0 s) (abi_arg1 s)
                /\ abi_arg0 s + abi_arg1 s <= 2 ^ 64) ->
        (_pc_addr s = 0x11800 ->
                addr_not_in_tl_log e_static (abi_arg0 s) (abi_arg1 s)
                /\ abi_arg0 s + abi_arg1 s <= 2 ^ 64) ->
        (_pc_addr s = 0x12400 ->
                addr_not_in_tl_log e_static (abi_arg0 s) 32
                /\ addr_in_mem_or_stack (abi_arg0 s) 32) ->
        code_ok s ->
                E_precond e_static s.
Proof.
        intros Hsp Hi Hra Hl Ha Hr Hs (C1 & C2 & C3 & C4 & C5 & C6).
        unfold E_precond, append_at_label, read_at_label, stat_at_label.
        change (e_static "tl_log_append"%string) with 0x11400.
        change (e_static "tl_log_read"%string) with 0x11800.
        change (e_static "tl_log_stat"%string) with 0x12400.
        change (e_static "tl_log_setup"%string) with 0x11000.
        change (e_static "tl_log_truncate_prefix"%string) with 0x11c00.
        change (e_static "tl_log_flush"%string) with 0x12000.
        split; [exact Hsp |]. split; [exact Hi |]. split; [exact Hra |]. split; [exact Hl |].
        split; [intros E0; exact (proj1 (Ha E0)) |].
        split; [intros E0; exact (proj1 (Hr E0)) |].
        split; [intros E0; exact (proj1 (Hs E0)) |].
        split; [intros E0; exact (proj2 (Ha E0)) |].
        split; [intros E0; exact (proj2 (Hr E0)) |].
        split; [intros E0; exact (proj2 (Hs E0)) |].
        exact (conj C1 (conj C2 (conj C3 (conj C4 (conj C5 C6))))).
Qed.

(* At a label of tl_log: what tl_log expects. *)
Lemma m_call_at code k x s :
        m_op k = Some x ->
        m_stage code k s ->
        code_ok s ->
                _pc_addr s = op_addr x
                /\ E_precond e_static s.
Proof.
        intros Hop ((Hi & _ & _) & Hpc & Hx) Ho.
        do 71 (destruct k as [| k];
                [ cbn [m_op] in Hop; first [ discriminate Hop | injection Hop as <-;
                  cbn [m_pc m_regs] in Hpc, Hx;
                  repeat match goal with H : _ /\ _ |- _ => destruct H end;
                  pose proof (reg_pc _ _ Hpc ltac:(lia)) as P0;
                  split; [exact P0 |];
                  apply epre_intro;
                  [ unfold abi_sp; rewrite_regs; reflexivity
                  | exact Hi
                  | unfold abi_ra; rewrite_regs; reflexivity
                  | unfold abi_ra; rewrite_regs; vm_compute; reflexivity
                  | intros E0; first
                          [ exfalso; lia
                          | unfold abi_arg0, abi_arg1, abi_a0, abi_a1; rewrite_regs;
                            split; [apply buf_out; lia | lia] ]
                  | intros E0; first
                          [ exfalso; lia
                          | unfold abi_arg0, abi_arg1, abi_a0, abi_a1; rewrite_regs;
                            split; [apply buf_out; lia | lia] ]
                  | intros E0; first
                          [ exfalso; lia
                          | unfold abi_arg0, abi_a0; rewrite_regs;
                            split; [apply buf_out; lia |];
                            unfold addr_in_mem_or_stack, conf_memory_addr, conf_memory_size,
                                    conf_stack_addr, conf_stack_size; lia ]
                  | exact Ho ] ] | ]).
        cbn [m_op] in Hop. discriminate Hop.
Qed.

(* The return of tl_log: the stage after the call. *)
Lemma m_call_ret code (Hc : keeps code) k x s s' :
        m_op k = Some x ->
        m_stage code k s ->
        _pc_addr s' = abi_ra s ->
        abi_stepcond s s' ->
        conf_default s' ->
        mem_frame x s s' ->
                (m_ret k < 72)%nat
                /\ (m_meas (m_ret k) s' < m_meas k s)%nat
                /\ m_stage code (m_ret k) s'.
Proof.
        intros Hop (Hp & Hpc & Hx) Hr Hs Hi' Hm.
        pose proof (cnt_keep s s' Hs) as Cx.
        do 71 (destruct k as [| k];
                [ cbn [m_op] in Hop; first [ discriminate Hop | injection Hop as <-;
                  cbn [m_pc m_regs m_ret] in Hpc, Hx |- *;
                  repeat match goal with H : _ /\ _ |- _ => destruct H end;
                  cbn [mem_frame] in Hm;
                  unfold abi_arg0, abi_arg1, abi_a0, abi_a1 in Hm; rewrite_regs_in Hm;
                  assert (Hk : m_keep s s');
                  [ intros a Ha Hf;
                    first [ exact (Hm a Ha) | apply Hm; lia | apply Hm; [lia | exact Ha] ] |];
                  split; [lia |];
                  split; [unfold m_meas, m_val; cbn [m_cnt m_left]; rewrite ?Cx; lia |];
                  split; [exact (prog_keep code Hc s s' Hk Hi' Hp) |];
                  split; [apply pc_reg; rewrite Hr; unfold abi_ra; rewrite_regs; reflexivity |];
                  cbn [m_regs];
                  repeat match goal with |- _ /\ _ => split end;
                  first [ (eapply (reg_preserved T.x2 _ s s' (proj1 Hs) eq_refl); eassumption) | rewrite Cx; lia ] ]
                | ]).
        cbn [m_op] in Hop. discriminate Hop.
Qed.

(* ========================================================================== *)
(* The calls of the libc                                                      *)
(* ========================================================================== *)

Lemma m_getrandom_at code k s :
        k = 64%nat \/ k = 65%nat ->
        m_stage code k s ->
                _pc_addr s = e_linked "getrandom"%string
                /\ _getrandom_precond s
                /\ abi_precond s.
Proof.
        intros Hk (_ & Hpc & Hx).
        change (e_linked "getrandom"%string) with 0x15200.
        destruct Hk as [-> | ->]; cbn [m_pc m_regs] in Hpc, Hx;
                repeat match goal with H : _ /\ _ |- _ => destruct H end.
        all: split; [exact (reg_pc _ _ Hpc ltac:(lia)) |].
        all: split; [unfold _getrandom_precond, abi_arg1, abi_arg2, abi_a1, abi_a2; cbv zeta;
                        rewrite_regs; lia
                    | unfold abi_precond, abi_sp; rewrite_regs; reflexivity].
Qed.

(* The return of getrandom: the stage after the call; the data of tl_log
        kept. *)
Lemma m_getrandom_ret code (Hc : keeps code) k s s' :
        k = 64%nat \/ k = 65%nat ->
        m_stage code k s ->
        _getrandom_stepcond s s' ->
        abi_stepcond s s' ->
        abi_opt_stepcond_return s s' ->
                (m_ret k < 72)%nat
                /\ (m_meas (m_ret k) s' < m_meas k s)%nat
                /\ m_stage code (m_ret k) s'
                /\ (forall a, addr_in_data_sec e_static (definitions.bv_unsigned a) ->
                        st_mem s' a = st_mem s a).
Proof.
        intros Hk (Hp & Hpc & Hx) Hg Hs Hret.
        pose proof (cnt_keep s s' Hs) as Cx.
        assert (Hi' : conf_default s') by exact (conf_keep s s' (proj2 Hs) (proj1 Hp)).
        unfold abi_opt_stepcond_return, abi_ra in Hret.
        destruct Hk as [-> | ->]; cbn [m_pc m_regs m_ret] in Hpc, Hx |- *;
                repeat match goal with H : _ /\ _ |- _ => destruct H end.
        all: unfold _getrandom_stepcond, abi_arg0, abi_arg1, abi_a0, abi_a1 in Hg; cbv zeta in Hg.
        all: rewrite_regs_in Hg; rewrite_regs_in Hret.
        all: destruct Hg as (nb & Hn & _ & Hm).
        all: assert (Hk : m_keep s s') by (intros a Ha Hf; apply Hm; lia).
        all: split; [lia |].
        all: split; [unfold m_meas, m_val; cbn [m_cnt m_left]; rewrite ?Cx; lia |].
        all: split; [| intros a Ha; apply Hm; unfold addr_in_data_sec in Ha;
                        change (e_static ".tl_log"%string) with 0x100000 in Ha;
                        change (_section_size _tl_log_sec) with 48 in Ha; lia].
        all: split; [exact (prog_keep code Hc s s' Hk Hi' Hp) |].
        all: split; [apply pc_reg; exact Hret |].
        all: cbn [m_regs]; repeat match goal with |- _ /\ _ => split end;
                first [ (eapply (reg_preserved T.x2 _ s s' (proj1 Hs) eq_refl); eassumption) | rewrite Cx; lia ].
Qed.

(* The return of getrandom to `a` with the result 8, the memory as it was. *)
Definition gr_ret (a : Z) (s : state) : state :=
        set_reg (T.R_bitvector_64 T.x10) (definitions.Z_to_bv 64 8) (ret_to a s).

Lemma gr_ret_pc a s :
        reg T.PC a (gr_ret a s).
Proof.
        unfold reg, gr_ret. rewrite lookup_set_other by reflexivity. apply ret_to_pc.
Qed.

Lemma gr_ret_abi a s :
        0 <= a < 2 ^ 64 ->
        abi_ra s = a ->
        abi_arg1 s = 8 ->
                _getrandom_stepcond s (gr_ret a s)
                /\ abi_stepcond s (gr_ret a s)
                /\ abi_opt_stepcond_return s (gr_ret a s).
Proof.
        intros Ha Hra Hsz. split; [| split; [split |]].
        - unfold _getrandom_stepcond. cbv zeta. exists 8. rewrite Hsz.
          split; [lia |]. split; [| intros addr _; reflexivity].
          left. unfold abi_signed_res0, abi_signed_a0, _state_regs_to_signed_z, st_regs_read, _regs_read.
          unfold gr_ret. rewrite lookup_set_same. reflexivity.
        - unfold abi_stepcond_preserve_regs, _state_regs_to_bv, st_regs_read, _regs_read, gr_ret, ret_to.
          repeat split; rewrite !lookup_set_other by reflexivity; reflexivity.
        - apply (preserve_conf_only (T.R_bitvector_64 T.PC :: T.R_bitvector_64 T.x10 :: nil) s _ eq_refl).
          unfold gr_ret, ret_to. only_tac.
        - unfold abi_opt_stepcond_return. rewrite Hra. exact (reg_pc a _ (gr_ret_pc a s) Ha).
Qed.

(* getrandom can return. *)
Lemma m_getrandom_step code k s :
        k = 64%nat \/ k = 65%nat ->
        m_stage code k s ->
                exists s',
                s' <> s
                /\ _getrandom_stepcond s s'
                /\ abi_stepcond s s'
                /\ abi_opt_stepcond_return s s'.
Proof.
        intros Hk (_ & Hpc & Hx).
        destruct Hk as [-> | ->]; cbn [m_pc m_regs] in Hpc, Hx;
                repeat match goal with H : _ /\ _ |- _ => destruct H end.
        all: pose proof (abi_range T.x1 s) as Ha.
        all: exists (gr_ret (abi_ra s) s).
        all: split; [ intros He;
                      assert (Hq : _pc_addr s = abi_ra s)
                              by (rewrite <- He at 1; exact (reg_pc _ _ (gr_ret_pc _ s) Ha));
                      rewrite (reg_pc _ _ Hpc ltac:(lia)) in Hq; unfold abi_ra in Hq;
                      rewrite_regs_in Hq; lia | ].
        all: apply gr_ret_abi; [exact Ha | reflexivity |].
        all: unfold abi_arg1, abi_a1; rewrite_regs; reflexivity.
Qed.

Lemma m_exit_at code s :
        m_stage code 71 s ->
                _pc_addr s = e_linked "exit"%string
                /\ abi_precond s.
Proof.
        intros (_ & Hpc & X2). cbn [m_pc m_regs] in Hpc, X2.
        change (e_linked "exit"%string) with 0x15100.
        split; [exact (reg_pc _ _ Hpc ltac:(lia)) |].
        unfold abi_precond, abi_sp. rewrite_regs. reflexivity.
Qed.

(* ========================================================================== *)
(* The kinds of stages                                                        *)
(* ========================================================================== *)

Lemma m_kinds k :
        (k < 72)%nat ->
                (k < 63)%nat
                \/ (exists x, m_op k = Some x)
                \/ k = 64%nat \/ k = 65%nat \/ k = 71%nat.
Proof.
        intros Hk.
        destruct (Nat.lt_ge_cases k 63) as [H | H]; [left; exact H | right].
        assert (Hc : k = 63%nat \/ k = 64%nat \/ k = 65%nat \/ k = 66%nat \/ k = 67%nat
                \/ k = 68%nat \/ k = 69%nat \/ k = 70%nat \/ k = 71%nat) by lia.
        destruct Hc as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]].
        - left. exists Osetup. reflexivity.
        - right. left. reflexivity.
        - right. right. left. reflexivity.
        - left. exists Oappend. reflexivity.
        - left. exists Oread. reflexivity.
        - left. exists Otrunc. reflexivity.
        - left. exists Oflush. reflexivity.
        - left. exists Ostat. reflexivity.
        - right. right. right. reflexivity.
Qed.

(* A stage is not inside tl_log. *)
Lemma m_shown code k s :
        (k < 72)%nat ->
        m_stage code k s ->
                pc_internal e_static s = false.
Proof.
        intros Hk Hst. unfold pc_internal, at_label. rewrite (m_stage_pc code k s Hst).
        do 72 (destruct k as [| k]; [vm_compute; reflexivity |]). lia.
Qed.

(* A stage but a label is outside tl_log. *)
Lemma m_out code k s :
        (k < 72)%nat ->
        m_op k = None ->
        m_stage code k s ->
                addr_in_log_sec e_static (_pc_addr s) = false.
Proof.
        intros Hk Hn Hst. rewrite (m_stage_pc code k s Hst).
        do 72 (destruct k as [| k];
                [first [vm_compute; reflexivity | cbn [m_op] in Hn; discriminate Hn] |]).
        lia.
Qed.

Lemma m_lab code k x s :
        m_op k = Some x ->
        m_stage code k s ->
                at_label e_static s = true
                /\ addr_in_log_sec e_static (_pc_addr s) = true.
Proof.
        intros Hop Hst. unfold at_label. rewrite (m_stage_pc code k s Hst).
        do 71 (destruct k as [| k];
                [cbn [m_op] in Hop; first [discriminate Hop | split; vm_compute; reflexivity] |]).
        cbn [m_op] in Hop. discriminate Hop.
Qed.

Lemma m_sp code k s :
        m_stage code k s ->
                abi_sp s = conf_stack_addr + conf_stack_size
                \/ abi_sp s = conf_stack_addr + conf_stack_size - 48.
Proof.
        intros (_ & _ & Hx). unfold abi_sp.
        change (conf_stack_addr + conf_stack_size) with 0x4000000000.
        do 72 (destruct k as [| k];
                [ cbn [m_regs] in Hx;
                  repeat match goal with H : _ /\ _ |- _ => destruct H end;
                  rewrite_regs; lia | ]).
        cbn [m_regs] in Hx. destruct Hx.
Qed.
