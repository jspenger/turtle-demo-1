(* SPDX-License-Identifier: NoAssertionLicense *)
(* GENERATED_BY_AI: CLAUDE_FABLE_5_2 OR OPUS_5_5 *)

(* thm_2: the invariant of a run (inv_stmt), by induction on the position:
        main at a stage, or in a call of tl_log entered at a label stage;
        the facts of E at every step. *)

Require Import Stdlib.Bool.Bool.
Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Strings.String.

Require Import turtle.tla.TLA.
Require Import turtle.gen.a_proof.
Require Import turtle.gen.l_proof.
Require Import turtle.compat.sail.riscv.prelude_all.
Require Import turtle.compat.sail.riscv.lib.unsafe.extern.prelude_all.
Require Import turtle.compat.sail.riscv.lib.unsafe.libc.prelude_all.
Require Import turtle.demo.log.exec_reset.
Require Import turtle.demo.log.conf_default.
Require Import turtle.demo.log.tl_log_impl.
Require Import turtle.demo.log.thm_def.
Require Import turtle.demo.log.thm_2_def.
Require Import turtle.demo.log.gen.log_if.
Require Import turtle.demo.log.gen.log_base.
Require Import turtle.demo.log.gen.log_master.
Require Import turtle.demo.log.gen.log2_if.
Require Import turtle.demo.log.gen.log2_run.
Require Import turtle.demo.log.gen.log2_call.
Require Import turtle.demo.log.gen.log2_indep.
Require Import turtle.demo.log.gen.log2_main.
Require Import turtle.demo.log.gen.log2_inv.
Require turtle.demo.log.gen.log_c_setup.
Require turtle.demo.log.gen.log_c_append.
Require turtle.demo.log.gen.log_c_read.
Require turtle.demo.log.gen.log_c_trunc.
Require turtle.demo.log.gen.log_c_flush.
Require turtle.demo.log.gen.log_c_stat.

Module FT := turtle.demo.log.tl_file_spec_tla.

(* ========================================================================== *)
(* The contracts                                                              *)
(* ========================================================================== *)

Definition contracts (x : op) : contract x :=
        match x return contract x with
                | Osetup  => log_c_setup.contract_setup
                | Oappend => log_c_append.contract_append
                | Oread   => log_c_read.contract_read
                | Otrunc  => log_c_trunc.contract_trunc
                | Oflush  => log_c_flush.contract_flush
                | Ostat   => log_c_stat.contract_stat
                end.

(* ========================================================================== *)
(* main and libc along the run                                                *)
(* ========================================================================== *)

(* At 0 or a reset: stage 0 of main. *)
Lemma start_stage (mu : behavior ((state * bool) * FT.state)) k :
        exec_static tl_log_impl_s (fun n => fst (mu n)) ->
        exec_linked main_s (fun n => fst (mu n)) ->
        (k = 0%nat \/ rb mu k = true) ->
                m_stage code_ok 0 (rs mu k).
Proof.
        intros HX HM Hk.
        destruct (wit_start (exec conf_default e_static (Some "main"%string)
                (Some (conf_stack_addr + conf_stack_size)%Z) tl_log_impl_s)
                (fun n => fst (mu n)) k HX Hk) as (w1 & Hw1 & A1).
        destruct (wit_start F_main (fun n => fst (mu n)) k HM Hk) as (w2 & Hw2 & A2).
        unfold wit_at in A1, A2.
        assert (E1 : w1 0%nat = rs mu k).
        { rewrite (A1 0%nat) by (intros j Hj; lia). rewrite Nat.add_0_r. reflexivity. }
        assert (E2 : w2 0%nat = rs mu k).
        { rewrite (A2 0%nat) by (intros j Hj; lia). rewrite Nat.add_0_r. reflexivity. }
        destruct Hw1 as (_ & _ & _ & Hs & _).
        pose proof (code_ok_init w1 Hs) as Hc. rewrite E1, <- E2 in Hc.
        rewrite <- E2. exact (m_start_exec code_ok w2 Hw2 Hc).
Qed.

(* The step of main at k. *)
Lemma main_next (mu : behavior ((state * bool) * FT.state)) k :
        exec_linked main_s (fun n => fst (mu n)) ->
        rb mu (S k) = false ->
                exec_next_src_1 (main_sec e_linked) (e_linked "main"%string) (rs mu k) (rs mu (S k))
                \/ rs mu k = rs mu (S k).
Proof.
        intros HM Hb.
        destruct (wit_pos F_main (fun n => fst (mu n)) k HM) as (w & m & Hw & E0 & E1).
        cbv beta in E0, E1. pose proof (E1 Hb) as E2.
        destruct Hw as (_ & _ & _ & _ & (_ & Hn) & _).
        pose proof (next_at w (exec_next_src_1 (main_sec e_linked) (e_linked "main"%string)) Hn m) as H.
        unfold rs. rewrite <- E0, <- E2. exact H.
Qed.

(* exit stays. *)
Lemma libc_exit (mu : behavior ((state * bool) * FT.state)) k :
        exec_reset (unsafe_libc e_linked) (fun n => fst (mu n)) ->
        rb mu (S k) = false ->
        _pc_addr (rs mu k) = e_linked "exit"%string ->
        abi_precond (rs mu k) ->
                rs mu (S k) = rs mu k.
Proof.
        intros HL Hb Hpc Ha.
        destruct (wit_pos (unsafe_libc e_linked) (fun n => fst (mu n)) k HL) as (w & m & Hw & E0 & E1).
        cbv beta in E0, E1. pose proof (E1 Hb) as E2.
        destruct Hw as (_ & Hx & _).
        pose proof (next_at w (fun s s' => _pc_addr s = e_linked "exit"%string ->
                abi_precond s -> s' = s) Hx m) as H.
        unfold rs in Hpc, Ha |- *. rewrite <- E0 in Hpc, Ha. rewrite <- E0, <- E2.
        destruct H as [H | H]; [exact (H Hpc Ha) | symmetry; exact H].
Qed.

(* The step of getrandom. *)
Lemma libc_getrandom (mu : behavior ((state * bool) * FT.state)) k :
        exec_reset (unsafe_libc e_linked) (fun n => fst (mu n)) ->
        rb mu (S k) = false ->
        rs mu (S k) <> rs mu k ->
        _pc_addr (rs mu k) = e_linked "getrandom"%string ->
        _getrandom_precond (rs mu k) ->
        abi_precond (rs mu k) ->
                _getrandom_stepcond (rs mu k) (rs mu (S k))
                /\ abi_stepcond (rs mu k) (rs mu (S k))
                /\ abi_opt_stepcond_return (rs mu k) (rs mu (S k)).
Proof.
        intros HL Hb Hne Hpc Hg Ha.
        destruct (wit_pos (unsafe_libc e_linked) (fun n => fst (mu n)) k HL) as (w & m & Hw & E0 & E1).
        cbv beta in E0, E1. pose proof (E1 Hb) as E2.
        destruct Hw as (_ & _ & (Hx & _)).
        pose proof (next_at w (fun s s' => _pc_addr s = e_linked "getrandom"%string ->
                _getrandom_precond s -> abi_precond s ->
                _getrandom_stepcond s s' /\ abi_stepcond s s' /\ abi_opt_stepcond_return s s')
                Hx m) as H.
        unfold rs in Hne, Hpc, Hg, Ha |- *. rewrite <- E0 in Hne, Hpc, Hg, Ha. rewrite <- E2 in Hne.
        rewrite <- E0, <- E2.
        destruct H as [H | H]; [exact (H Hpc Hg Ha) | exfalso; apply Hne; symmetry; exact H].
Qed.

(* ========================================================================== *)
(* The facts of E at a step                                                   *)
(* ========================================================================== *)

(* From tl_log. *)
Lemma efacts_in (mu : behavior ((state * bool) * FT.state)) k :
        addr_in_log_sec e_static (_pc_addr (rs mu k)) = true ->
                efacts mu k.
Proof.
        intros Hl. unfold efacts. cbv zeta. split; [| split].
        - intros Hi _. unfold pc_internal in Hi. rewrite Hl, andb_true_l in Hi.
          apply negb_false_iff in Hi. exact Hi.
        - intros H. rewrite Hl in H. discriminate H.
        - intros H. rewrite Hl in H. discriminate H.
Qed.

Lemma efacts_reset (mu : behavior ((state * bool) * FT.state)) k :
        run0 mu ->
        rb mu (S k) = true ->
                efacts mu k.
Proof.
        intros Hr Hb. destruct (q_reset mu Hr k Hb) as (Hs & _).
        destruct (start_out _ Hs) as (_ & Hl & Hi & _).
        unfold efacts. cbv zeta. split; [| split].
        - intros _ H. rewrite Hi in H. discriminate H.
        - intros _ H. rewrite Hl in H. discriminate H.
        - intros _ H. rewrite Hb in H. discriminate H.
Qed.

Lemma efacts_stut (mu : behavior ((state * bool) * FT.state)) k :
        rs mu (S k) = rs mu k ->
                efacts mu k.
Proof.
        intros E0. unfold efacts. cbv zeta. rewrite E0. split; [| split].
        - intros H1 H2. rewrite H1 in H2. discriminate H2.
        - intros H1 H2. rewrite (at_label_in _ H2) in H1. discriminate H1.
        - intros _ _ addr _. reflexivity.
Qed.

(* A step to a stage of main. *)
Lemma efacts_to (mu : behavior ((state * bool) * FT.state)) k st :
        (st < 72)%nat ->
        m_stage code_ok st (rs mu (S k)) ->
        (forall addr, addr_in_data_sec e_static (definitions.bv_unsigned addr) ->
                st_mem (rs mu (S k)) addr = st_mem (rs mu k) addr) ->
                efacts mu k.
Proof.
        intros Hk Hst Hm. unfold efacts. cbv zeta. split; [| split].
        - intros _ H. rewrite (m_shown code_ok st _ Hk Hst) in H. discriminate H.
        - intros _ H. destruct (m_op st) as [x |] eqn:Ho.
          + destruct (m_prog code_ok st _ Hst) as (_ & _ & Hc).
            exact (proj2 (m_call_at code_ok st x _ Ho Hst Hc)).
          + pose proof (m_out code_ok st _ Hk Ho Hst) as Hl.
            rewrite (at_label_in _ H) in Hl. discriminate Hl.
        - intros _ _. exact Hm.
Qed.

(* ========================================================================== *)
(* The invariant                                                              *)
(* ========================================================================== *)

Lemma ret_none st x :
        m_op st = Some x ->
                m_op (m_ret st) = None.
Proof.
        intros H.
        do 71 (destruct st as [| st];
                [cbn [m_op] in H; first [discriminate H | reflexivity] |]).
        cbn [m_op] in H. discriminate H.
Qed.

Lemma entry_agree (mu mu' : behavior ((state * bool) * FT.state)) x i K :
        (forall n, (n <= K)%nat -> mu' n = mu n) ->
        (i <= K)%nat ->
        entry mu x i ->
                entry mu' x i.
Proof.
        intros Ha Hi (Hpc & i' & -> & Hb & Hl). unfold entry, rs, rb in *. split.
        - rewrite (Ha (S i') Hi). exact Hpc.
        - exists i'. split; [reflexivity |].
          rewrite (Ha (S i') Hi), (Ha i' ltac:(lia)). split; assumption.
Qed.

Lemma inside_agree (mu mu' : behavior ((state * bool) * FT.state)) i n K :
        (forall n, (n <= K)%nat -> mu' n = mu n) ->
        (n <= K)%nat ->
        inside mu i n ->
                inside mu' i n.
Proof.
        intros Ha Hn (Hin & Hk). split; [exact Hin |]. intros k Hk'.
        unfold rs, rb. rewrite (Ha k ltac:(lia)). exact (Hk k Hk').
Qed.

(* The return of a call: the stage after it. *)
Lemma inv_ret (mu : behavior ((state * bool) * FT.state)) x i st K :
        run0 mu ->
        (forall k, (k <= K)%nat -> efacts mu k) ->
        m_op st = Some x ->
        m_stage code_ok st (rs mu i) ->
        entry mu x i ->
        inside mu i K ->
        rb mu (S K) = false ->
        addr_in_log_sec e_static (_pc_addr (rs mu (S K))) = false ->
                (m_ret st < 72)%nat /\ m_stage code_ok (m_ret st) (rs mu (S K)).
Proof.
        intros Hr He Ho Hst Hen Hin Hb Hl.
        destruct (run_trunc mu (S K) Hr (fun k Hk => He k ltac:(lia))) as (mu' & Hr' & Ha).
        assert (Hi : (i <= K)%nat) by (destruct Hin as (H & _); exact H).
        assert (E1 : rs mu' i = rs mu i) by (unfold rs; rewrite (Ha i ltac:(lia)); reflexivity).
        assert (E2 : rs mu' (S K) = rs mu (S K)) by (unfold rs; rewrite (Ha (S K) ltac:(lia)); reflexivity).
        assert (E3 : rb mu' (S K) = rb mu (S K)) by (unfold rb; rewrite (Ha (S K) ltac:(lia)); reflexivity).
        pose proof (entry_agree mu mu' x i (S K) Ha ltac:(lia) Hen) as Hen'.
        pose proof (inside_agree mu mu' i K (S K) Ha ltac:(lia) Hin) as Hin'.
        rewrite <- E3 in Hb. rewrite <- E2 in Hl.
        destruct (call_ret mu' Hr' contracts x i K Hen' Hin' Hb Hl) as (Hpc & Hs & Hc & Hm).
        rewrite E1, E2 in Hpc, Hs, Hm. rewrite E2 in Hc.
        destruct (m_call_ret code_ok code_ok_keep st x _ _ Ho Hst Hpc Hs Hc Hm) as (Hlt & _ & Hst').
        split; [exact Hlt | exact Hst'].
Qed.

(* A step to a stage from a stage without a call. *)
Lemma inv_to (mu : behavior ((state * bool) * FT.state)) K st st' :
        (st < 72)%nat ->
        m_op st = None ->
        m_stage code_ok st (rs mu K) ->
        rb mu (S K) = false ->
        (st' < 72)%nat ->
        m_stage code_ok st' (rs mu (S K)) ->
                Inv mu (S K).
Proof.
        intros Hk Ho Hst Hb Hk' Hst'.
        destruct (m_op st') as [x |] eqn:Ho'.
        - right. exists x, (S K), st'. split; [exact Hk' |]. split; [exact Ho' |].
          split; [exact Hst' |].
          destruct (m_prog code_ok st' _ Hst') as (_ & _ & Hc).
          destruct (m_call_at code_ok st' x _ Ho' Hst' Hc) as (Hpc & _).
          destruct (m_lab code_ok st' x _ Ho' Hst') as (_ & Hl).
          split.
          + split; [exact Hpc |]. exists K. split; [reflexivity |]. split; [exact Hb |].
            exact (m_out code_ok st _ Hk Ho Hst).
          + split; [lia |]. intros k Hk2. assert (Ek : k = S K) by lia. subst k.
            split; [exact Hl | intros H; lia].
        - left. exists st'. split; [exact Hk' |]. split; [exact Ho' | exact Hst'].
Qed.

(* From a stage without a call. *)
Lemma inv_out (mu : behavior ((state * bool) * FT.state)) K st :
        run0 mu ->
        exec_static tl_log_impl_s (fun n => fst (mu n)) ->
        exec_reset (unsafe_libc e_linked) (fun n => fst (mu n)) ->
        exec_linked main_s (fun n => fst (mu n)) ->
        (st < 72)%nat ->
        m_op st = None ->
        m_stage code_ok st (rs mu K) ->
                Inv mu (S K) /\ efacts mu K.
Proof.
        intros Hr HX HL HM Hk Ho Hst.
        destruct (rb mu (S K)) eqn:Hb.
        { split; [| exact (efacts_reset mu K Hr Hb)].
          left. exists 0%nat. split; [lia |]. split; [reflexivity |].
          exact (start_stage mu (S K) HX HM (or_intror Hb)). }
        destruct (excluded_middle (rs mu (S K) = rs mu K)) as [Es | Hne].
        { split; [| exact (efacts_stut mu K Es)].
          left. exists st. split; [exact Hk |]. split; [exact Ho |]. rewrite Es. exact Hst. }
        destruct (m_kinds st Hk) as [Hm | [(x & Hx) | Hr3]].
        - (* an instruction of main *)
          destruct (main_next mu K HM Hb) as [Hn | Es]; [| exfalso; apply Hne; symmetry; exact Es].
          destruct (Hn (m_in_main code_ok st _ Hm Hst)) as [H1 | H2].
          + destruct (m_step1 code_ok code_ok_keep st _ _ Hm Hst H1) as (_ & Hmem & (st' & Hk' & _ & Hst')).
            split; [exact (inv_to mu K st st' Hk Ho Hst Hb Hk' Hst') |].
            apply (efacts_to mu K st' Hk' Hst'). intros a _. rewrite Hmem. reflexivity.
          + destruct (m_tick code_ok code_ok_keep st _ _ Hst H2) as (Hst' & _ & Hmem).
            split; [exact (inv_to mu K st st Hk Ho Hst Hb Hk Hst') |].
            apply (efacts_to mu K st Hk Hst'). intros a _. rewrite Hmem. reflexivity.
        - rewrite Ho in Hx. discriminate Hx.
        - assert (Hgr : (st = 64%nat \/ st = 65%nat) \/ st = 71%nat)
                  by (destruct Hr3 as [H | [H | H]]; [left; left | left; right | right]; exact H).
          destruct Hgr as [Hgr | Hx].
          + (* getrandom *)
            destruct (m_getrandom_at code_ok st _ Hgr Hst) as (Hpc & Hp & Ha).
            destruct (libc_getrandom mu K HL Hb Hne Hpc Hp Ha) as (H1 & H2 & H3).
            destruct (m_getrandom_ret code_ok code_ok_keep st _ _ Hgr Hst H1 H2 H3)
                    as (Hk' & _ & Hst' & Hm').
            split; [exact (inv_to mu K st (m_ret st) Hk Ho Hst Hb Hk' Hst') |].
            exact (efacts_to mu K (m_ret st) Hk' Hst' Hm').
          + (* exit *)
            subst st. destruct (m_exit_at code_ok _ Hst) as (Hpc & Ha).
            exfalso. exact (Hne (libc_exit mu K HL Hb Hpc Ha)).
Qed.

(* From a position in a call. *)
Lemma inv_in (mu : behavior ((state * bool) * FT.state)) K x i st :
        run0 mu ->
        exec_static tl_log_impl_s (fun n => fst (mu n)) ->
        exec_linked main_s (fun n => fst (mu n)) ->
        (forall k, (k < K)%nat -> efacts mu k) ->
        (st < 72)%nat ->
        m_op st = Some x ->
        m_stage code_ok st (rs mu i) ->
        entry mu x i ->
        inside mu i K ->
                Inv mu (S K) /\ efacts mu K.
Proof.
        intros Hr HX HM He Hk Ho Hst Hen Hin.
        assert (HeK : efacts mu K).
        { apply efacts_in. destruct Hin as (Hi & Ha). exact (proj1 (Ha K ltac:(lia))). }
        split; [| exact HeK].
        destruct (rb mu (S K)) eqn:Hb.
        - left. exists 0%nat. split; [lia |]. split; [reflexivity |].
          exact (start_stage mu (S K) HX HM (or_intror Hb)).
        - destruct (addr_in_log_sec e_static (_pc_addr (rs mu (S K)))) eqn:Hl.
          + right. exists x, i, st. split; [exact Hk |]. split; [exact Ho |].
            split; [exact Hst |]. split; [exact Hen |].
            destruct Hin as (Hi & Ha). split; [lia |]. intros k Hk2.
            destruct (Nat.eq_dec k (S K)) as [-> | Hne].
            * split; [exact Hl | intros _; exact Hb].
            * exact (Ha k ltac:(lia)).
          + assert (He' : forall k, (k <= K)%nat -> efacts mu k).
            { intros k Hk2. destruct (Nat.eq_dec k K) as [-> | Hne]; [exact HeK | apply He; lia]. }
            destruct (inv_ret mu x i st K Hr He' Ho Hst Hen Hin Hb Hl) as (Hk' & Hst').
            left. exists (m_ret st). split; [exact Hk' |].
            split; [exact (ret_none st x Ho) | exact Hst'].
Qed.

Lemma inv_proof :
        inv_stmt.
Proof.
        intros mu Hr HX HL HM K. induction K as [| K (HI & He)].
        - split; [| intros k Hk; lia].
          left. exists 0%nat. split; [lia |]. split; [reflexivity |].
          exact (start_stage mu 0 HX HM (or_introl eq_refl)).
        - assert (H : Inv mu (S K) /\ efacts mu K).
          { destruct HI as [(st & Hk & Ho & Hst) | (x & i & st & Hk & Ho & Hst & Hen & Hin)].
            - exact (inv_out mu K st Hr HX HL HM Hk Ho Hst).
            - exact (inv_in mu K x i st Hr HX HM He Hk Ho Hst Hen Hin). }
          destruct H as (HI' & HeK). split; [exact HI' |].
          intros k Hk. destruct (Nat.eq_dec k K) as [-> | Hne]; [exact HeK | apply He; lia].
Qed.
