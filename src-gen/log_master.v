(* SPDX-License-Identifier: NoAssertionLicense *)
(* GENERATED_BY_AI: CLAUDE_FABLE_5_2 OR OPUS_5_5 *)

(* A run (log_if.run) from a behaviour of the implementation, its file and
        its environment. *)

Require Import Stdlib.Bool.Bool.
Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Strings.String.

Require Import turtle.tla.TLA.
Require Import turtle.gen.a_proof.
Require Import turtle.gen.b_proof.
Require Import turtle.gen.e_proof.
Require Import turtle.gen.f_proof.
Require Import turtle.gen.j_proof.
Require Import turtle.gen.l_proof.
Require Import turtle.compat.sail.riscv.prelude_all.
Require Import turtle.compat.sail.riscv.lib.unsafe.extern.prelude_all.
Require Import turtle.demo.log.exec_reset.
Require Import turtle.demo.log.conf_default.
Require Import turtle.demo.log.tl_log_impl.
Require Import turtle.demo.log.tl_log_spec.
Require Import turtle.demo.log.thm_def.
Require Import turtle.demo.log.gen.log_mem.
Require Import turtle.demo.log.gen.log_if.
Require Import turtle.demo.log.gen.log_base.
Require Import turtle.demo.log.gen.log2_if.
Require turtle.demo.log.tl_file_spec.

Module FT := turtle.demo.log.tl_file_spec_tla.
Module FG := turtle.demo.log.tl_file_spec.
Module T := rv64d_types.

Lemma steq_map {St1 St2 : Type} (f : St1 -> St2) (b c : behavior St1) :
        util_stuttering_equivalent b c ->
                util_stuttering_equivalent (fun n => f (b n)) (fun n => f (c n)).
Proof.
        intros (p & q & Hp & Hq & Sp & Sq & H). exists p, q.
        split; [exact Hp |]. split; [exact Hq |].
        split; [exact Sp |]. split; [exact Sq |].
        intros n. cbv beta. rewrite (H n). reflexivity.
Qed.

(* ========================================================================== *)
(* Indices of stuttering equivalent behaviours                                *)
(* ========================================================================== *)

Lemma se_at {St : Type} (b c : behavior St) :
        util_stuttering_equivalent b c ->
                forall k, exists j, b j = c k.
Proof.
        intros (f & g & Hf & Hg & Sf & Sg & H) k.
        destruct (Sg k) as (n & Hn). exists (f n). rewrite H, Hn. reflexivity.
Qed.

(* From some index of `c` on, the states and the steps of `c` are those of
        `b` from `i` on. *)
Lemma se_from {St : Type} (b c : behavior St) :
        util_stuttering_equivalent b c ->
                forall i, exists m,
                (forall k, (m <= k)%nat -> exists j, (i <= j)%nat /\ b j = c k)
                /\ (forall k, (m <= k)%nat -> c k <> c (S k) ->
                        exists j, (i <= j)%nat /\ b j = c k /\ b (S j) = c (S k)).
Proof.
        intros (f & g & Hf & Hg & Sf & Sg & H) i.
        destruct (Sf i) as (n0 & Hn0). exists (g n0). split.
        - intros k Hk. destruct (Sg k) as (n & Hn).
          destruct (Nat.le_gt_cases n0 n) as [Hle | Hlt].
          + exists (f n). split.
            * rewrite <- Hn0. exact (util_monotone_le f Hf n0 n Hle).
            * rewrite H, Hn. reflexivity.
          + exists (f n0). split; [lia |].
            pose proof (util_monotone_le g Hg n n0 (Nat.lt_le_incl _ _ Hlt)).
            assert (E : g n0 = k) by lia. rewrite H, E. reflexivity.
        - intros k Hk Hne.
          destruct (util_monotone_surjective_cross g Hg Sg k) as (n & Hn1 & Hn2).
          assert (Hle : (n0 <= n)%nat).
          { destruct (Nat.le_gt_cases n0 n) as [Hle | Hlt]; [exact Hle |].
            pose proof (util_monotone_le g Hg (S n) n0 Hlt). lia. }
          destruct (util_monotone_surjective_step f Hf Sf n) as [E | E].
          + exfalso. apply Hne. rewrite <- Hn2. rewrite <- Hn1. rewrite <- !H, E. reflexivity.
          + exists (f n). split; [rewrite <- Hn0; exact (util_monotone_le f Hf n0 n Hle) |].
            split.
            * rewrite H, Hn1. reflexivity.
            * rewrite <- E, H, Hn2. reflexivity.
Qed.

(* The last reset up to `j`. *)
Lemma last_reset (sigma : behavior (state * bool)) j :
        exists r, (r <= j)%nat
        /\ (r = 0%nat \/ snd (sigma r) = true)
        /\ forall u, (r < u <= j)%nat -> snd (sigma u) = false.
Proof.
        induction j as [| j IH].
        - exists 0%nat. split; [lia |]. split; [left; reflexivity |]. intros u Hu. lia.
        - destruct (snd (sigma (S j))) eqn:E.
          + exists (S j). split; [lia |]. split; [right; exact E |]. intros u Hu. lia.
          + destruct IH as (r & Hr & Hr0 & Hu). exists r. split; [lia |]. split; [exact Hr0 |].
            intros u Hu'. destruct (Nat.eq_dec u (S j)) as [-> | Hne]; [exact E |].
            apply Hu. lia.
Qed.

(* ========================================================================== *)
(* TLA at an index                                                            *)
(* ========================================================================== *)

Definition two {St : Type} (a a' : St) : behavior St :=
        fun n => match n with O => a | S _ => a' end.

(* Weak fairness at an index, with the change of the state. *)
Lemma wf_at_ns {St : Type} (b : behavior St) (A : St -> St -> Prop) :
        (\wf (\lift2 A) \sub (fun s => s))%tla b ->
                forall i,
                (forall j, exists s', A (b (i + j)%nat) s' /\ b (i + j)%nat <> s') ->
                        exists m,
                        A (b (i + m)%nat) (b (S (i + m)))
                        /\ b (i + m)%nat <> b (S (i + m)).
Proof.
        intros H i Hen. specialize (H i).
        unfold Implication in H.
        destruct H as (m & Hm & Hne).
        - intros j. destruct (Hen j) as (s' & Ha & Hne).
          exists (fun n => match n with O => b (i + j)%nat | S _ => s' end).
          unfold NonStutter, And, Not, Unchanged. unfold Lift2, util_suffix.
          rewrite Nat.add_0_r. split; [reflexivity |]. split; assumption.
        - exists m.
          unfold Not, Unchanged, Lift2, util_suffix in Hm, Hne.
          rewrite Nat.add_0_r, Nat.add_1_r, Nat.add_succ_r in Hm, Hne.
          split; [exact Hm | exact Hne].
Qed.

(* ========================================================================== *)
(* The program                                                                *)
(* ========================================================================== *)

Definition Fx : property state :=
        exec conf_default e_static (Some "main"%string)
                (Some (conf_stack_addr + conf_stack_size)%Z) tl_log_impl_s.

Lemma init_src_in e l beh sym sec :
        exec_init_src e l beh ->
        In (sym, sec) l ->
                exec_init_src_1 sec (e sym) (beh 0%nat).
Proof.
        induction l as [| [sym' sec'] l IH]; intros H Hin; [destruct Hin |].
        destruct H as (Ht & Hh). destruct Hin as [E | Hin].
        - injection E as <- <-. exact Hh.
        - exact (IH Ht Hin).
Qed.

Lemma next_src_in e l beh sym sec :
        exec_next_src e l beh ->
        In (sym, sec) l ->
                ([][\lift2 (exec_next_src_1 sec (e sym))]_exec_vars)%tla beh.
Proof.
        induction l as [| [sym' sec'] l IH]; intros H Hin; [destruct Hin |].
        destruct H as (Ht & Hh). destruct Hin as [E | Hin].
        - injection E as <- <-. exact Hh.
        - exact (IH Ht Hin).
Qed.

Lemma fair_src_in e l beh sym sec :
        exec_fair_src e l beh ->
        In (sym, sec) l ->
                (\wf (\lift2 (exec_fair_src_1 sec (e sym))) \sub exec_vars)%tla beh.
Proof.
        induction l as [| [sym' sec'] l IH]; intros H Hin; [destruct Hin |].
        destruct H as (Ht & Hh). destruct Hin as [E | Hin].
        - injection E as <- <-. exact Hh.
        - exact (IH Ht Hin).
Qed.

Lemma sec_in x :
        In (op_name x, sec_of x) (tl_log_impl_s e_static)
        /\ e_static (op_name x) = op_addr x.
Proof.
        unfold tl_log_impl_s.
        destruct x; (split; [| reflexivity]).
        - right. left. reflexivity.
        - do 2 right. left. reflexivity.
        - do 3 right. left. reflexivity.
        - do 4 right. left. reflexivity.
        - do 5 right. left. reflexivity.
        - do 6 right. left. reflexivity.
Qed.

Lemma sec_size x :
        _section_size (sec_of x) =
                match x with
                        | Osetup  => 220
                        | Oappend => 260
                        | Oread   => 96
                        | Otrunc  => 56
                        | Oflush  => 232
                        | Ostat   => 84
                        end%Z.
Proof.
        destruct x; reflexivity.
Qed.

Lemma mem_read_1 m a :
        definitions.bv_unsigned (_mem_read m (definitions.Z_to_bv 64 a) 1) = mb m a.
Proof.
        unfold _mem_read. rewrite definitions.Z_to_bv_unsigned.
        change (definitions.bv_seq (definitions.Z_to_bv 64 a) (Z.of_N 1))
                with (List.map (definitions.bv_add_Z (definitions.Z_to_bv 64 a)) (0%Z :: nil)).
        cbn [List.map]. rewrite !bv_add_Z_64.
        unfold definitions.little_endian_to_bv. simpl.
        fold (mb m (a + 0)%Z). rewrite Z.add_0_r.
        rewrite ?Z.lor_0_r.
        unfold definitions.bv_wrap, definitions.bv_modulus.
        change (2 ^ Z.of_N (8 * 1))%Z with 256%Z.
        apply Z.mod_small. apply mb_range.
Qed.

Lemma init_data_repeat b n addr s :
        _init_s_data (repeat (s_byte b) n) addr s ->
                forall i, (0 <= i < Z.of_nat n)%Z ->
                        st_mem_read s (definitions.Z_to_bv 64 (addr + i)) 1 = b.
Proof.
        revert addr. induction n as [| n IH]; intros addr H i Hi; [lia |].
        destruct H as (Ht & Hh).
        destruct (Z.eq_dec i 0) as [-> | Hne].
        - rewrite Z.add_0_r. exact Hh.
        - replace (addr + i)%Z with (addr + 1 + (i - 1))%Z by lia.
          apply IH; [exact Ht | lia].
Qed.

(* A state where the program starts. *)
Lemma Fx_init beh :
        Fx beh ->
                start (beh 0%nat).
Proof.
        intros (_ & Hpc & _ & Hsrc & _). split; [exact Hpc |].
        intros a Ha.
        assert (Hin : In (".tl_log"%string, _tl_log_sec) (tl_log_impl_s e_static))
                by (left; reflexivity).
        pose proof (init_src_in _ _ _ _ _ Hsrc Hin) as Hd.
        change (_init_s_data (repeat (s_byte (definitions.Z_to_bv 8 0)) 48)
                0x100000 (beh 0%nat)) in Hd.
        unfold in_tl, TL in Ha. apply andb_true_iff in Ha.
        destruct Ha as (Ha1 & Ha2). apply Z.leb_le in Ha1. apply Z.ltb_lt in Ha2.
        pose proof (init_data_repeat _ _ _ _ Hd (a - 0x100000) ltac:(cbn; lia)) as H.
        replace (0x100000 + (a - 0x100000))%Z with a in H by lia.
        rewrite <- mem_read_1. unfold st_mem_read in H. rewrite H. reflexivity.
Qed.

Lemma Fx_next beh x :
        Fx beh ->
                forall t,
                exec_next_src_1 (sec_of x) (op_addr x) (beh t) (beh (S t))
                \/ beh t = beh (S t).
Proof.
        intros (_ & _ & _ & _ & Hn & _) t.
        destruct (sec_in x) as (Hin & He).
        pose proof (next_src_in _ _ _ _ _ Hn Hin) as H. rewrite He in H.
        exact (next_at beh _ H t).
Qed.

Lemma Fx_fair beh x :
        Fx beh ->
                (\wf (\lift2 (exec_fair_src_1 (sec_of x) (op_addr x))) \sub (fun s => s))%tla beh.
Proof.
        intros (_ & _ & _ & _ & _ & Hf).
        destruct (sec_in x) as (Hin & He).
        pose proof (fair_src_in _ _ _ _ _ Hf Hin) as H. rewrite He in H.
        exact H.
Qed.

(* A segment of the program: from a reset (or 0) to the next. *)
Lemma seg (sigma : behavior (state * bool)) :
        exec_static tl_log_impl_s sigma ->
                forall r, (r = 0%nat \/ snd (sigma r) = true) ->
                        exists beh, Fx beh
                        /\ forall t,
                                (forall u, (r < u <= r + t)%nat -> snd (sigma u) = false) ->
                                        beh t = fst (sigma (r + t)%nat).
Proof.
        intros (H0 & H1 & H2) r Hr.
        destruct Hr as [-> | Hr].
        - destruct H1 as (beh & Hb & Ha). exists beh. split; [exact Hb |].
          intros t Ht. apply Ha. intros u Hu. apply Ht. lia.
        - pose proof (H2 r) as H3. unfold Implication in H3.
          destruct H3 as (beh & Hb & Ha).
          + unfold Lift1, util_suffix. rewrite Nat.add_0_r. exact Hr.
          + exists beh. split; [exact Hb |].
            intros t Ht. exact (Ha t (fun u Hu => Ht (r + u)%nat ltac:(lia))).
Qed.

(* ========================================================================== *)
(* The facts of the system                                                    *)
(* ========================================================================== *)

Lemma at_label_in s :
        at_label e_static s = true ->
                addr_in_log_sec e_static (_pc_addr s) = true.
Proof.
        unfold at_label. intros H.
        repeat (apply orb_true_iff in H; destruct H as [H | H]);
                apply Z.eqb_eq in H; rewrite H; reflexivity.
Qed.

Lemma in_tl_range a :
        in_tl a = true ->
                (0x100000 <= a < 0x100030)%Z.
Proof.
        unfold in_tl, TL. intros H. apply andb_true_iff in H.
        destruct H as (H1 & H2). apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia.
Qed.

(* The data of tl_log, from the memory of its data section. *)
Lemma data_same s s' :
        (forall addr,
                addr_in_data_sec e_static (definitions.bv_unsigned addr) ->
                        st_mem s' addr = st_mem s addr) ->
                tl_same s s'.
Proof.
        intros A a Ha. unfold mb. rewrite A; [reflexivity |].
        apply data_sec_in_tl. pose proof (in_tl_range a Ha).
        rewrite definitions.Z_to_bv_small; [exact Ha |].
        unfold definitions.bv_modulus. cbn. lia.
Qed.

Definition fname (x : fop) : string :=
        match x with
                | Fsetup  => "tl_file_setup"
                | Fpread  => "tl_file_pread"
                | Fpwrite => "tl_file_pwrite"
                | Fsync   => "tl_file_fdatasync"
                end.

Lemma fop_at_iff s x :
        fop_at s = Some x <-> _pc_addr s = e_static (fname x).
Proof.
        unfold fop_at. cbv zeta.
        assert (E1 : e_static (fname Fsetup) = 0x14000%Z) by reflexivity.
        assert (E2 : e_static (fname Fpread) = 0x14100%Z) by reflexivity.
        assert (E3 : e_static (fname Fpwrite) = 0x14200%Z) by reflexivity.
        assert (E4 : e_static (fname Fsync) = 0x14300%Z) by reflexivity.
        destruct x; rewrite ?E1, ?E2, ?E3, ?E4;
                destruct (Z.eqb_spec (_pc_addr s) 0x14000);
                destruct (Z.eqb_spec (_pc_addr s) 0x14100);
                destruct (Z.eqb_spec (_pc_addr s) 0x14200);
                destruct (Z.eqb_spec (_pc_addr s) 0x14300);
                cbv iota; split; intros H;
                first [discriminate | reflexivity | lia | exfalso; lia].
Qed.

Lemma code_nofile s :
        in_code s ->
                fop_at s = None.
Proof.
        intros (x & Hx). unfold in_sec in Hx. rewrite sec_size in Hx.
        assert (Hp : (_pc_addr s < 0x14000)%Z) by (destruct x; cbn [op_addr] in Hx; lia).
        unfold fop_at. cbv zeta.
        destruct (Z.eqb_spec (_pc_addr s) 0x14000); [lia |].
        destruct (Z.eqb_spec (_pc_addr s) 0x14100); [lia |].
        destruct (Z.eqb_spec (_pc_addr s) 0x14200); [lia |].
        destruct (Z.eqb_spec (_pc_addr s) 0x14300); [lia |].
        reflexivity.
Qed.

(* The step of the file returns to `ra`. *)
Lemma stepcond_ret s sr s' sr' y :
        fop_at s = Some y ->
        fpre y s (FT.st_setup sr) ->
        FG.tl_file_stepcond e_static s sr s' sr' ->
                _pc_addr s' = abi_ra s.
Proof.
        intros Hy Hp (H1 & H2 & H3 & H4). apply fop_at_iff in Hy.
        destruct y.
        - exact (proj2 (proj2 (proj1 (H1 Hy Hp)))).
        - exact (proj1 (proj2 (proj2 (H2 Hy Hp)))).
        - exact (proj2 (proj2 (proj1 (H3 Hy Hp)))).
        - exact (proj2 (proj2 (proj1 (H4 Hy Hp)))).
Qed.

Lemma fair_ret s sr s' sr' :
        FG.tl_file_fair e_static s sr s' sr' ->
                _pc_addr s' = abi_ra s.
Proof.
        intros [(_ & _ & H) | [(_ & _ & H) | [(_ & _ & H) | (_ & _ & H)]]].
        - exact (proj2 (proj2 (proj1 H))).
        - exact (proj1 (proj2 (proj2 H))).
        - exact (proj2 (proj2 (proj1 H))).
        - exact (proj2 (proj2 (proj1 H))).
Qed.

(* The return of a call of the file: the PC is `ra`. *)
Definition ret_st (s : state) : state :=
        st_regs_write s (T.R_bitvector_64 T.PC) (definitions.Z_to_bv 64 (abi_ra s)).

Lemma ret_st_stepcond s :
        FG.stepcond s (ret_st s).
Proof.
        assert (Ho : only (T.R_bitvector_64 T.PC :: nil) s (ret_st s)).
        { exact (only_set_reg (T.R_bitvector_64 T.PC :: nil) (T.R_bitvector_64 T.PC) _ s s
                eq_refl (only_refl _ _)). }
        split; [| split].
        - apply (abi_stepcond_only (T.R_bitvector_64 T.PC :: nil)); [reflexivity | exact Ho].
        - reflexivity.
        - unfold abi_opt_stepcond_return. apply reg_pc.
          + unfold reg. exact (lookup_set_same _ _ s).
          + pose proof (definitions.bv_unsigned_in_range _
                (st_regs_read s (T.R_bitvector_64 T.x1))) as H.
            unfold definitions.bv_modulus in H. exact H.
Qed.

Lemma ret_st_pc s :
        _pc_addr (ret_st s) = abi_ra s.
Proof.
        exact (proj2 (proj2 (ret_st_stepcond s))).
Qed.

Definition ret_res (y : fop) (s s' : state) : FT.res :=
        match y with
                | Fsetup  => FT.res_setup (abi_signed_res0 s')
                | Fpread  => FT.res_pread (abi_signed_res0 s')
                                (FG._mem_bytes s' (abi_arg0 s) (abi_signed_res0 s'))
                | Fpwrite => FT.res_pwrite (abi_signed_res0 s')
                | Fsync   => FT.res_fdatasync (abi_signed_res0 s')
                end.

Lemma ret_fair y s sr :
        fop_at s = Some y ->
        fpre y s (FT.st_setup sr) ->
                FG.tl_file_fair e_static s sr (ret_st s)
                        (FT.Build_state false None (FT.st_setup sr) (FT.st_log sr)
                                (FT.st_arg sr) (ret_res y s (ret_st s))).
Proof.
        intros Hy Hp. apply fop_at_iff in Hy. pose proof (ret_st_stepcond s) as Hc.
        destruct y.
        - left. split; [exact Hy |]. split; [exact Hp |]. split; [exact Hc | reflexivity].
        - right. left. split; [exact Hy |]. split; [exact Hp |].
          destruct Hc as (Ha & Hm & Hr). split; [exact Ha |]. split.
          + intros a _. rewrite <- Hm. reflexivity.
          + split; [exact Hr | reflexivity].
        - right. right. left. split; [exact Hy |]. split; [exact Hp |].
          split; [exact Hc | reflexivity].
        - right. right. right. split; [exact Hy |]. split; [exact Hp |].
          split; [exact Hc | reflexivity].
Qed.

(* ========================================================================== *)
(* E at an index                                                              *)
(* ========================================================================== *)

Lemma E_at (sigma : behavior (state * bool)) :
        E e_static sigma ->
                forall j,
                (pc_internal e_static (fst (sigma j)) = false ->
                        pc_internal e_static (fst (sigma (S j))) = true ->
                                at_label e_static (fst (sigma j)) = true)
                /\ (addr_in_log_sec e_static (_pc_addr (fst (sigma j))) = false ->
                        at_label e_static (fst (sigma (S j))) = true ->
                                E_precond e_static (fst (sigma (S j))))
                /\ (addr_in_log_sec e_static (_pc_addr (fst (sigma j))) = false ->
                        snd (sigma (S j)) = false ->
                                forall addr,
                                addr_in_data_sec e_static (definitions.bv_unsigned addr) ->
                                        st_mem (fst (sigma (S j))) addr = st_mem (fst (sigma j)) addr).
Proof.
        intros HE j. specialize (HE j). unfold Lift2, util_suffix in HE.
        rewrite Nat.add_0_r, Nat.add_1_r in HE. exact HE.
Qed.

(* ========================================================================== *)
(* The file along the witness                                                 *)
(* ========================================================================== *)

(* The step and the fairness of unsafe_tl_file. *)
Definition fact (s s' : (state * bool) * FT.state) : Prop :=
        (snd (fst s') = true <-> FT._st_reset (snd s') = true)
        /\ (FT._st_reset (snd s') = false ->
                FG.tl_file_stepcond e_static (fst (fst s)) (snd s) (fst (fst s')) (snd s')).

Definition ffair (s s' : (state * bool) * FT.state) : Prop :=
        FT._st_reset (snd s') = false
        /\ FG.tl_file_fair e_static (fst (fst s)) (snd s) (fst (fst s')) (snd s').

(* A step of the file spec, as its six cases. *)
Ltac fnext H :=
        unfold FT.next, FT.next_extrn, FT.next_reset, FT.next_op, FT.next_op_setup,
                FT.next_op_pread, FT.next_op_pwrite, FT.next_op_fdatasync, Or, Lift2, two in H;
        cbv beta iota in H.

Lemma fspec_mu (mu : behavior ((state * bool) * FT.state)) :
        (\rel_map (fun sr (s : state * bool * FT.state) => sr = snd s) FT.spec)%tla mu ->
                (FT.st_setup (snd (mu 0%nat)) = None /\ FT.st_log (snd (mu 0%nat)) = nil)
                /\ forall k,
                        snd (mu k) = snd (mu (S k))
                        \/ FT.next (two (snd (mu k)) (snd (mu (S k)))).
Proof.
        intros (b1 & Hse & Hsp).
        assert (Hq : util_stuttering_equivalent b1 (fun n => snd (mu n))).
        { destruct Hse as (f & g & Hf & Hg & Sf & Sg & H). exists f, g.
          split; [exact Hf |]. split; [exact Hg |].
          split; [exact Sf |]. split; [exact Sg |]. exact H. }
        destruct Hsp as (Hi & Hn & _). split.
        - pose proof (stuttering_equivalent_head _ _ Hq) as H0. cbv beta in H0.
          rewrite <- H0. exact Hi.
        - intros k. destruct (stuttering_equivalent_step _ _ Hq k) as [E | (j & E0 & E1)].
          + left. exact E.
          + destruct (next_at b1 (fun a a' => FT.next (two a a')) Hn j) as [H | H].
            * right. cbv beta in E0, E1. rewrite <- E0, <- E1. exact H.
            * left. cbv beta in E0, E1. rewrite <- E0, <- E1. exact H.
Qed.

(* The witness: a behaviour of the program, its environment and its file. *)
Lemma m_sym
                (sigma : behavior (state * bool)) (mu : behavior ((state * bool) * FT.state))
                (HM : util_stuttering_equivalent (fun n => fst (mu n)) sigma) :
        util_stuttering_equivalent sigma (fun n => fst (mu n)).
Proof.
        exact (stuttering_equivalent_sym _ _ HM).
Qed.

(* The step of the machine at `k`: one of sigma, or none. *)
Lemma m_step
                (sigma : behavior (state * bool)) (mu : behavior ((state * bool) * FT.state))
                (HM : util_stuttering_equivalent (fun n => fst (mu n)) sigma) k :
        fst (mu k) = fst (mu (S k))
        \/ exists j, sigma j = fst (mu k) /\ sigma (S j) = fst (mu (S k)).
Proof.
        exact (stuttering_equivalent_step _ _ (m_sym sigma mu HM) k).
Qed.

Lemma m_at
                (sigma : behavior (state * bool)) (mu : behavior ((state * bool) * FT.state))
                (HM : util_stuttering_equivalent (fun n => fst (mu n)) sigma) k :
        exists j, sigma j = fst (mu k).
Proof.
        exact (se_at _ _ (m_sym sigma mu HM) k).
Qed.

Lemma lab_at
                (mu : behavior ((state * bool) * FT.state))
                (HG : forall k,
                        FG.tl_file_labels_eq e_static (rs mu k) (snd (mu k))
                        /\ FG.tl_file_args_eq e_static (rs mu k) (snd (mu k)))
                k x :
        FT._st_op (snd (mu k)) = Some (fname x) ->
                fop_at (rs mu k) = Some x.
Proof.
        intros H. apply fop_at_iff.
        destruct (HG k) as ((H1 & H2 & H3 & H4) & _).
        destruct x; [apply H1 | apply H2 | apply H3 | apply H4]; exact H.
Qed.

Lemma at_lab
                (mu : behavior ((state * bool) * FT.state))
                (HG : forall k,
                        FG.tl_file_labels_eq e_static (rs mu k) (snd (mu k))
                        /\ FG.tl_file_args_eq e_static (rs mu k) (snd (mu k)))
                k x :
        fop_at (rs mu k) = Some x ->
                FT._st_op (snd (mu k)) = Some (fname x).
Proof.
        intros H. apply fop_at_iff in H.
        destruct (HG k) as ((H1 & H2 & H3 & H4) & _).
        destruct x; [apply H1 | apply H2 | apply H3 | apply H4]; exact H.
Qed.

Lemma reset_false (mu : behavior ((state * bool) * FT.state)) k :
        fact (mu k) (mu (S k)) ->
        rb mu (S k) = false ->
                FT._st_reset (snd (mu (S k))) = false.
Proof.
        intros (Hr & _) Hb. destruct (FT._st_reset (snd (mu (S k)))) eqn:E; [| reflexivity].
        pose proof (proj2 Hr) as H. try rewrite E in H.
        specialize (H eq_refl). unfold rb in Hb. congruence.
Qed.

Lemma s_off
                (mu : behavior ((state * bool) * FT.state))
                (HF : forall k,
                        snd (mu k) = snd (mu (S k))
                        \/ FT.next (two (snd (mu k)) (snd (mu (S k)))))
                (HG : forall k,
                        FG.tl_file_labels_eq e_static (rs mu k) (snd (mu k))
                        /\ FG.tl_file_args_eq e_static (rs mu k) (snd (mu k)))
                (HS : ([][\lift2 fact]_ (fun s => s))%tla mu) k :
        rb mu (S k) = false ->
        fop_at (rs mu k) = None ->
                rfs mu (S k) = rfs mu k /\ rfl mu (S k) = rfl mu k.
Proof.
        intros Hb Ho. unfold rfs, rfl.
        destruct (next_at mu fact HS k) as [Hc | Heq]; [| rewrite Heq; split; reflexivity].
        pose proof (reset_false mu k Hc Hb) as Hr.
        destruct (HF k) as [Hq | Hn]; [rewrite Hq; split; reflexivity |].
        fnext Hn.
        destruct Hn as [(_ & _ & Hs & Hl) | [(Hrs & _) | [(Hop & _) | [(Hop & _) | [(Hop & _) | (Hop & _)]]]]].
        - split; [exact Hs | exact Hl].
        - congruence.
        - pose proof (lab_at mu HG k Fsetup Hop). congruence.
        - pose proof (lab_at mu HG k Fpread Hop). congruence.
        - pose proof (lab_at mu HG k Fpwrite Hop). congruence.
        - pose proof (lab_at mu HG k Fsync Hop). congruence.
Qed.

Lemma s_stay
                (mu : behavior ((state * bool) * FT.state))
                (HS : ([][\lift2 fact]_ (fun s => s))%tla mu) k y :
        rb mu (S k) = false ->
        rs mu (S k) = rs mu k ->
        fop_at (rs mu k) = Some y ->
        fpre y (rs mu k) (rfs mu k) ->
        abi_ra (rs mu k) <> _pc_addr (rs mu k) ->
                rfs mu (S k) = rfs mu k /\ rfl mu (S k) = rfl mu k.
Proof.
        intros Hb Hs Hy Hp Hra. unfold rfs, rfl.
        destruct (next_at mu fact HS k) as [Hc | Heq]; [| rewrite Heq; split; reflexivity].
        pose proof (reset_false mu k Hc Hb) as Hr.
        destruct Hc as (_ & Hc). specialize (Hc Hr).
        pose proof (stepcond_ret _ _ _ _ _ Hy Hp Hc) as H.
        change (fst (fst (mu (S k)))) with (rs mu (S k)) in H. rewrite Hs in H.
        exfalso. apply Hra. symmetry. exact H.
Qed.

Lemma s_file
                (mu : behavior ((state * bool) * FT.state))
                (HF0 : FT.st_setup (snd (mu 0%nat)) = None /\ FT.st_log (snd (mu 0%nat)) = nil)
                (HF : forall k,
                        snd (mu k) = snd (mu (S k))
                        \/ FT.next (two (snd (mu k)) (snd (mu (S k)))))
                (HG : forall k,
                        FG.tl_file_labels_eq e_static (rs mu k) (snd (mu k))
                        /\ FG.tl_file_args_eq e_static (rs mu k) (snd (mu k)))
                (HS : ([][\lift2 fact]_ (fun s => s))%tla mu) k x :
        rb mu (S k) = false ->
        rs mu (S k) <> rs mu k ->
        fop_at (rs mu k) = Some x ->
        fpre x (rs mu k) (rfs mu k) ->
        abi_ra (rs mu k) <> _pc_addr (rs mu k) ->
                fret x (rs mu k) (rfs mu k) (rfl mu k) (rs mu (S k)) (rfs mu (S k)) (rfl mu (S k)).
Proof.
        intros Hb Hne Hx Hp Hra. unfold rfs, rfl in *.
        destruct (next_at mu fact HS k) as [Hc | Heq];
                [| exfalso; apply Hne; unfold rs; rewrite Heq; reflexivity].
        pose proof (reset_false mu k Hc Hb) as Hr.
        destruct Hc as (_ & Hc). specialize (Hc Hr).
        pose proof (stepcond_ret _ _ _ _ _ Hx Hp Hc) as Hpc.
        pose proof (at_lab mu HG k x Hx) as Hop.
        destruct (HG k) as (_ & (A1 & A2 & A3 & A4)).
        destruct (HF k) as [Hq | Hn].
        - exfalso. rewrite Hq in Hop. apply (lab_at mu HG) in Hop.
          apply fop_at_iff in Hop. apply fop_at_iff in Hx. apply Hra.
          change (fst (fst (mu (S k)))) with (rs mu (S k)) in Hpc. congruence.
        - apply fop_at_iff in Hx. destruct Hc as (C1 & C2 & C3 & C4).
          fnext Hn.
          destruct Hn as [(Hno & _) | [(Hrs & _) | [Hn | [Hn | [Hn | Hn]]]]].
          + exfalso. apply Hno. destruct x; cbn [fname] in Hop; tauto.
          + congruence.
          + destruct Hn as (Ho & _ & Hl & Hm). destruct x; cbn [fname] in Hop; try congruence.
            destruct (C1 Hx Hp) as (Hs & He). unfold FG.setup_ret_eq in He.
            rewrite (A1 Hx Hp), He in Hm.
            split; [exact Hs |]. split; [exact Hm | exact Hl].
          + destruct Hn as (Ho & _ & Hs & Hl & Hm). destruct x; cbn [fname] in Hop; try congruence.
            destruct (C2 Hx Hp) as (Ha & Hf & Hrt & He). unfold FG.pread_ret_eq in He.
            rewrite (A2 Hx Hp), He in Hm.
            split; [exact Ha |]. split; [exact Hf |]. split; [exact Hrt |].
            split; [exact Hm |]. split; [exact Hs | exact Hl].
          + destruct Hn as (Ho & _ & Hs & Hm). destruct x; cbn [fname] in Hop; try congruence.
            destruct (C3 Hx Hp) as (Hst & He). unfold FG.pwrite_ret_eq in He.
            rewrite (A3 Hx Hp), He in Hm.
            split; [exact Hst |]. split; [exact Hm | exact Hs].
          + destruct Hn as (Ho & _ & Hs & Hm). destruct x; cbn [fname] in Hop; try congruence.
            destruct (C4 Hx Hp) as (Hst & He). unfold FG.fdatasync_ret_eq in He.
            rewrite (A4 Hx Hp), He in Hm.
            split; [exact Hst |]. split; [exact Hm | exact Hs].
Qed.

(* The reset flag of the file is the one of the machine, up to stuttering
        at the start. *)
Lemma s_rflag
                (mu : behavior ((state * bool) * FT.state))
                (HS : ([][\lift2 fact]_ (fun s => s))%tla mu) k :
        (rb mu k = true <-> FT._st_reset (snd (mu k)) = true) \/ mu k = mu 0%nat.
Proof.
        induction k as [| k IH]; [right; reflexivity |].
        destruct (next_at mu fact HS k) as [(Hc & _) | Heq].
        - left. exact Hc.
        - unfold rb in *. rewrite <- Heq. exact IH.
Qed.

Lemma s_reset
                (mu : behavior ((state * bool) * FT.state))
                (HF0 : FT.st_setup (snd (mu 0%nat)) = None /\ FT.st_log (snd (mu 0%nat)) = nil)
                (HF : forall k,
                        snd (mu k) = snd (mu (S k))
                        \/ FT.next (two (snd (mu k)) (snd (mu (S k)))))
                (HS : ([][\lift2 fact]_ (fun s => s))%tla mu) k :
        rb mu (S k) = true ->
                (rb mu k = true /\ rfs mu (S k) = rfs mu k /\ rfl mu (S k) = rfl mu k)
                \/ (rfs mu (S k) = None /\ FT.fs_op_reset (rfl mu k) (rfl mu (S k))).
Proof.
        intros Hb.
        destruct (next_at mu fact HS k) as [(Hc & _) | Heq].
        2: { left. unfold rb, rfs, rfl in *. rewrite Heq. split; [exact Hb |]. split; reflexivity. }
        apply Hc in Hb.
        destruct (HF k) as [Hq | Hn].
        - destruct (rb mu k) eqn:Ek.
          + left. unfold rfs, rfl. rewrite Hq. split; [reflexivity |]. split; reflexivity.
          + destruct (s_rflag mu HS k) as [Hi | E0].
            * exfalso. rewrite Hq in Hi. apply Hi in Hb. congruence.
            * right. unfold rfs, rfl. rewrite <- Hq, E0.
              destruct HF0 as (Hs & Hl). rewrite Hs, Hl.
              split; [reflexivity |]. cbn. reflexivity.
        - right. unfold rfs, rfl. fnext Hn.
          destruct Hn as [(_ & Hrs & _) | [(_ & Hs & Hl) | [(_ & Hrs & _) | [(_ & Hrs & _) | [(_ & Hrs & _) | (_ & Hrs & _)]]]]];
                  try congruence.
          split; [exact Hs | exact Hl].
Qed.

(* The steps of the machine in the code. *)
Lemma s_code
                (sigma : behavior (state * bool)) (mu : behavior ((state * bool) * FT.state))
                (HX : exec_static tl_log_impl_s sigma)
                (HM : util_stuttering_equivalent (fun n => fst (mu n)) sigma) k :
        rb mu (S k) = false ->
        rs mu (S k) <> rs mu k ->
        in_code (rs mu k) ->
                exec_eval_step_1 (rs mu k) (rs mu (S k))
                \/ exec_eval_step_2 (rs mu k) (rs mu (S k)).
Proof.
        intros Hb Hne (x & Hx).
        destruct (m_step sigma mu HM k) as [E | (j & E0 & E1)].
        - exfalso. apply Hne. unfold rs. rewrite E. reflexivity.
        - destruct (last_reset sigma j) as (r & Hr & Hr0 & Hru).
          destruct (seg sigma HX r Hr0) as (beh & Hb' & Hbt).
          assert (Hs1 : snd (sigma (S j)) = false) by (rewrite E1; exact Hb).
          pose proof (Hbt (j - r)%nat ltac:(intros u Hu; apply Hru; lia)) as B0.
          replace (r + (j - r))%nat with j in B0 by lia.
          assert (B1 : beh (S (j - r)) = fst (sigma (S j))).
          { replace (S j) with (r + S (j - r))%nat by lia. apply Hbt.
            intros u Hu. destruct (Nat.eq_dec u (S j)) as [-> | Hn]; [exact Hs1 |].
            apply Hru. lia. }
          rewrite E0 in B0. rewrite E1 in B1.
          destruct (Fx_next beh x Hb' (j - r)) as [Hn | Hn]; rewrite B0, B1 in Hn.
          + apply Hn. unfold in_sec, rs in Hx. lia.
          + exfalso. apply Hne. unfold rs. rewrite Hn. reflexivity.
Qed.

Lemma s_start
                (sigma : behavior (state * bool)) (mu : behavior ((state * bool) * FT.state))
                (HX : exec_static tl_log_impl_s sigma)
                (HM : util_stuttering_equivalent (fun n => fst (mu n)) sigma) k :
        (k = 0%nat \/ rb mu k = true) ->
                start (rs mu k).
Proof.
        intros Hk.
        assert (Hj : exists j, sigma j = fst (mu k) /\ (j = 0%nat \/ snd (sigma j) = true)).
        { destruct Hk as [-> | Hk].
          - exists 0%nat. split; [| left; reflexivity].
            exact (stuttering_equivalent_head _ _ (m_sym sigma mu HM)).
          - destruct (m_at sigma mu HM k) as (j & Ej). exists j. split; [exact Ej |].
            right. rewrite Ej. exact Hk. }
        destruct Hj as (j & Ej & Hj).
        destruct (seg sigma HX j Hj) as (beh & Hb & Hbt).
        pose proof (Hbt 0%nat ltac:(intros u Hu; lia)) as B0.
        rewrite Nat.add_0_r, Ej in B0.
        unfold rs. rewrite <- B0. exact (Fx_init beh Hb).
Qed.

Lemma s_init
                (sigma : behavior (state * bool)) (mu : behavior ((state * bool) * FT.state))
                (HX : exec_static tl_log_impl_s sigma)
                (HM : util_stuttering_equivalent (fun n => fst (mu n)) sigma)
                (HF0 : FT.st_setup (snd (mu 0%nat)) = None /\ FT.st_log (snd (mu 0%nat)) = nil) :
        rb mu 0 = false
        /\ start (rs mu 0)
        /\ rfs mu 0 = None
        /\ rfl mu 0 = nil.
Proof.
        split; [| split; [exact (s_start sigma mu HX HM 0 (or_introl eq_refl)) | exact HF0]].
        pose proof HX as (H0 & _). unfold Lift1 in H0.
        rewrite (stuttering_equivalent_head _ _ (m_sym sigma mu HM)) in H0. exact H0.
Qed.

Lemma s_fair_exec
                (sigma : behavior (state * bool)) (mu : behavior ((state * bool) * FT.state))
                (HX : exec_static tl_log_impl_s sigma)
                (HM : util_stuttering_equivalent (fun n => fst (mu n)) sigma) :
        forall x (P : state -> Prop),
        (forall s, P s -> in_sec x s) ->
        (forall s, P s -> exists s', exec_eval_step_1 s s' /\ s' <> s) ->
        (forall s s', P s -> exec_eval_step_2 s s' -> P s') ->
        forall i,
        P (rs mu i) ->
                exists j,
                (i <= j)%nat
                /\ P (rs mu j)
                /\ (exec_eval_step_1 (rs mu j) (rs mu (S j)) \/ rb mu (S j) = true).
Proof.
        intros x P Hin Hen Htick i Hi.
        destruct (excluded_middle (exists j,
                (i <= j)%nat
                /\ P (rs mu j)
                /\ (exec_eval_step_1 (rs mu j) (rs mu (S j)) \/ rb mu (S j) = true)))
                as [H | Hno]; [exact H |].
        exfalso.
        assert (Hnx : forall j, (i <= j)%nat -> P (rs mu j) ->
                rb mu (S j) = false /\ ~ exec_eval_step_1 (rs mu j) (rs mu (S j))).
        { intros j Hj HP. split.
          - destruct (rb mu (S j)) eqn:Eb; [| reflexivity].
            exfalso. apply Hno. exists j. split; [exact Hj |]. split; [exact HP | right; exact Eb].
          - intros Ho. apply Hno. exists j. split; [exact Hj |]. split; [exact HP | left; exact Ho]. }
        assert (Hall : forall d, P (rs mu (i + d)%nat)).
        { induction d as [| d IH]; [rewrite Nat.add_0_r; exact Hi |].
          destruct (Hnx (i + d)%nat ltac:(lia) IH) as (Hb & Ho).
          rewrite Nat.add_succ_r.
          destruct (excluded_middle (rs mu (S (i + d)) = rs mu (i + d))) as [Es | Es].
          - rewrite Es. exact IH.
          - destruct (s_code sigma mu HX HM (i + d) Hb Es (ex_intro _ x (Hin _ IH))) as [H | H].
            + exfalso. exact (Ho H).
            + exact (Htick _ _ IH H). }
        assert (Hall' : forall j, (i <= j)%nat -> P (rs mu j)).
        { intros j Hj. replace j with (i + (j - i))%nat by lia. apply Hall. }
        destruct (se_from (fun n => fst (mu n)) sigma HM (S i)) as (m1 & HA & HB).
        assert (Hsig : forall k, (m1 <= k)%nat -> P (fst (sigma k)) /\ snd (sigma k) = false).
        { intros k Hk. destruct (HA k Hk) as (j & Hj & Ej). cbv beta in Ej. rewrite <- Ej. split.
          - apply Hall'. lia.
          - destruct j as [| j]; [lia |].
            exact (proj1 (Hnx j ltac:(lia) (Hall' j ltac:(lia)))). }
        destruct (last_reset sigma m1) as (r & Hr & Hr0 & Hru).
        destruct (seg sigma HX r Hr0) as (beh & Hb & Hbt).
        assert (Hbeh : forall t, beh t = fst (sigma (r + t)%nat)).
        { intros t. apply Hbt. intros u Hu.
          destruct (Nat.le_gt_cases u m1) as [Hle | Hgt].
          - apply Hru. lia.
          - exact (proj2 (Hsig u ltac:(lia))). }
        destruct (wf_at_ns beh _ (Fx_fair beh x Hb) (m1 - r)) as (m & Hfa & Hne).
        - intros j. rewrite Hbeh.
          replace (r + (m1 - r + j))%nat with (m1 + j)%nat by lia.
          destruct (Hsig (m1 + j)%nat ltac:(lia)) as (HP & _).
          destruct (Hen _ HP) as (s' & H1 & H2). exists s'. split.
          + split; [| exact H1]. pose proof (Hin _ HP) as H3. unfold in_sec in H3. lia.
          + intros E. apply H2. symmetry. exact E.
        - rewrite !Hbeh in Hfa, Hne.
          replace (r + (m1 - r + m))%nat with (m1 + m)%nat in Hfa, Hne by lia.
          replace (r + S (m1 - r + m))%nat with (S (m1 + m)) in Hfa, Hne by lia.
          destruct Hfa as (_ & Hev).
          assert (Hk : sigma (m1 + m)%nat <> sigma (S (m1 + m))).
          { intros E. apply Hne. rewrite E. reflexivity. }
          destruct (HB (m1 + m)%nat ltac:(lia) Hk) as (j & Hj & E0 & E1). cbv beta in E0, E1.
          apply Hno. exists j. split; [lia |]. split; [apply Hall'; lia |].
          left. unfold rs. rewrite E0, E1. exact Hev.
Qed.

Lemma s_fair_file
                (mu : behavior ((state * bool) * FT.state))
                (HS : ([][\lift2 fact]_ (fun s => s))%tla mu)
                (HW : (\wf (\lift2 ffair) \sub (fun s => s))%tla mu) :
        forall i y,
        fop_at (rs mu i) = Some y ->
        fpre y (rs mu i) (rfs mu i) ->
        abi_ra (rs mu i) <> _pc_addr (rs mu i) ->
                exists j,
                (i <= j)%nat
                /\ rs mu j = rs mu i
                /\ rfs mu j = rfs mu i
                /\ rfl mu j = rfl mu i
                /\ (rs mu (S j) <> rs mu j \/ rb mu (S j) = true).
Proof.
        intros i y Hy Hp Hra.
        destruct (excluded_middle (exists j,
                (i <= j)%nat
                /\ rs mu j = rs mu i
                /\ rfs mu j = rfs mu i
                /\ rfl mu j = rfl mu i
                /\ (rs mu (S j) <> rs mu j \/ rb mu (S j) = true)))
                as [H | Hno]; [exact H |].
        exfalso.
        assert (Hall : forall d,
                rs mu (i + d)%nat = rs mu i
                /\ rfs mu (i + d)%nat = rfs mu i
                /\ rfl mu (i + d)%nat = rfl mu i).
        { induction d as [| d IH]; [rewrite Nat.add_0_r; repeat split |].
          destruct IH as (E1 & E2 & E3).
          assert (Es : rs mu (S (i + d)) = rs mu (i + d)).
          { destruct (excluded_middle (rs mu (S (i + d)) = rs mu (i + d))) as [Es | Es];
                [exact Es |].
            exfalso. apply Hno. exists (i + d)%nat. split; [lia |].
            split; [exact E1 |]. split; [exact E2 |]. split; [exact E3 | left; exact Es]. }
          assert (Eb : rb mu (S (i + d)) = false).
          { destruct (rb mu (S (i + d))) eqn:Eb; [| reflexivity].
            exfalso. apply Hno. exists (i + d)%nat. split; [lia |].
            split; [exact E1 |]. split; [exact E2 |]. split; [exact E3 | right; exact Eb]. }
          rewrite <- E1 in Hy, Hra. rewrite <- E1, <- E2 in Hp.
          destruct (s_stay mu HS (i + d) y Eb Es Hy Hp Hra) as (F2 & F3).
          rewrite Nat.add_succ_r. rewrite Es, F2, F3.
          split; [exact E1 |]. split; [exact E2 | exact E3]. }
        destruct (wf_at mu ffair HW i) as (m & Hm).
        - intros j. destruct (Hall j) as (E1 & E2 & E3).
          exists ((ret_st (rs mu i), false),
                FT.Build_state false None (rfs mu i) (rfl mu i)
                        (FT.st_arg (snd (mu (i + j)%nat)))
                        (ret_res y (rs mu i) (ret_st (rs mu i)))).
          split.
          + split; [reflexivity |]. cbn [fst snd].
            change (fst (fst (mu (i + j)%nat))) with (rs mu (i + j)%nat). rewrite E1.
            rewrite <- E2, <- E3. unfold rfs, rfl.
            apply ret_fair; [exact Hy |].
            change (FT.st_setup (snd (mu (i + j)%nat))) with (rfs mu (i + j)%nat).
            rewrite E2. exact Hp.
          + intros E. apply (f_equal (fun s => _pc_addr (fst (fst s)))) in E.
            cbn [fst] in E. change (fst (fst (mu (i + j)%nat))) with (rs mu (i + j)%nat) in E.
            rewrite E1, ret_st_pc in E. apply Hra. symmetry. exact E.
        - destruct Hm as (_ & Hm). apply fair_ret in Hm.
          destruct (Hall m) as (E1 & _ & _). destruct (Hall (S m)) as (E1' & _ & _).
          rewrite Nat.add_succ_r in E1'.
          change (fst (fst (mu (S (i + m))))) with (rs mu (S (i + m))) in Hm.
          change (fst (fst (mu (i + m)%nat))) with (rs mu (i + m)%nat) in Hm.
          rewrite E1, E1' in Hm. apply Hra. symmetry. exact Hm.
Qed.

Lemma s_run0
                (sigma : behavior (state * bool)) (mu : behavior ((state * bool) * FT.state))
                (HX : exec_static tl_log_impl_s sigma)
                (HM : util_stuttering_equivalent (fun n => fst (mu n)) sigma)
                (HF0 : FT.st_setup (snd (mu 0%nat)) = None /\ FT.st_log (snd (mu 0%nat)) = nil)
                (HF : forall k,
                        snd (mu k) = snd (mu (S k))
                        \/ FT.next (two (snd (mu k)) (snd (mu (S k)))))
                (HG : forall k,
                        FG.tl_file_labels_eq e_static (rs mu k) (snd (mu k))
                        /\ FG.tl_file_args_eq e_static (rs mu k) (snd (mu k)))
                (HS : ([][\lift2 fact]_ (fun s => s))%tla mu)
                (HW : (\wf (\lift2 ffair) \sub (fun s => s))%tla mu) :
        run0 mu.
Proof.
        constructor.
        - exact (s_init sigma mu HX HM HF0).
        - intros k Hb. split; [exact (s_start sigma mu HX HM (S k) (or_intror Hb)) | exact (s_reset mu HF0 HF HS k Hb)].
        - intros k Hb Hne Hra. split.
          + intros Hc. split; [exact (s_code sigma mu HX HM k Hb Hne Hc) |].
            exact (s_off mu HF HG HS k Hb (code_nofile _ Hc)).
          + intros x Hx Hp. exact (s_file mu HF0 HF HG HS k x Hb Hne Hx Hp (Hra x Hx)).
        - exact (s_off mu HF HG HS).
        - intros k y Hb Hs Hy Hp Hr. exact (s_stay mu HS k y Hb Hs Hy Hp Hr).
        - exact (s_fair_exec sigma mu HX HM).
        - exact (s_fair_file mu HS HW).
Qed.

(* The facts of E. *)

Lemma s_enter
                (sigma : behavior (state * bool)) (mu : behavior ((state * bool) * FT.state))
                (HM : util_stuttering_equivalent (fun n => fst (mu n)) sigma)
                (HE : E e_static sigma) k :
        pc_internal e_static (rs mu k) = false ->
        pc_internal e_static (rs mu (S k)) = true ->
                at_label e_static (rs mu k) = true.
Proof.
        intros H1 H2. destruct (m_step sigma mu HM k) as [E | (j & E0 & E1)].
        - unfold rs in *. rewrite E in H1. congruence.
        - destruct (E_at sigma HE j) as (A & _ & _). rewrite E0, E1 in A.
          exact (A H1 H2).
Qed.

Lemma s_pre
                (sigma : behavior (state * bool)) (mu : behavior ((state * bool) * FT.state))
                (HM : util_stuttering_equivalent (fun n => fst (mu n)) sigma)
                (HE : E e_static sigma) k :
        addr_in_log_sec e_static (_pc_addr (rs mu k)) = false ->
        at_label e_static (rs mu (S k)) = true ->
                E_precond e_static (rs mu (S k)).
Proof.
        intros H1 H2. destruct (m_step sigma mu HM k) as [E | (j & E0 & E1)].
        - unfold rs in *. rewrite <- E in H2. apply at_label_in in H2. congruence.
        - destruct (E_at sigma HE j) as (_ & A & _). rewrite E0, E1 in A.
          exact (A H1 H2).
Qed.

Lemma s_data
                (sigma : behavior (state * bool)) (mu : behavior ((state * bool) * FT.state))
                (HM : util_stuttering_equivalent (fun n => fst (mu n)) sigma)
                (HE : E e_static sigma) k :
        addr_in_log_sec e_static (_pc_addr (rs mu k)) = false ->
        rb mu (S k) = false ->
                tl_same (rs mu k) (rs mu (S k)).
Proof.
        intros H1 H2. destruct (m_step sigma mu HM k) as [E | (j & E0 & E1)].
        - unfold rs. rewrite E. apply tl_same_refl.
        - destruct (E_at sigma HE j) as (_ & _ & A). rewrite E0, E1 in A.
          exact (data_same _ _ (A H1 H2)).
Qed.

Lemma s_run
                (sigma : behavior (state * bool)) (mu : behavior ((state * bool) * FT.state))
                (HX : exec_static tl_log_impl_s sigma)
                (HM : util_stuttering_equivalent (fun n => fst (mu n)) sigma)
                (HF0 : FT.st_setup (snd (mu 0%nat)) = None /\ FT.st_log (snd (mu 0%nat)) = nil)
                (HF : forall k,
                        snd (mu k) = snd (mu (S k))
                        \/ FT.next (two (snd (mu k)) (snd (mu (S k)))))
                (HG : forall k,
                        FG.tl_file_labels_eq e_static (rs mu k) (snd (mu k))
                        /\ FG.tl_file_args_eq e_static (rs mu k) (snd (mu k)))
                (HS : ([][\lift2 fact]_ (fun s => s))%tla mu)
                (HW : (\wf (\lift2 ffair) \sub (fun s => s))%tla mu) (HE : E e_static sigma) :
        run mu.
Proof.
        constructor.
        - exact (s_init sigma mu HX HM HF0).
        - intros k Hb. split; [exact (s_start sigma mu HX HM (S k) (or_intror Hb)) | exact (s_reset mu HF0 HF HS k Hb)].
        - intros k Hb Hne Hra. split.
          + intros Hc. split; [exact (s_code sigma mu HX HM k Hb Hne Hc) |].
            exact (s_off mu HF HG HS k Hb (code_nofile _ Hc)).
          + intros x Hx Hp. exact (s_file mu HF0 HF HG HS k x Hb Hne Hx Hp (Hra x Hx)).
        - exact (s_off mu HF HG HS).
        - intros k y Hb Hs Hy Hp Hr. exact (s_stay mu HS k y Hb Hs Hy Hp Hr).
        - exact (s_enter sigma mu HM HE).
        - exact (s_pre sigma mu HM HE).
        - exact (s_data sigma mu HM HE).
        - exact (s_fair_exec sigma mu HX HM).
        - exact (s_fair_file mu HS HW).
Qed.

Lemma master_run0 (sigma : behavior (state * bool)) :
        exec_static tl_log_impl_s sigma ->
        tl_file_spec.unsafe_tl_file e_static sigma ->
                exists mu : behavior ((state * bool) * FT.state),
                run0 mu
                /\ util_stuttering_equivalent (fun n => fst (mu n)) sigma.
Proof.
        intros HX Hu.
        destruct Hu as (mu & Hm & HR & HG & HS & HW).
        exists mu. split; [| exact Hm].
        destruct (fspec_mu mu HR) as (HF0 & HF).
        assert (HG' : forall k,
                FG.tl_file_labels_eq e_static (rs mu k) (snd (mu k))
                /\ FG.tl_file_args_eq e_static (rs mu k) (snd (mu k))).
        { intros k. specialize (HG k). unfold Lift1, util_suffix in HG.
          rewrite Nat.add_0_r in HG. exact HG. }
        exact (s_run0 sigma mu HX Hm HF0 HF HG' HS HW).
Qed.

Lemma master (sigma : behavior (state * bool)) :
        ((E e_static)
                \land (exec_static tl_log_impl_s)
                \land (tl_file_spec.unsafe_tl_file e_static))%tla sigma ->
                exists mu : behavior ((state * bool) * FT.state),
                run mu
                /\ util_stuttering_equivalent (fun n => fst (mu n)) sigma.
Proof.
        intros (HE & HX & Hu).
        destruct Hu as (mu & Hm & HR & HG & HS & HW).
        exists mu. split; [| exact Hm].
        destruct (fspec_mu mu HR) as (HF0 & HF).
        assert (HG' : forall k,
                FG.tl_file_labels_eq e_static (rs mu k) (snd (mu k))
                /\ FG.tl_file_args_eq e_static (rs mu k) (snd (mu k))).
        { intros k. specialize (HG k). unfold Lift1, util_suffix in HG.
          rewrite Nat.add_0_r in HG. exact HG. }
        exact (s_run sigma mu HX Hm HF0 HF HG' HS HW HE).
Qed.
