(* SPDX-License-Identifier: NoAssertionLicense *)
(* GENERATED_BY_AI: CLAUDE_FABLE_5_2 OR OPUS_5_5 *)

(* thm_2, the spec side: a behaviour of the spec of tl_log aligned with its
        glue, and a call of tl_log in it returns. *)

Require Import Stdlib.Bool.Bool.
Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Strings.String.

Require Import turtle.tla.TLA.
Require Import turtle.gen.a_proof.
Require Import turtle.gen.b_proof.
Require Import turtle.gen.c_proof.
Require Import turtle.gen.j_proof.
Require Import turtle.gen.l_proof.
Require Import turtle.compat.sail.riscv.prelude_all.
Require Import turtle.compat.sail.riscv.lib.unsafe.extern.prelude_all.
Require Import turtle.demo.log.tl_log_spec.
Require Import turtle.demo.log.thm_def.
Require Import turtle.demo.log.thm_2_def.
Require Import turtle.demo.log.gen.log_if.
Require Import turtle.demo.log.gen.log_base.
Require Import turtle.demo.log.gen.log_spec.

Module T := rv64d_types.
Module L := turtle.demo.log.tl_log_spec_tla.

#[local] Open Scope Z_scope.

(* ========================================================================== *)
(* The glue of tl_log_spec                                                    *)
(* ========================================================================== *)

Definition glab (s : state * bool * L.state) : Prop :=
        tl_log_labels_eq e_static (fst (fst s)) (snd s)
        /\ tl_log_args_eq e_static (fst (fst s)) (snd s).

Definition gstep (s s' : state * bool * L.state) : Prop :=
        let sl  := fst (fst s) in
        let sr  := snd s in
        let sl' := fst (fst s') in
        let sr' := snd s' in
        let reset' := snd (fst s') in
        (reset' = true <-> L._st_reset sr' = true)
        /\ (L._st_reset sr' = false
                -> L._st_internal sr' = None
                -> tl_log_stepcond e_static sl sr sl' sr')
        /\ (L._st_reset sr' = false
                -> L._st_internal sr' <> None
                -> stepcond_internal sl sl').

Definition gfair (s s' : state * bool * L.state) : Prop :=
        let sl  := fst (fst s) in
        let sr  := snd s in
        let sl' := fst (fst s') in
        let sr' := snd s' in
        L._st_reset sr' = false
        /\ tl_log_fair e_static sl sr sl' sr'.

(* A behaviour `G` of the glue, pointwise related by `hide` to `B`. *)
Record glued (B : behavior (state * bool)) (G : behavior (state * bool * L.state)) : Prop := {
        gl_hide : forall n, hide e_static (fst (G n)) (B n) ;
        gl_tla : L.spec (fun n => snd (G n)) ;
        gl_lab : forall n, glab (G n) ;
        gl_step : forall n, gstep (G n) (G (S n)) \/ G n = G (S n) ;
        gl_fair : (\wf (\lift2 gfair) \sub (fun s => s))%tla G ;
}.

(* ========================================================================== *)
(* Stuttering                                                                 *)
(* ========================================================================== *)

Lemma spec_closed :
        util_stuttering_closed L.spec.
Proof.
        unfold L.spec.
        apply and_stuttering_closed; [unfold L.init; apply lift1_stuttering_closed |].
        apply and_stuttering_closed.
        - apply always_stutter_stuttering_closed. exact next_reads.
        - unfold L.F. apply weak_fairness_stuttering_closed. exact op_reads.
Qed.

(* A behaviour of the spec side, up to stuttering, has an aligned glue. *)
Lemma glued_of (beta : behavior (state * bool)) :
        (\rel_map (hide e_static) (tl_log_spec e_static))%tla beta ->
                exists B G,
                util_stuttering_equivalent B beta
                /\ glued B G.
Proof.
        intros (beta1 & Hrel & G0 & Heq & HR & Hlab & Hstep & Hwf).
        destruct (stuttering_equivalent0_compose eq (hide e_static) (fun n => fst (G0 n)) beta1 beta Heq Hrel)
                as (f & g & Mf & Mg & Sf & Sg & H).
        assert (Hsq : util_stuttering_equivalent G0 (fun n => G0 (f n))).
        { exists f, (fun n => n). split; [exact Mf |]. split; [intros n; cbv beta; lia |].
          split; [exact Sf |]. split; [intros y; exists y; reflexivity |]. intros n. reflexivity. }
        exists (fun n => beta (g n)), (fun n => G0 (f n)).
        split.
        { exists (fun n => n), g. split; [intros n; cbv beta; lia |]. split; [exact Mg |].
          split; [intros y; exists y; reflexivity |]. split; [exact Sg |]. intros n. reflexivity. }
        constructor.
        - intros n. cbv beta. destruct (H n) as (y & <- & Hy). exact Hy.
        - destruct (refinement_mapping0_stuttering_closed _ _ G0 _ Hsq HR) as (delta & Hd & Hsd).
          apply (spec_closed delta); [| exact Hsd].
          destruct Hd as (f1 & g1 & M1 & M2 & S1 & S2 & H1).
          exists f1, g1. split; [exact M1 |]. split; [exact M2 |].
          split; [exact S1 |]. split; [exact S2 |]. intros n. exact (H1 n).
        - intros n. pose proof (always_stuttering_closed _ (lift1_stuttering_closed _) G0 _ Hsq Hlab n) as Hn.
          unfold Lift1, util_suffix in Hn. rewrite Nat.add_0_r in Hn. exact Hn.
        - intros n. pose proof (always_stutter_stuttering_closed _ _ (lift2_reads _) G0 _ Hsq Hstep n) as Hn.
          destruct Hn as [Hn | Hn].
          + left. unfold Lift2, util_suffix in Hn. rewrite Nat.add_0_r, Nat.add_1_r in Hn. exact Hn.
          + right. unfold Unchanged, Lift2, util_suffix, id in Hn. rewrite Nat.add_0_r, Nat.add_1_r in Hn.
            exact Hn.
        - exact (weak_fairness_stuttering_closed _ _ (lift2_reads _) G0 _ Hsq Hwf).
Qed.

Lemma glued_linked (beta : behavior (state * bool)) :
        spec_linked beta ->
                exists B G,
                util_stuttering_equivalent B beta
                /\ glued B G.
Proof.
        intros (Hs & _). exact (glued_of beta Hs).
Qed.

Lemma resets_finite_closed :
        util_stuttering_closed resets_finite.
Proof.
        unfold resets_finite. apply eventually_stuttering_closed.
        apply always_stuttering_closed. apply lift1_stuttering_closed.
Qed.

Lemma exit_closed :
        util_stuttering_closed (<> [] pc_at_exit)%tla.
Proof.
        unfold pc_at_exit. apply eventually_stuttering_closed.
        apply always_stuttering_closed. apply lift1_stuttering_closed.
Qed.

(* ========================================================================== *)
(* Steps of the spec                                                          *)
(* ========================================================================== *)

Lemma tla_at (sg : behavior L.state) n :
        L.spec sg ->
                L.next (bh2 (sg n) (sg (S n))) \/ sg n = sg (S n).
Proof.
        intros (_ & Hn & _). specialize (Hn n). destruct Hn as [Hn | Hn].
        - left. apply (next_reads (util_suffix sg n)); [| exact Hn].
          intros k Hk. unfold util_suffix. destruct k as [| [| k]]; cbn [bh2].
          + rewrite Nat.add_0_r. reflexivity.
          + rewrite Nat.add_1_r. reflexivity.
          + lia.
        - right. unfold Unchanged, Lift2, util_suffix, id in Hn. rewrite Nat.add_0_r, Nat.add_1_r in Hn.
          exact Hn.
Qed.

Lemma op_none a b :
        L.next_op (bh2 a b) ->
                L._st_reset b = false /\ L._st_internal b = None.
Proof.
        intros [H | [H | [H | [H | [H | H]]]]];
                [unfold L.next_op_setup, Lift2 in H | unfold L.next_op_append, Lift2 in H
                | unfold L.next_op_read, Lift2 in H | unfold L.next_op_truncate_prefix, Lift2 in H
                | unfold L.next_op_flush, Lift2 in H | unfold L.next_op_stat, Lift2 in H];
                cbn [bh2] in H; destruct H as (_ & E1 & E2 & _); exact (conj E1 E2).
Qed.

(* A step of the spec to a state in a call. *)
Lemma next_int a b :
        L.next (bh2 a b) ->
        L._st_reset b = false ->
        L._st_internal b <> None ->
                (L._st_internal a = None -> L._st_internal b = L._st_op a)
                /\ (L._st_internal a <> None -> L._st_internal b = L._st_internal a)
                /\ (L._st_internal a = None -> exists y, L._st_op a = Some (op_name y)).
Proof.
        intros Ht Hr Hi. destruct Ht as [H | [H | [H | H]]].
        - unfold L.next_extrn, Lift2 in H. cbn [bh2] in H. destruct H as (_ & _ & E & _). contradiction.
        - unfold L.next_reset, Lift2 in H. cbn [bh2] in H. destruct H as (E & _). congruence.
        - unfold L.next_internal, Lift2 in H. cbn [bh2] in H. destruct H as (Hgd & _ & E & _).
          split; [| split].
          + intros Ha. rewrite E, Ha. reflexivity.
          + intros Ha. rewrite E. destruct (L._st_internal a) eqn:Ea; [reflexivity | contradiction].
          + intros Ha. destruct Hgd as [Q | [Q | [Q | [Q | [Q | [Q | Q]]]]]];
                [exists Osetup | exists Oappend | exists Oread | exists Otrunc | exists Oflush
                | exists Ostat | contradiction];
                exact Q.
        - destruct (op_none _ _ H) as (_ & E). contradiction.
Qed.

(* After a reset, no call is in progress. *)
Lemma reset_none (sg : behavior L.state) n :
        L.spec sg ->
        L._st_reset (sg n) = true ->
                L._st_internal (sg n) = None.
Proof.
        intros Hs. induction n as [| n IH]; intros Hr.
        - destruct Hs as (Hi & _). unfold L.init, Lift1 in Hi. exact (proj1 (proj2 Hi)).
        - destruct (tla_at sg n Hs) as [Ht | E]; [| rewrite <- E in Hr |- *; exact (IH Hr)].
          destruct Ht as [H | [H | [H | H]]].
          + unfold L.next_extrn, Lift2 in H. cbn [bh2] in H. destruct H as (_ & E & _). congruence.
          + unfold L.next_reset, Lift2 in H. cbn [bh2] in H. exact (proj1 (proj2 H)).
          + unfold L.next_internal, Lift2 in H. cbn [bh2] in H. destruct H as (_ & E & _). congruence.
          + destruct (op_none _ _ H) as (E & _). congruence.
Qed.

(* ========================================================================== *)
(* The glue, per procedure                                                    *)
(* ========================================================================== *)

Lemma lab_op x sl sr :
        tl_log_labels_eq e_static sl sr ->
        lab_at x sl ->
                L._st_op sr = Some (op_name x).
Proof.
        intros (H1 & H2 & H3 & H4 & H5 & H6) Hl. unfold lab_at in Hl.
        destruct x; [exact (proj1 H1 Hl) | exact (proj1 H2 Hl) | exact (proj1 H3 Hl)
                | exact (proj1 H4 Hl) | exact (proj1 H5 Hl) | exact (proj1 H6 Hl)].
Qed.

Lemma op_lab x sl sr :
        tl_log_labels_eq e_static sl sr ->
        L._st_op sr = Some (op_name x) ->
                lab_at x sl.
Proof.
        intros (H1 & H2 & H3 & H4 & H5 & H6) Ho. unfold lab_at.
        destruct x; [exact (proj2 H1 Ho) | exact (proj2 H2 Ho) | exact (proj2 H3 Ho)
                | exact (proj2 H4 Ho) | exact (proj2 H5 Ho) | exact (proj2 H6 Ho)].
Qed.

Lemma sc_back y a b r :
        sc_of y a b r ->
                abi_stepcond a b /\ _pc_addr b = abi_ra a.
Proof.
        destruct y; cbn [sc_of];
                first [ intros ((H1 & _ & H3) & _); exact (conj H1 H3)
                      | intros (H1 & _ & H3 & _); exact (conj H1 H3) ].
Qed.

Lemma fair_sc sl sr sl' sr' :
        tl_log_fair e_static sl sr sl' sr' ->
                exists y, sc_of y sl sl' sr'.
Proof.
        intros [(_ & _ & H) | [(_ & _ & H) | [(_ & _ & H) | [(_ & _ & H) | [(_ & _ & H) | (_ & _ & H)]]]]];
                [exists Osetup | exists Oappend | exists Oread | exists Otrunc | exists Oflush | exists Ostat];
                exact H.
Qed.

(* The memory after a call of `x` from `l`. *)
Definition cframe (x : op) (l s : state) : Prop :=
        match x with
                | Oread =>
                        forall a,
                        (definitions.bv_unsigned a < abi_arg0 l
                         \/ abi_arg0 l + abi_arg1 l <= definitions.bv_unsigned a) ->
                                st_mem s a = st_mem l a
                | Ostat =>
                        forall a,
                        (definitions.bv_unsigned a < abi_arg0 l
                         \/ abi_arg0 l + 32 <= definitions.bv_unsigned a) ->
                                st_mem s a = st_mem l a
                | _ => st_mem s = st_mem l
                end.

Lemma sc_frame x a b r :
        sc_of x a b r ->
                cframe x a b.
Proof.
        destruct x; cbn [sc_of cframe];
                first [ intros ((_ & Hm & _) & _); exact (eq_sym Hm)
                      | intros (_ & Hm & _); exact Hm ].
Qed.

(* ========================================================================== *)
(* The flag, the regs and the memory of `B`                                   *)
(* ========================================================================== *)

Lemma gl_flag B G n :
        glued B G ->
                snd (B n) = snd (fst (G n)).
Proof.
        intros Hg. exact (proj1 (gl_hide B G Hg n)).
Qed.

Lemma gl_regs B G n :
        glued B G ->
                st_regs (fst (B n)) = st_regs (fst (fst (G n))).
Proof.
        intros Hg. exact (proj1 (proj2 (gl_hide B G Hg n))).
Qed.

Lemma gl_mem B G n a :
        glued B G ->
        in_tl (definitions.bv_unsigned a) = false ->
                st_mem (fst (B n)) a = st_mem (fst (fst (G n))) a.
Proof.
        intros Hg Ha. apply (proj2 (proj2 (gl_hide B G Hg n))).
        intros H. apply data_sec_in_tl in H. congruence.
Qed.

Lemma regs_z a b r :
        st_regs a = st_regs b ->
                _state_regs_to_z a r = _state_regs_to_z b r.
Proof.
        intros E. unfold _state_regs_to_z, st_regs_read, _regs_read. rewrite E. reflexivity.
Qed.

Lemma pre_regs x a b :
        st_regs a = st_regs b ->
        pre_of x a ->
                pre_of x b.
Proof.
        intros E.
        assert (Es : abi_sp b = abi_sp a) by (unfold abi_sp; symmetry; exact (regs_z _ _ _ E)).
        assert (E0 : abi_arg0 b = abi_arg0 a) by (unfold abi_arg0, abi_a0; symmetry; exact (regs_z _ _ _ E)).
        assert (E1 : abi_arg1 b = abi_arg1 a) by (unfold abi_arg1, abi_a1; symmetry; exact (regs_z _ _ _ E)).
        destruct x; cbn [pre_of];
                unfold setup_precond, append_precond, read_precond, truncate_prefix_precond,
                        flush_precond, stat_precond, abi_precond;
                rewrite Es; rewrite ?E0, ?E1; exact (fun H => H).
Qed.

(* ========================================================================== *)
(* Outside a call                                                             *)
(* ========================================================================== *)

(* At the start and after a reset, no call is in progress. *)
Lemma gl_reset B G n :
        glued B G ->
        (n = 0%nat \/ snd (B n) = true) ->
                L._st_internal (snd (G n)) = None.
Proof.
        intros Hg. induction n as [| n IH]; intros Hn.
        - destruct (gl_tla B G Hg) as (Hi & _). unfold L.init, Lift1 in Hi. exact (proj1 (proj2 Hi)).
        - destruct Hn as [Hn | Hn]; [discriminate Hn |].
          destruct (gl_step B G Hg n) as [Hs | E].
          + destruct Hs as (Hiff & _ & _).
            apply (reset_none (fun k => snd (G k)) (S n) (gl_tla B G Hg)). cbv beta.
            apply Hiff. rewrite <- (gl_flag B G (S n) Hg). exact Hn.
          + rewrite <- E. apply IH. right.
            rewrite (gl_flag B G n Hg), E, <- (gl_flag B G (S n) Hg). exact Hn.
Qed.

(* A step off the labels of tl_log, outside a call, stays outside. *)
Lemma gl_out B G n :
        glued B G ->
        L._st_internal (snd (G n)) = None ->
        op_at (fst (B n)) = None ->
        snd (B (S n)) = false ->
                L._st_internal (snd (G (S n))) = None.
Proof.
        intros Hg Hi Ho Hb.
        destruct (gl_step B G Hg n) as [Hs | E]; [| rewrite <- E; exact Hi].
        destruct (excluded_middle (L._st_internal (snd (G (S n))) = None)) as [Hn | Hn]; [exact Hn |].
        exfalso. destruct Hs as (Hiff & _ & _).
        assert (Hr : L._st_reset (snd (G (S n))) = false).
        { apply not_true_is_false. intros Er.
          apply Hiff in Er. rewrite <- (gl_flag B G (S n) Hg), Hb in Er. discriminate Er. }
        pose proof (tla_at _ n (gl_tla B G Hg)) as Ht. cbv beta in Ht.
        destruct Ht as [Ht | Et]; [| rewrite <- Et in Hn; exact (Hn Hi)].
        destruct (next_int _ _ Ht Hr Hn) as (_ & _ & Hy).
        destruct (Hy Hi) as (y & Hop).
        pose proof (op_lab y _ _ (proj1 (gl_lab B G Hg n)) Hop) as Hl. unfold lab_at in Hl.
        rewrite <- (pc_regs _ _ (gl_regs B G n Hg)) in Hl.
        rewrite (op_at_addr _ _ Hl) in Ho. discriminate Ho.
Qed.

(* ========================================================================== *)
(* A call                                                                     *)
(* ========================================================================== *)

(* A state of a call of `x` from the state `l` at the label: at the label, or
        internal; the regs that the call keeps, `ra`, `a0`, `a1`, the
        memory, those of `l`; the PC not at `ra`. *)
Definition cin (x : op) (l : state) (g : state * bool * L.state) : Prop :=
        let sl := fst (fst g) in
        let sr := snd g in
        ((lab_at x sl /\ (L._st_internal sr = None \/ int_at x sr)) \/ int_at x sr)
        /\ abi_stepcond l sl
        /\ abi_ra sl = abi_ra l
        /\ abi_arg0 sl = abi_arg0 l
        /\ abi_arg1 sl = abi_arg1 l
        /\ st_mem sl = st_mem l
        /\ _pc_addr sl <> abi_ra l.

Lemma pre_cin x l g :
        pre_of x l ->
        cin x l g ->
                pre_of x (fst (fst g)).
Proof.
        intros Hp (_ & Ha & _ & H0 & H1 & _).
        pose proof (sp_eq _ _ Ha) as Es.
        destruct x; cbn [pre_of] in *;
                unfold setup_precond, append_precond, read_precond, truncate_prefix_precond,
                        flush_precond, stat_precond, abi_precond in *;
                rewrite <- Es; rewrite ?H0, ?H1; exact Hp.
Qed.

Lemma cin_ret x l g sl' sr' :
        cin x l g ->
        sc_of x (fst (fst g)) sl' sr' ->
                _pc_addr sl' = abi_ra l
                /\ abi_stepcond l sl'
                /\ cframe x l sl'.
Proof.
        intros Hin Hs.
        destruct (sc_back x _ _ _ Hs) as (Ha & Hpc).
        pose proof (sc_frame x _ _ _ Hs) as Hf.
        destruct Hin as (_ & Ha0 & Hra & H0 & H1 & Hm & _).
        split; [rewrite Hpc; exact Hra |].
        split; [exact (abi_stepcond_trans _ _ _ Ha0 Ha) |].
        destruct x; cbn [cframe] in *; rewrite ?H0, ?H1, ?Hm in Hf; exact Hf.
Qed.

(* A step from a state of the call: still in the call, or its return. *)
Lemma cin_step B G x l n :
        glued B G ->
        pre_of x l ->
        cin x l (G n) ->
        snd (B (S n)) = false ->
                cin x l (G (S n))
                \/ (sc_of x (fst (fst (G n))) (fst (fst (G (S n)))) (snd (G (S n)))
                    /\ L._st_internal (snd (G (S n))) = None).
Proof.
        intros Hg Hp Hin Hb.
        destruct (gl_step B G Hg n) as [Hs | E]; [| left; rewrite <- E; exact Hin].
        destruct Hs as (Hiff & Hnone & Hsome).
        assert (Hr : L._st_reset (snd (G (S n))) = false).
        { apply not_true_is_false. intros Er.
          apply Hiff in Er. rewrite <- (gl_flag B G (S n) Hg), Hb in Er. discriminate Er. }
        pose proof (pre_cin x l _ Hp Hin) as Hp'.
        destruct Hin as (Hlab & Ha0 & Hra0 & H00 & H10 & Hm0 & Hpc0).
        destruct (L._st_internal (snd (G (S n)))) as [z |] eqn:Ei.
        - left.
          assert (Hsi : stepcond_internal (fst (fst (G n))) (fst (fst (G (S n))))).
          { apply Hsome; [exact Hr | first [discriminate | rewrite Ei; discriminate]]. }
          destruct Hsi as (Ha & Hm & Hra & H0 & H1 & Hnr).
          assert (Hz : z = op_name x).
          { pose proof (tla_at _ n (gl_tla B G Hg)) as Ht. cbv beta in Ht.
            destruct Ht as [Ht | Et].
            - destruct (next_int _ _ Ht Hr ltac:(rewrite Ei; discriminate)) as (Hn1 & Hn2 & _).
              destruct Hlab as [(Hl & [Hi | Hi]) | Hi].
              + rewrite (Hn1 Hi), (lab_op x _ _ (proj1 (gl_lab B G Hg n)) Hl) in Ei. congruence.
              + unfold int_at in Hi. rewrite (Hn2 ltac:(rewrite Hi; discriminate)), Hi in Ei. congruence.
              + unfold int_at in Hi. rewrite (Hn2 ltac:(rewrite Hi; discriminate)), Hi in Ei. congruence.
            - rewrite <- Et in Ei.
              destruct Hlab as [(_ & [Hi | Hi]) | Hi]; unfold int_at in Hi; congruence. }
          subst z.
          split; [right; exact Ei |].
          split; [exact (abi_stepcond_trans _ _ _ Ha0 Ha) |].
          split; [congruence |]. split; [congruence |]. split; [congruence |].
          split; [unfold abi_opt_stepcond_preserve_mem in Hm; congruence |].
          intros E. apply Hnr. unfold abi_opt_stepcond_return. congruence.
        - right. split; [| reflexivity].
          apply (tls_get x _ (snd (G n))); [apply Hnone; [exact Hr | first [reflexivity | exact Ei]] | | exact Hp'].
          destruct Hlab as [(Hl & _) | Hi]; [left; exact Hl | right; exact Hi].
Qed.

(* The spec state of a return from `sl`, with the result of `x`. *)
Definition rstate (x : op) (sl : state) (sr : L.state) : L.state :=
        L.Build_state false (L._st_op sr) (L._st_internal sr)
                (L.st_setup sr) (L.st_log sr) (L.st_truncate_offset sr)
                (L.st_dur_lo sr) (L.st_dur_hi sr) (L.st_arg sr)
                (res_of x sl (ret_to (abi_ra sl) sl)).

(* In a call, its fair return is enabled. *)
Lemma cin_enabled x l g :
        pre_of x l ->
        cin x l g ->
                exists g', gfair g g' /\ g <> g'.
Proof.
        intros Hp Hin.
        pose proof (pre_cin x l g Hp Hin) as Hp'.
        destruct g as ((sl & b) & sr). cbn [fst snd] in Hp'.
        destruct Hin as (Hlab & _ & Hra & _ & _ & _ & Hpc). cbn [fst snd] in Hlab, Hra, Hpc.
        assert (Hrange : 0 <= abi_ra sl < 2 ^ 64) by (unfold abi_ra; apply abi_range).
        destruct (ret_to_abi (abi_ra sl) sl Hrange eq_refl) as (Ha & Hm & Hr).
        exists ((ret_to (abi_ra sl) sl, false), rstate x sl sr).
        split.
        - split; [reflexivity |]. cbn [fst snd].
          apply (fair_intro x).
          + destruct Hlab as [(Hl & _) | Hi]; [left; exact Hl | right; exact Hi].
          + exact Hp'.
          + unfold abi_opt_stepcond_preserve_mem in Hm.
            destruct x; cbn [sc_of];
                first [ exact (conj (conj Ha (conj Hm Hr)) eq_refl)
                      | exact (conj Ha (conj (fun a _ => f_equal (fun m => m a) (eq_sym Hm))
                                (conj Hr eq_refl))) ].
        - intros E. injection E as E1 _ _.
          assert (Ep : _pc_addr sl = abi_ra sl).
          { rewrite E1 at 1. exact (reg_pc _ _ (ret_to_pc (abi_ra sl) sl) Hrange). }
          apply Hpc. rewrite Ep. exact Hra.
Qed.

(* The fair step from a state of the call leaves it. *)
Lemma cin_fair x l g g' :
        cin x l g ->
        gfair g g' ->
                ~ cin x l g'.
Proof.
        intros Hin (_ & Hf) Hin'.
        destruct (fair_sc _ _ _ _ Hf) as (y & Hs).
        destruct (sc_back y _ _ _ Hs) as (_ & Hpc).
        destruct Hin as (_ & _ & Hra & _). destruct Hin' as (_ & _ & _ & _ & _ & _ & Hne).
        apply Hne. rewrite Hpc. exact Hra.
Qed.

(* `leads_wf` from the index `i` on, with the first exit. *)
Lemma leads_from {St : Type} (sigma : behavior St) (A : St -> St -> Prop) (P : St -> Prop)
                (Q : St -> St -> Prop) i :
        (\wf (\lift2 A) \sub (fun s => s))%tla sigma ->
        (forall n, (i <= n)%nat -> P (sigma n) -> P (sigma (S n)) \/ Q (sigma n) (sigma (S n))) ->
        (forall s, P s -> exists s', A s s' /\ s <> s') ->
        (forall n, (i <= n)%nat -> P (sigma n) -> A (sigma n) (sigma (S n)) -> ~ P (sigma (S n))) ->
        P (sigma i) ->
                exists j,
                (i <= j)%nat
                /\ (forall k, (i <= k <= j)%nat -> P (sigma k))
                /\ Q (sigma j) (sigma (S j)).
Proof.
        intros Hwf Hstep Hen HA Hi.
        destruct (excluded_middle (forall d, P (sigma (i + d)%nat))) as [Hall | Hno].
        - exfalso. destruct (wf_at sigma A Hwf i) as (m & Hm).
          + intros j. exact (Hen _ (Hall j)).
          + apply (HA (i + m)%nat ltac:(lia) (Hall m) Hm).
            rewrite <- Nat.add_succ_r. exact (Hall (S m)).
        - destruct (least (fun d => ~ P (sigma (i + d)%nat))) as (d & Hd & Hlt).
          + destruct (excluded_middle (exists d, ~ P (sigma (i + d)%nat))) as [H | H]; [exact H |].
            exfalso. apply Hno. intros d.
            destruct (excluded_middle (P (sigma (i + d)%nat))) as [Hp | Hp]; [exact Hp |].
            exfalso. apply H. exists d. exact Hp.
          + destruct d as [| d]; [rewrite Nat.add_0_r in Hd; contradiction |].
            assert (Hp : forall m, (m <= d)%nat -> P (sigma (i + m)%nat)).
            { intros m Hm. destruct (excluded_middle (P (sigma (i + m)%nat))) as [H | H]; [exact H |].
              exfalso. exact (Hlt m ltac:(lia) H). }
            exists (i + d)%nat. split; [lia |]. split.
            * intros k Hk. replace k with (i + (k - i))%nat by lia. apply Hp. lia.
            * destruct (Hstep (i + d)%nat ltac:(lia) (Hp d (le_n d))) as [H | H]; [| exact H].
              exfalso. apply Hd. rewrite Nat.add_succ_r. exact H.
Qed.

(* A call in the glue returns, without a reset. *)
Lemma call_G B G x i :
        glued B G ->
        pre_of x (fst (fst (G i))) ->
        cin x (fst (fst (G i))) (G i) ->
        (forall k, (i < k)%nat -> snd (B k) = false) ->
                exists j,
                (i <= j)%nat
                /\ (forall k, (i <= k <= j)%nat -> cin x (fst (fst (G i))) (G k))
                /\ sc_of x (fst (fst (G j))) (fst (fst (G (S j)))) (snd (G (S j)))
                /\ L._st_internal (snd (G (S j))) = None.
Proof.
        intros Hg Hp Hi Hb.
        destruct (leads_from G gfair (cin x (fst (fst (G i))))
                (fun g g' => sc_of x (fst (fst g)) (fst (fst g')) (snd g')
                        /\ L._st_internal (snd g') = None) i (gl_fair B G Hg))
                as (j & Hij & Hall & Hq).
        - intros n Hn Hc. exact (cin_step B G x _ n Hg Hp Hc (Hb (S n) ltac:(lia))).
        - intros s Hs. exact (cin_enabled x _ s Hp Hs).
        - intros n _ Hc Ha. exact (cin_fair x _ _ _ Hc Ha).
        - exact Hi.
        - exists j. split; [exact Hij |]. split; [exact Hall |]. exact Hq.
Qed.

(* ========================================================================== *)
(* A call, on the machine                                                     *)
(* ========================================================================== *)

(* A state of a call from the state `l` at the label: the regs that the
        call keeps, `ra`, `a0`, `a1`, the memory out of the data of tl_log,
        those of `l`; the PC not at `ra`. *)
Definition in_call (l s : state) : Prop :=
        abi_stepcond l s
        /\ abi_ra s = abi_ra l
        /\ abi_arg0 s = abi_arg0 l
        /\ abi_arg1 s = abi_arg1 l
        /\ _pc_addr s <> abi_ra l
        /\ (forall a, in_tl (definitions.bv_unsigned a) = false -> st_mem s a = st_mem l a).

(* The return of a call of `x` from the state `l` at the label. *)
Definition ret_call (x : op) (l s : state) : Prop :=
        _pc_addr s = abi_ra l
        /\ abi_stepcond l s
        /\ (forall a,
                in_tl (definitions.bv_unsigned a) = false ->
                match x with
                        | Oread => definitions.bv_unsigned a < abi_arg0 l
                                \/ abi_arg0 l + abi_arg1 l <= definitions.bv_unsigned a
                        | Ostat => definitions.bv_unsigned a < abi_arg0 l
                                \/ abi_arg0 l + 32 <= definitions.bv_unsigned a
                        | _ => True
                        end ->
                        st_mem s a = st_mem l a).

Lemma in_call_of B G x i k :
        glued B G ->
        cin x (fst (fst (G i))) (G k) ->
                in_call (fst (B i)) (fst (B k)).
Proof.
        intros Hg (_ & Ha & Hra & H0 & H1 & Hm & Hpc).
        pose proof (gl_regs B G i Hg) as Ei. pose proof (gl_regs B G k Hg) as Ek.
        split; [exact (abi_stepcond_regs _ _ _ _ Ei Ek Ha) |].
        split; [unfold abi_ra in *; rewrite (regs_z _ _ _ Ei), (regs_z _ _ _ Ek); exact Hra |].
        split; [unfold abi_arg0, abi_a0 in *; rewrite (regs_z _ _ _ Ei), (regs_z _ _ _ Ek); exact H0 |].
        split; [unfold abi_arg1, abi_a1 in *; rewrite (regs_z _ _ _ Ei), (regs_z _ _ _ Ek); exact H1 |].
        split.
        - rewrite (pc_regs _ _ Ek). unfold abi_ra in *. rewrite (regs_z _ _ _ Ei). exact Hpc.
        - intros a Ha'. rewrite (gl_mem B G k a Hg Ha'), (gl_mem B G i a Hg Ha'), Hm. reflexivity.
Qed.

Lemma ret_call_of B G x i j :
        glued B G ->
        cin x (fst (fst (G i))) (G j) ->
        sc_of x (fst (fst (G j))) (fst (fst (G (S j)))) (snd (G (S j))) ->
                ret_call x (fst (B i)) (fst (B (S j))).
Proof.
        intros Hg Hc Hs.
        destruct (cin_ret x _ _ _ _ Hc Hs) as (Hpc & Ha & Hf).
        pose proof (gl_regs B G i Hg) as Ei. pose proof (gl_regs B G (S j) Hg) as Ej.
        split; [rewrite (pc_regs _ _ Ej), Hpc; unfold abi_ra; symmetry; exact (regs_z _ _ _ Ei) |].
        split; [exact (abi_stepcond_regs _ _ _ _ Ei Ej Ha) |].
        intros a Ha' Hw. rewrite (gl_mem B G (S j) a Hg Ha'), (gl_mem B G i a Hg Ha').
        assert (E0 : abi_arg0 (fst (B i)) = abi_arg0 (fst (fst (G i))))
                by (unfold abi_arg0, abi_a0; exact (regs_z _ _ _ Ei)).
        assert (E1 : abi_arg1 (fst (B i)) = abi_arg1 (fst (fst (G i))))
                by (unfold abi_arg1, abi_a1; exact (regs_z _ _ _ Ei)).
        destruct x; cbn [cframe] in Hf; cbv iota in Hw; rewrite ?E0, ?E1 in Hw;
                first [ exact (Hf a Hw) | rewrite Hf; reflexivity ].
Qed.

(* A call of `x`, entered at `i` with its precondition, outside a call of
        the spec or already in it, returns if there is no reset after `i`:
        the states up to `j` are in the call (the PC may be anywhere but at
        `ra`), the step from `j` is its return with the step condition of
        `x`, after it no call is in progress. *)
Theorem sgl_call B G x i :
        glued B G ->
        _pc_addr (fst (B i)) = op_addr x ->
        pre_of x (fst (B i)) ->
        abi_ra (fst (B i)) <> op_addr x ->
        (L._st_internal (snd (G i)) = None \/ int_at x (snd (G i))) ->
        (forall k, (i < k)%nat -> snd (B k) = false) ->
                exists j,
                (i <= j)%nat
                /\ (forall k, (i <= k <= j)%nat ->
                        in_call (fst (B i)) (fst (B k))
                        /\ ((_pc_addr (fst (B k)) = op_addr x
                                /\ (L._st_internal (snd (G k)) = None \/ int_at x (snd (G k))))
                            \/ int_at x (snd (G k))))
                /\ ret_call x (fst (B i)) (fst (B (S j)))
                /\ sc_of x (fst (fst (G j))) (fst (fst (G (S j)))) (snd (G (S j)))
                /\ L._st_internal (snd (G (S j))) = None.
Proof.
        intros Hg Hpc Hp Hra Hint Hb.
        pose proof (gl_regs B G i Hg) as Ei.
        assert (Hpl : _pc_addr (fst (fst (G i))) = op_addr x)
                by (rewrite <- (pc_regs _ _ Ei); exact Hpc).
        assert (Hral : abi_ra (fst (fst (G i))) = abi_ra (fst (B i)))
                by (unfold abi_ra; symmetry; exact (regs_z _ _ _ Ei)).
        assert (Hin : cin x (fst (fst (G i))) (G i)).
        { split; [left; exact (conj Hpl Hint) |].
          split; [apply abi_stepcond_refl |].
          split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
          split; [reflexivity |].
          rewrite Hpl, Hral. intros E. exact (Hra (eq_sym E)). }
        destruct (call_G B G x i Hg (pre_regs x _ _ Ei Hp) Hin Hb) as (j & Hij & Hall & Hsc & Hnone).
        exists j. split; [exact Hij |].
        split; [| split; [exact (ret_call_of B G x i j Hg (Hall j ltac:(lia)) Hsc) |
                split; [exact Hsc | exact Hnone]]].
        intros k Hk. pose proof (Hall k Hk) as Hc. split; [exact (in_call_of B G x i k Hg Hc) |].
        destruct Hc as ([(Hl & Hi) | Hi] & _); [left | right; exact Hi].
        split; [| exact Hi]. unfold lab_at in Hl. rewrite (pc_regs _ _ (gl_regs B G k Hg)). exact Hl.
Qed.
