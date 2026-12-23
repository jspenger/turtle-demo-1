(* SPDX-License-Identifier: NoAssertionLicense *)
(* GENERATED_BY_AI: CLAUDE_FABLE_5_2 OR OPUS_5_5 *)

(* thm_2: a call of tl_log along a run keeps the regs of the caller,
        returns to `ra` with the frame of the procedure, or is reset. *)

Require Import Stdlib.Bool.Bool.
Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Arith.Wf_nat.

Require Import turtle.tla.TLA.
Require Import turtle.gen.a_proof.
Require Import turtle.compat.sail.riscv.prelude_all.
Require Import turtle.compat.sail.riscv.lib.unsafe.extern.prelude_all.
Require Import turtle.demo.log.conf_default.
Require Import turtle.demo.log.tl_log_spec.
Require Import turtle.demo.log.thm_def.
Require Import turtle.demo.log.gen.log_if.
Require Import turtle.demo.log.gen.log_base.
Require Import turtle.gen.f_proof.
Require Import turtle.gen.j_proof.
Require Import turtle.gen.k_proof.
Require Import turtle.demo.log.gen.log2_if.
Require Import turtle.demo.log.gen.log_spec.

Module T := rv64d_types.
Module L := turtle.demo.log.tl_log_spec_tla.
Module FT := turtle.demo.log.tl_file_spec_tla.

#[local] Open Scope Z_scope.

(* ========================================================================== *)
(* The return, from RET                                                       *)
(* ========================================================================== *)

Lemma pre_E x l :
        _pc_addr l = op_addr x ->
        E_precond e_static l ->
                pre_of x l.
Proof.
        intros Hpc (Hp & _ & _ & _ & _ & _ & _ & Ha & Hr & Hs & _).
        destruct x; cbn [pre_of].
        - exact Hp.
        - split; [exact Hp | apply Ha; exact Hpc].
        - split; [exact Hp | apply Hr; exact Hpc].
        - exact Hp.
        - exact Hp.
        - split; [exact Hp |]. pose proof (Hs Hpc) as H.
          unfold addr_in_mem_or_stack, conf_memory_addr, conf_memory_size,
                conf_stack_addr, conf_stack_size in H.
          lia.
Qed.

Lemma pre_zt x s :
        pre_of x s -> pre_of x (zt s).
Proof.
        destruct x; exact (fun H => H).
Qed.

Lemma sc_ret y a b r :
        sc_of y a b r ->
                abi_stepcond a b /\ _pc_addr b = abi_ra a.
Proof.
        destruct y; cbn [sc_of];
                first [ intros ((H1 & _ & H3) & _); exact (conj H1 H3)
                      | intros (H1 & _ & H3 & _); exact (conj H1 H3) ].
Qed.

(* The step condition of the procedure, at the return. *)
Lemma ret_sc x l sg s s' fs' fl' :
        _pc_addr l = op_addr x ->
        E_precond e_static l ->
        RET x l sg s s' fs' fl' ->
                sc_of x (zt (cp l)) (zr x l s') (ret_state x sg l s').
Proof.
        intros Hpc He (_ & _ & Htls & _).
        apply (tls_get x _ _ _ _ Htls); [right; reflexivity |].
        apply pre_zt. exact (pre_tr x l l (cp l) (lab_eq_refl l) (lab_cp l) (pre_E x l Hpc He)).
Qed.

Lemma ret_regs x l sg s s' fs' fl' :
        _pc_addr l = op_addr x ->
        E_precond e_static l ->
        RET x l sg s s' fs' fl' ->
                _pc_addr s' = abi_ra l
                /\ abi_stepcond l s'
                /\ conf_default s'.
Proof.
        intros Hpc He Hr.
        destruct (sc_ret _ _ _ _ (ret_sc x l sg s s' fs' fl' Hpc He Hr)) as (Ha & Hp).
        assert (Ha' : abi_stepcond l s').
        { apply (abi_stepcond_trans _ _ _ (abi_stepcond_cp l)).
          exact (abi_stepcond_regs _ _ (cp l) s' eq_refl (eq_sym (zr_regs x l s')) Ha). }
        split; [| split; [exact Ha' |]].
        - rewrite <- (pc_regs _ _ (zr_regs x l s')), Hp. exact (ra_zt_cp l).
        - destruct He as (_ & Hc & _). exact (conf_keep l s' (proj2 Ha') Hc).
Qed.

(* The frame of a return. *)
Lemma ret_frame x l sg s s' fs' fl' :
        _pc_addr l = op_addr x ->
        E_precond e_static l ->
        RET x l sg s s' fs' fl' ->
                mem_frame x l s'.
Proof.
        intros Hpc He Hr.
        pose proof (ret_sc x l sg s s' fs' fl' Hpc He Hr) as Hs.
        destruct Hr as (_ & Hfr & _).
        destruct x; cbn [mem_frame frame sc_of zr] in *; try exact Hfr.
        - destruct Hs as (_ & Hm & _).
          intros a Ha E. rewrite arg0_zt_cp, arg1_zt_cp in Hm.
          specialize (Hm a Ha). rewrite (zt_out s' a E), (zt_out (cp l) a E) in Hm. exact Hm.
        - destruct Hs as (_ & Hm & _).
          intros a Ha E. rewrite arg0_zt_cp in Hm.
          specialize (Hm a Ha). rewrite (zt_out s' a E), (zt_out (cp l) a E) in Hm. exact Hm.
Qed.

(* The first `j` from `i` on with `P j`. *)
Lemma least_le (P : nat -> Prop) i j0 :
        (i <= j0)%nat ->
        P j0 ->
                exists j, (i <= j <= j0)%nat /\ P j /\ forall k, (i <= k < j)%nat -> ~ P k.
Proof.
        intros H1 H2. remember (j0 - i)%nat as m eqn:Em. revert j0 H1 H2 Em.
        induction m as [m IH] using lt_wf_ind. intros j0 H1 H2 Em.
        destruct (excluded_middle (exists k, (i <= k < j0)%nat /\ P k)) as [(k & Hk & Hp) | Hno].
        - destruct (IH (k - i)%nat ltac:(lia) k ltac:(lia) Hp eq_refl) as (j & Hj & Hpj & Hb).
          exists j. split; [lia |]. exact (conj Hpj Hb).
        - exists j0. split; [lia |]. split; [exact H2 |].
          intros k Hk Hp. apply Hno. exists k. exact (conj Hk Hp).
Qed.

(* ========================================================================== *)
(* A call along a run                                                         *)
(* ========================================================================== *)

(* The model of log_spec enters the call at `i`. *)
Lemma entry_pin mu (HC : forall x, contract x) (Hrun : run mu) x i :
        entry mu x i ->
                exists i', i = S i'
                /\ m_ph (mdl mu i) = Pin x (rs mu i) (ent x (rs mu i) (m_sg (mdl mu i'))).
Proof.
        intros (Hpc & i' & -> & Hb & Hl). exists i'. split; [reflexivity |].
        assert (Ep : m_ph (mdl mu i') = Pout).
        { pose proof (inv_all mu HC Hrun i') as Hi. unfold inv in Hi.
          destruct (m_ph (mdl mu i')) as [| y l sg0]; [reflexivity |].
          destruct Hi as (_ & HCk & _). rewrite (c_log HC y _ _ _ _ _ HCk) in Hl. discriminate Hl. }
        rewrite mdl_S. unfold nx. rewrite Hb, Ep, (op_at_addr _ _ Hpc). reflexivity.
Qed.

Lemma pin_all mu (HC : forall x, contract x) (Hrun : run mu) x i n :
        entry mu x i ->
        inside mu i n ->
                exists sg0, forall k, (i <= k <= n)%nat -> m_ph (mdl mu k) = Pin x (rs mu i) sg0.
Proof.
        intros He (_ & Hin).
        destruct (entry_pin mu HC Hrun x i He) as (i' & Ei & Ep).
        exists (ent x (rs mu i) (m_sg (mdl mu i'))).
        intros k. induction k as [| k IH]; intros Hk; [lia |].
        destruct (Nat.eq_dec i (S k)) as [<- | Hne]; [exact Ep |].
        destruct (pin_next mu k _ _ _ (IH ltac:(lia))) as [E | E]; [| exact E].
        exfalso. pose proof (inv_all mu HC Hrun (S k)) as Hi. unfold inv in Hi. rewrite E in Hi.
        destruct Hi as (Hl & _). destruct (Hin (S k) ltac:(lia)) as (Hl' & _).
        rewrite Hl' in Hl. discriminate Hl.
Qed.

Lemma call_C mu (HC : forall x, contract x) (Hrun : run mu) x i n :
        entry mu x i ->
        inside mu i n ->
                exists sg0, forall k, (i <= k <= n)%nat ->
                C x (HC x) (rs mu i) sg0 (rs mu k) (rfs mu k) (rfl mu k)
                /\ rb mu k = false
                /\ _pc_addr (rs mu i) = op_addr x
                /\ E_precond e_static (rs mu i).
Proof.
        intros He Hin. destruct (pin_all mu HC Hrun x i n He Hin) as (sg0 & Hp).
        exists sg0. intros k Hk. pose proof (inv_all mu HC Hrun k) as Hi. unfold inv in Hi.
        rewrite (Hp k Hk) in Hi. destruct Hi as (Hb & HCk & Hpl & HE & _).
        exact (conj HCk (conj Hb (conj Hpl HE))).
Qed.

Lemma call_RET mu (HC : forall x, contract x) (Hrun : run mu) x i n :
        entry mu x i ->
        inside mu i n ->
        rb mu (S n) = false ->
        addr_in_log_sec e_static (_pc_addr (rs mu (S n))) = false ->
                exists sg0,
                RET x (rs mu i) sg0 (rs mu n) (rs mu (S n)) (rfs mu (S n)) (rfl mu (S n))
                /\ _pc_addr (rs mu i) = op_addr x
                /\ E_precond e_static (rs mu i).
Proof.
        intros He Hin Hb Hout.
        assert (Hn : (i <= n <= n)%nat) by (destruct Hin as (H & _); lia).
        destruct (call_C mu HC Hrun x i n He Hin) as (sg0 & Hc).
        destruct (Hc n Hn) as (HCn & _ & Hpl & HE).
        exists sg0. split; [| exact (conj Hpl HE)].
        destruct (c_next mu HC Hrun n x _ _ HCn Hb) as [(Hs & _ & _) | (_ & _ & [H | (H & _)])].
        - exfalso. rewrite Hs, (c_log HC x _ _ _ _ _ HCn) in Hout. discriminate Hout.
        - exact H.
        - exfalso. rewrite (c_log HC x _ _ _ _ _ H) in Hout. discriminate Hout.
Qed.

Lemma call_end mu (HC : forall x, contract x) (Hrun : run mu) x i :
        entry mu x i ->
                exists n,
                inside mu i n
                /\ addr_in_log_sec e_static (_pc_addr (rs mu (S n))) = false.
Proof.
        intros He. destruct (entry_pin mu HC Hrun x i He) as (i' & Ei & Ep).
        destruct (log_spec.call_ends mu HC Hrun i _ _ _ Ep) as (j0 & Hij0 & _ & Hj0).
        destruct (least_le (fun j => m_ph (mdl mu (S j)) = Pout) i j0 Hij0 Hj0)
                as (j & Hj & Hout & Hfirst).
        assert (Hpin : forall k, (i <= k <= j)%nat ->
                m_ph (mdl mu k) = Pin x (rs mu i) (ent x (rs mu i) (m_sg (mdl mu i')))).
        { intros k. induction k as [| k IH]; intros Hk; [lia |].
          destruct (Nat.eq_dec i (S k)) as [<- | Hne]; [exact Ep |].
          destruct (pin_next mu k _ _ _ (IH ltac:(lia))) as [E | E]; [| exact E].
          exfalso. exact (Hfirst k ltac:(lia) E). }
        exists j. split.
        - split; [lia |]. intros k Hk. pose proof (inv_all mu HC Hrun k) as Hi. unfold inv in Hi.
          rewrite (Hpin k Hk) in Hi. destruct Hi as (Hb & HCk & _).
          split; [exact (c_log HC x _ _ _ _ _ HCk) | intros _; exact Hb].
        - pose proof (inv_all mu HC Hrun (S j)) as Hi. unfold inv in Hi. rewrite Hout in Hi.
          destruct Hi as (Hl & _). exact Hl.
Qed.

(* ========================================================================== *)
(* thm_2                                                                      *)
(* ========================================================================== *)

Lemma call_inside (mu : behavior ((state * bool) * FT.state)) :
        run mu ->
        (forall x, contract x) ->
        forall x i n,
        entry mu x i ->
        inside mu i n ->
                abi_stepcond (rs mu i) (rs mu n)
                /\ conf_default (rs mu n).
Proof.
        intros Hr HC x i n He Hin.
        assert (Hn : (i <= n <= n)%nat) by (destruct Hin as (H & _); lia).
        destruct (call_C mu HC Hr x i n He Hin) as (sg0 & Hc).
        destruct (Hc n Hn) as (HCn & _).
        split; [exact (c_abi x (HC x) _ _ _ _ _ HCn) |].
        exact (proj1 (proj2 (c_in x (HC x) _ _ _ _ _ HCn))).
Qed.

Lemma call_ret (mu : behavior ((state * bool) * FT.state)) :
        run mu ->
        (forall x, contract x) ->
        forall x i n,
        entry mu x i ->
        inside mu i n ->
        rb mu (S n) = false ->
        addr_in_log_sec e_static (_pc_addr (rs mu (S n))) = false ->
                _pc_addr (rs mu (S n)) = abi_ra (rs mu i)
                /\ abi_stepcond (rs mu i) (rs mu (S n))
                /\ conf_default (rs mu (S n))
                /\ mem_frame x (rs mu i) (rs mu (S n)).
Proof.
        intros Hr HC x i n He Hin Hb Hout.
        destruct (call_RET mu HC Hr x i n He Hin Hb Hout) as (sg0 & HR & Hpl & HE).
        destruct (ret_regs _ _ _ _ _ _ _ Hpl HE HR) as (Hpc & Ha & Hc).
        split; [exact Hpc |]. split; [exact Ha |]. split; [exact Hc |].
        exact (ret_frame _ _ _ _ _ _ _ Hpl HE HR).
Qed.

Lemma call_ends (mu : behavior ((state * bool) * FT.state)) :
        run mu ->
        (forall x, contract x) ->
        forall x i,
        entry mu x i ->
                exists n,
                inside mu i n
                /\ (rb mu (S n) = true
                    \/ addr_in_log_sec e_static (_pc_addr (rs mu (S n))) = false).
Proof.
        intros Hr HC x i He. destruct (call_end mu HC Hr x i He) as (n & Hin & Hl).
        exists n. split; [exact Hin | right; exact Hl].
Qed.
