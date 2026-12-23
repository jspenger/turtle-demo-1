(* SPDX-License-Identifier: NoAssertionLicense *)
(* GENERATED_BY_AI: CLAUDE_FABLE_5_2 OR OPUS_5_5 *)

(* thm_2: a run without the facts of E, the facts of E at a step, and a call
        of tl_log along a run. *)

Require Import Stdlib.ZArith.ZArith.

Require Import turtle.tla.TLA.
Require Import turtle.compat.sail.riscv.prelude_all.
Require Import turtle.compat.sail.riscv.lib.unsafe.extern.prelude_all.
Require Import turtle.demo.log.thm_def.
Require Import turtle.demo.log.gen.log_if.

Module FT := turtle.demo.log.tl_file_spec_tla.

#[local] Open Scope Z_scope.

(* `run` without r_enter, r_pre, r_data. *)
Record run0 (mu : behavior ((state * bool) * FT.state)) : Prop := {
        q_init :
                rb mu 0 = false
                /\ start (rs mu 0)
                /\ rfs mu 0 = None
                /\ rfl mu 0 = nil ;
        q_reset : forall k,
                rb mu (S k) = true ->
                        start (rs mu (S k))
                        /\ ((rb mu k = true /\ rfs mu (S k) = rfs mu k /\ rfl mu (S k) = rfl mu k)
                            \/ (rfs mu (S k) = None /\ FT.fs_op_reset (rfl mu k) (rfl mu (S k)))) ;
        q_step : forall k,
                rb mu (S k) = false ->
                rs mu (S k) <> rs mu k ->
                (forall y, fop_at (rs mu k) = Some y -> abi_ra (rs mu k) <> _pc_addr (rs mu k)) ->
                        STEP (rs mu k) (rfs mu k) (rfl mu k) (rs mu (S k)) (rfs mu (S k)) (rfl mu (S k)) ;
        q_off : forall k,
                rb mu (S k) = false ->
                fop_at (rs mu k) = None ->
                        rfs mu (S k) = rfs mu k /\ rfl mu (S k) = rfl mu k ;
        q_stay : forall k y,
                rb mu (S k) = false ->
                rs mu (S k) = rs mu k ->
                fop_at (rs mu k) = Some y ->
                fpre y (rs mu k) (rfs mu k) ->
                abi_ra (rs mu k) <> _pc_addr (rs mu k) ->
                        rfs mu (S k) = rfs mu k /\ rfl mu (S k) = rfl mu k ;
        (* Fairness of the code of tl_log, up to a reset. *)
        q_fair_exec : forall x (P : state -> Prop),
                (forall s, P s -> in_sec x s) ->
                (forall s, P s -> exists s', exec_eval_step_1 s s' /\ s' <> s) ->
                (forall s s', P s -> exec_eval_step_2 s s' -> P s') ->
                forall i,
                P (rs mu i) ->
                        exists j,
                        (i <= j)%nat
                        /\ P (rs mu j)
                        /\ (exec_eval_step_1 (rs mu j) (rs mu (S j)) \/ rb mu (S j) = true) ;
        (* Fairness of the file: a call of the file returns, up to a reset. *)
        q_fair_file : forall i y,
                fop_at (rs mu i) = Some y ->
                fpre y (rs mu i) (rfs mu i) ->
                abi_ra (rs mu i) <> _pc_addr (rs mu i) ->
                        exists j,
                        (i <= j)%nat
                        /\ rs mu j = rs mu i
                        /\ rfs mu j = rfs mu i
                        /\ rfl mu j = rfl mu i
                        /\ (rs mu (S j) <> rs mu j \/ rb mu (S j) = true) ;
}.

(* The step condition of E at the step k of the machine. *)
Definition efacts (mu : behavior ((state * bool) * FT.state)) (k : nat) : Prop :=
        let sl  := rs mu k in
        let sl' := rs mu (S k) in
        (pc_internal e_static sl = false ->
                pc_internal e_static sl' = true ->
                        at_label e_static sl = true)
        /\ (addr_in_log_sec e_static (_pc_addr sl) = false ->
                at_label e_static sl' = true ->
                        E_precond e_static sl')
        /\ (addr_in_log_sec e_static (_pc_addr sl) = false ->
                rb mu (S k) = false ->
                forall addr,
                addr_in_data_sec e_static (definitions.bv_unsigned addr) ->
                        st_mem sl' addr = st_mem sl addr).

(* A call of `x` entered at position i, from outside tl_log. *)
Definition entry (mu : behavior ((state * bool) * FT.state)) (x : op) (i : nat) : Prop :=
        _pc_addr (rs mu i) = op_addr x
        /\ exists i', i = S i'
                /\ rb mu i = false
                /\ addr_in_log_sec e_static (_pc_addr (rs mu i')) = false.

(* The positions i to n are in tl_log (or the file), without a reset after i. *)
Definition inside (mu : behavior ((state * bool) * FT.state)) (i n : nat) : Prop :=
        (i <= n)%nat
        /\ forall k, (i <= k <= n)%nat ->
                addr_in_log_sec e_static (_pc_addr (rs mu k)) = true
                /\ ((i < k)%nat -> rb mu k = false).
