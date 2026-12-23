Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.Strings.String.
Require Import Stdlib.Lists.List.

Require Import turtle.tla.TLA.
Require Import turtle.compat.sail.riscv.prelude_all.
Require Import turtle.compat.sail.riscv.lib.unsafe.extern.prelude_all.

Require turtle.demo.log.tl_log_spec_tla.

#[local] Open Scope string_scope.
#[local] Open Scope Z_scope.
#[local] Open Scope tla_scope.

Definition _mem_bytes (s : state) (addr count : Z) : list Z :=
        let byte_i (i : nat) :=
                definitions.bv_unsigned
                        (st_mem s
                                (definitions.Z_to_bv 64 (addr + Z.of_nat i))) in
        map byte_i (seq 0 (Z.to_nat count)).

Definition _mem_64 (s : state) (addr : Z) : Z :=
        definitions.bv_signed
                (st_mem_read s
                        (definitions.Z_to_bv 64 addr)
                        8).

Definition stepcond (sl sl' : state) : Prop :=
        abi_stepcond sl sl'
                /\ abi_opt_stepcond_preserve_mem sl sl'
                /\ abi_opt_stepcond_return sl sl'.

Definition stepcond_internal (sl sl' : state) : Prop :=
        abi_stepcond sl sl'
                /\ abi_opt_stepcond_preserve_mem sl sl'
                /\ abi_ra sl'   = abi_ra sl
                /\ abi_arg0 sl' = abi_arg0 sl
                /\ abi_arg1 sl' = abi_arg1 sl
                /\ ~ abi_opt_stepcond_return sl sl'.

(* tl_log_setup *)

Definition setup_at_label (e : env) (sl : state) : Prop :=
        _pc_addr sl =
                e "tl_log_setup".

Definition setup_internal (sr : tl_log_spec_tla.state) : Prop :=
        tl_log_spec_tla._st_internal sr =
                Some "tl_log_setup".

Definition setup_labels_eq (e : env) (sl : state) (sr : tl_log_spec_tla.state) : Prop :=
        setup_at_label e sl <->
                tl_log_spec_tla._st_op sr = Some "tl_log_setup".

Definition setup_precond (sl : state) : Prop :=
        abi_precond sl.

Definition setup_arg_eq (sr : tl_log_spec_tla.state) : Prop :=
        tl_log_spec_tla.st_arg sr =
                tl_log_spec_tla.arg_setup.

Definition setup_ret_eq (sl' : state) (sr' : tl_log_spec_tla.state) : Prop :=
        tl_log_spec_tla.st_res sr' =
                tl_log_spec_tla.res_setup (abi_signed_res0 sl').

Definition setup_stepcond (sl sl' : state) (sr' : tl_log_spec_tla.state) : Prop :=
        stepcond sl sl'
                /\ setup_ret_eq sl' sr'.

(* tl_log_append *)

Definition append_at_label (e : env) (sl : state) : Prop :=
        _pc_addr sl =
                e "tl_log_append".

Definition append_internal (sr : tl_log_spec_tla.state) : Prop :=
        tl_log_spec_tla._st_internal sr =
                Some "tl_log_append".

Definition append_labels_eq (e : env) (sl : state) (sr : tl_log_spec_tla.state) : Prop :=
        append_at_label e sl <->
                tl_log_spec_tla._st_op sr = Some "tl_log_append".

Definition append_precond (sl : state) : Prop :=
        abi_precond sl
                /\ abi_arg0 sl + abi_arg1 sl <= 2^64.

Definition append_arg_eq (sl : state) (sr : tl_log_spec_tla.state) : Prop :=
        let bytes := _mem_bytes sl (abi_arg0 sl) (abi_arg1 sl) in
        tl_log_spec_tla.st_arg sr =
                tl_log_spec_tla.arg_append bytes.

Definition append_ret_eq (sl' : state) (sr' : tl_log_spec_tla.state) : Prop :=
        tl_log_spec_tla.st_res sr' =
                tl_log_spec_tla.res_append (abi_signed_res0 sl').

Definition append_stepcond (sl sl' : state) (sr' : tl_log_spec_tla.state) : Prop :=
        stepcond sl sl'
                /\ append_ret_eq sl' sr'.

(* tl_log_read *)

Definition read_at_label (e : env) (sl : state) : Prop :=
        _pc_addr sl =
                e "tl_log_read".

Definition read_internal (sr : tl_log_spec_tla.state) : Prop :=
        tl_log_spec_tla._st_internal sr =
                Some "tl_log_read".

Definition read_labels_eq (e : env) (sl : state) (sr : tl_log_spec_tla.state) : Prop :=
        read_at_label e sl <->
                tl_log_spec_tla._st_op sr = Some "tl_log_read".

Definition read_precond (sl : state) : Prop :=
        abi_precond sl
                /\ abi_arg0 sl + abi_arg1 sl <= 2^64.

Definition read_arg_eq (sl : state) (sr : tl_log_spec_tla.state) : Prop :=
        tl_log_spec_tla.st_arg sr =
                tl_log_spec_tla.arg_read (abi_arg1 sl) (abi_signed_arg2 sl).

Definition read_ret_eq (sl sl' : state) (sr' : tl_log_spec_tla.state) : Prop :=
        let bytes := _mem_bytes sl' (abi_arg0 sl) (abi_signed_res0 sl') in
        tl_log_spec_tla.st_res sr' =
                tl_log_spec_tla.res_read (abi_signed_res0 sl') bytes.

Definition read_stepcond (sl sl' : state) (sr' : tl_log_spec_tla.state) : Prop :=
        abi_stepcond sl sl'
                (* only the buffer changes in memory *)
                /\ (forall a,
                        (
                        definitions.bv_unsigned a < abi_arg0 sl 
                        \/
                        abi_arg0 sl + abi_arg1 sl <= definitions.bv_unsigned a
                        )
                        ->
                        st_mem sl' a = st_mem sl a)
                /\ abi_opt_stepcond_return sl sl'
                /\ read_ret_eq sl sl' sr'.

(* tl_log_truncate_prefix *)

Definition truncate_prefix_at_label (e : env) (sl : state) : Prop :=
        _pc_addr sl =
                e "tl_log_truncate_prefix".

Definition truncate_prefix_internal (sr : tl_log_spec_tla.state) : Prop :=
        tl_log_spec_tla._st_internal sr =
                Some "tl_log_truncate_prefix".

Definition truncate_prefix_labels_eq (e : env) (sl : state) (sr : tl_log_spec_tla.state) : Prop :=
        truncate_prefix_at_label e sl <->
                tl_log_spec_tla._st_op sr = Some "tl_log_truncate_prefix".

Definition truncate_prefix_precond (sl : state) : Prop :=
        abi_precond sl.

Definition truncate_prefix_arg_eq (sl : state) (sr : tl_log_spec_tla.state) : Prop :=
        tl_log_spec_tla.st_arg sr =
                tl_log_spec_tla.arg_truncate_prefix (abi_signed_arg0 sl).

Definition truncate_prefix_ret_eq (sl' : state) (sr' : tl_log_spec_tla.state) : Prop :=
        tl_log_spec_tla.st_res sr' =
                tl_log_spec_tla.res_truncate_prefix (abi_signed_res0 sl').

Definition truncate_prefix_stepcond (sl sl' : state) (sr' : tl_log_spec_tla.state) : Prop :=
        stepcond sl sl'
                /\ truncate_prefix_ret_eq sl' sr'.

(* tl_log_flush *)

Definition flush_at_label (e : env) (sl : state) : Prop :=
        _pc_addr sl =
                e "tl_log_flush".

Definition flush_internal (sr : tl_log_spec_tla.state) : Prop :=
        tl_log_spec_tla._st_internal sr =
                Some "tl_log_flush".

Definition flush_labels_eq (e : env) (sl : state) (sr : tl_log_spec_tla.state) : Prop :=
        flush_at_label e sl <->
                tl_log_spec_tla._st_op sr = Some "tl_log_flush".

Definition flush_precond (sl : state) : Prop :=
        abi_precond sl.

Definition flush_arg_eq (sr : tl_log_spec_tla.state) : Prop :=
        tl_log_spec_tla.st_arg sr =
                tl_log_spec_tla.arg_flush.

Definition flush_ret_eq (sl' : state) (sr' : tl_log_spec_tla.state) : Prop :=
        tl_log_spec_tla.st_res sr' =
                tl_log_spec_tla.res_flush (abi_signed_res0 sl').

Definition flush_stepcond (sl sl' : state) (sr' : tl_log_spec_tla.state) : Prop :=
        stepcond sl sl'
                /\ flush_ret_eq sl' sr'.

(* tl_log_stat *)

Definition stat_at_label (e : env) (sl : state) : Prop :=
        _pc_addr sl =
                e "tl_log_stat".

Definition stat_internal (sr : tl_log_spec_tla.state) : Prop :=
        tl_log_spec_tla._st_internal sr =
                Some "tl_log_stat".

Definition stat_labels_eq (e : env) (sl : state) (sr : tl_log_spec_tla.state) : Prop :=
        stat_at_label e sl <->
                tl_log_spec_tla._st_op sr = Some "tl_log_stat".

Definition stat_precond (sl : state) : Prop :=
        abi_precond sl
                /\ abi_arg0 sl + 32 <= 2^64.

Definition stat_arg_eq (sr : tl_log_spec_tla.state) : Prop :=
        tl_log_spec_tla.st_arg sr =
                tl_log_spec_tla.arg_stat.

Definition stat_ret_eq (sl sl' : state) (sr' : tl_log_spec_tla.state) : Prop :=
        tl_log_spec_tla.st_res sr' =
                tl_log_spec_tla.res_stat
                        (abi_signed_res0 sl')
                        (_mem_64 sl' (abi_arg0 sl))
                        (_mem_64 sl' (abi_arg0 sl + 8))
                        (_mem_64 sl' (abi_arg0 sl + 16))
                        (_mem_64 sl' (abi_arg0 sl + 24)).

Definition stat_stepcond (sl sl' : state) (sr' : tl_log_spec_tla.state) : Prop :=
        abi_stepcond sl sl'
                /\ (forall a,
                        (
                        definitions.bv_unsigned a < abi_arg0 sl
                        \/
                        abi_arg0 sl + 32 <= definitions.bv_unsigned a
                        )
                        ->
                        st_mem sl' a = st_mem sl a)
                /\ abi_opt_stepcond_return sl sl'
                /\ stat_ret_eq sl sl' sr'.

(* tl_log *)

Definition tl_log_labels_eq (e : env) (sl : state) (sr : tl_log_spec_tla.state) : Prop :=
           setup_labels_eq           e sl sr
        /\ append_labels_eq          e sl sr
        /\ read_labels_eq            e sl sr
        /\ truncate_prefix_labels_eq e sl sr
        /\ flush_labels_eq           e sl sr
        /\ stat_labels_eq            e sl sr.

Definition tl_log_args_eq (e : env) (sl : state) (sr : tl_log_spec_tla.state) : Prop :=
           (setup_at_label           e sl -> setup_precond           sl -> setup_arg_eq              sr)
        /\ (append_at_label          e sl -> append_precond          sl -> append_arg_eq          sl sr)
        /\ (read_at_label            e sl -> read_precond            sl -> read_arg_eq            sl sr)
        /\ (truncate_prefix_at_label e sl -> truncate_prefix_precond sl -> truncate_prefix_arg_eq sl sr)
        /\ (flush_at_label           e sl -> flush_precond           sl -> flush_arg_eq              sr)
        /\ (stat_at_label            e sl -> stat_precond            sl -> stat_arg_eq               sr).

Definition tl_log_stepcond (e : env) (sl : state) (sr : tl_log_spec_tla.state) (sl' : state) (sr' : tl_log_spec_tla.state) : Prop :=
           ((setup_at_label           e sl \/ setup_internal           sr) -> setup_precond           sl -> setup_stepcond           sl sl' sr')
        /\ ((append_at_label          e sl \/ append_internal          sr) -> append_precond          sl -> append_stepcond          sl sl' sr')
        /\ ((read_at_label            e sl \/ read_internal            sr) -> read_precond            sl -> read_stepcond            sl sl' sr')
        /\ ((truncate_prefix_at_label e sl \/ truncate_prefix_internal sr) -> truncate_prefix_precond sl -> truncate_prefix_stepcond sl sl' sr')
        /\ ((flush_at_label           e sl \/ flush_internal           sr) -> flush_precond           sl -> flush_stepcond           sl sl' sr')
        /\ ((stat_at_label            e sl \/ stat_internal            sr) -> stat_precond            sl -> stat_stepcond            sl sl' sr').

Definition tl_log_fair (e : env) (sl : state) (sr : tl_log_spec_tla.state) (sl' : state) (sr' : tl_log_spec_tla.state) : Prop :=
           ((setup_at_label           e sl \/ setup_internal           sr) /\ setup_precond           sl /\ setup_stepcond           sl sl' sr')
        \/ ((append_at_label          e sl \/ append_internal          sr) /\ append_precond          sl /\ append_stepcond          sl sl' sr')
        \/ ((read_at_label            e sl \/ read_internal            sr) /\ read_precond            sl /\ read_stepcond            sl sl' sr')
        \/ ((truncate_prefix_at_label e sl \/ truncate_prefix_internal sr) /\ truncate_prefix_precond sl /\ truncate_prefix_stepcond sl sl' sr')
        \/ ((flush_at_label           e sl \/ flush_internal           sr) /\ flush_precond           sl /\ flush_stepcond           sl sl' sr')
        \/ ((stat_at_label            e sl \/ stat_internal            sr) /\ stat_precond            sl /\ stat_stepcond            sl sl' sr').

Definition tl_log_spec (e : env) : property (state * bool) :=
        (* Map from `state * bool * tl_log_spec_tla.state` to `state * bool` *)
        \map fst (
                (* Map from `tl_file_tla.state` to `state * bool * tl_file_tla.state`,
                        where `bool` is the `reset` flag from `exec_reset`
                        *)
                (\rel_map
                        (fun sr (s : state * bool * tl_log_spec_tla.state) => sr = snd s)
                        tl_log_spec_tla.spec)
                (* If labels are equal then args are equal
                        *)
                \land [] \lift1 (fun s =>
                        let sl := fst (fst s) in
                        let sr := snd s in
                        tl_log_labels_eq e sl sr
                        /\
                        tl_log_args_eq   e sl sr)
                (* Always reset else stepcond
                        *)
                \land [][\lift2 (fun s s' =>
                        let sl  := fst (fst s) in
                        let sr  := snd s in
                        let sl' := fst (fst s') in
                        let sr' := snd s' in
                        let reset' := snd (fst s') in
                        (reset' = true
                                <-> tl_log_spec_tla._st_reset sr' = true)
                        /\
                        (tl_log_spec_tla._st_reset sr' = false
                                -> tl_log_spec_tla._st_internal sr' = None
                                -> tl_log_stepcond e sl sr sl' sr')
                        /\
                        (tl_log_spec_tla._st_reset sr' = false
                                -> tl_log_spec_tla._st_internal sr' <> None
                                -> stepcond_internal sl sl'))]_ id
                (* Fairness
                        *)
                \land \wf (\lift2 (fun s s' =>
                        let sl  := fst (fst s) in
                        let sr  := snd s in
                        let sl' := fst (fst s') in
                        let sr' := snd s' in
                        tl_log_spec_tla._st_reset sr' = false
                                /\ tl_log_fair e sl sr sl' sr')) \sub id).
