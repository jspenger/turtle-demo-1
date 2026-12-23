Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.Strings.String.
Require Import Stdlib.Lists.List.

Require Import turtle.tla.TLA.
Require Import turtle.compat.sail.riscv.prelude_all.
Require Import turtle.compat.sail.riscv.lib.unsafe.extern.prelude_all.

Require turtle.demo.log.tl_file_spec_tla.

#[local] Open Scope string_scope.
#[local] Open Scope Z_scope.
#[local] Open Scope tla_scope.

Definition _mem_bytes (s : state) (addr count : Z) : list Z :=
        let byte_i (i : nat) := 
                definitions.bv_unsigned
                        (st_mem s
                                (definitions.Z_to_bv 64 (addr + Z.of_nat i))) in
        map byte_i (seq 0 (Z.to_nat count)).

Definition stepcond (sl sl' : state) : Prop :=
        abi_stepcond sl sl'
                /\ abi_opt_stepcond_preserve_mem sl sl'
                /\ abi_opt_stepcond_return sl sl'.

(* tl_file_setup *)

Definition setup_at_label (e : env) (sl : state) : Prop :=
        _pc_addr sl =
                e "tl_file_setup".

Definition setup_labels_eq (e : env) (sl : state) (sr : tl_file_spec_tla.state) : Prop :=
        setup_at_label e sl <->
                tl_file_spec_tla._st_op sr = Some "tl_file_setup".

Definition setup_precond (sl : state) : Prop :=
        abi_precond sl.

Definition setup_arg_eq (sr : tl_file_spec_tla.state) : Prop :=
        tl_file_spec_tla.st_arg sr =
                tl_file_spec_tla.arg_setup.

Definition setup_ret_eq (sl' : state) (sr' : tl_file_spec_tla.state) : Prop :=
        tl_file_spec_tla.st_res sr' =
                tl_file_spec_tla.res_setup (abi_signed_res0 sl').

Definition setup_stepcond (sl sl' : state) (sr' : tl_file_spec_tla.state) : Prop :=
        stepcond sl sl'
                /\ setup_ret_eq sl' sr'.

(* tl_file_pread *)

Definition pread_at_label (e : env) (sl : state) : Prop :=
        _pc_addr sl =
                e "tl_file_pread".

Definition pread_labels_eq (e : env) (sl : state) (sr : tl_file_spec_tla.state) : Prop :=
        pread_at_label e sl <->
                tl_file_spec_tla._st_op sr = Some "tl_file_pread".

Definition pread_precond (sl : state) (sr : tl_file_spec_tla.state) : Prop :=
        abi_precond sl
                /\ tl_file_spec_tla.st_setup sr = Some true
                /\ abi_arg0 sl + abi_arg1 sl <= 2^64.

Definition pread_arg_eq (sl : state) (sr : tl_file_spec_tla.state) : Prop :=
        tl_file_spec_tla.st_arg sr =
                tl_file_spec_tla.arg_pread (abi_arg1 sl) (abi_signed_arg2 sl).

Definition pread_ret_eq (sl sl' : state) (sr' : tl_file_spec_tla.state) : Prop :=
        tl_file_spec_tla.st_res sr' =
                tl_file_spec_tla.res_pread
                        (abi_signed_res0 sl')
                        (_mem_bytes sl' (abi_arg0 sl) (abi_signed_res0 sl')).

Definition pread_stepcond (sl sl' : state) (sr' : tl_file_spec_tla.state) : Prop :=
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
                /\ pread_ret_eq sl sl' sr'.

(* tl_file_pwrite *)(* tl_file_pwrite *)

Definition pwrite_at_label (e : env) (sl : state) : Prop :=
        _pc_addr sl =
                e "tl_file_pwrite".

Definition pwrite_labels_eq (e : env) (sl : state) (sr : tl_file_spec_tla.state) : Prop :=
        pwrite_at_label e sl <->
                tl_file_spec_tla._st_op sr = Some "tl_file_pwrite".

Definition pwrite_precond (sl : state) (sr : tl_file_spec_tla.state) : Prop :=
        abi_precond sl
                /\ tl_file_spec_tla.st_setup sr = Some true
                /\ abi_arg0 sl + abi_arg1 sl <= 2^64.

Definition pwrite_arg_eq (sl : state) (sr : tl_file_spec_tla.state) : Prop :=
        tl_file_spec_tla.st_arg sr =
                tl_file_spec_tla.arg_pwrite
                        (_mem_bytes sl
                                (abi_arg0 sl)
                                (abi_arg1 sl))
                        (abi_signed_arg2 sl).

Definition pwrite_ret_eq (sl' : state) (sr' : tl_file_spec_tla.state) : Prop :=
        tl_file_spec_tla.st_res sr' =
                tl_file_spec_tla.res_pwrite (abi_signed_res0 sl').

Definition pwrite_stepcond (sl sl' : state) (sr' : tl_file_spec_tla.state) : Prop :=
        stepcond sl sl'
                /\ pwrite_ret_eq sl' sr'.

(* tl_file_fdatasync*)

Definition fdatasync_at_label (e : env) (sl : state) : Prop :=
        _pc_addr sl =
                e "tl_file_fdatasync".

Definition fdatasync_labels_eq (e : env) (sl : state) (sr : tl_file_spec_tla.state) : Prop :=
        fdatasync_at_label e sl <->
                tl_file_spec_tla._st_op sr = Some "tl_file_fdatasync".

Definition fdatasync_precond (sl : state) (sr : tl_file_spec_tla.state) : Prop :=
        abi_precond sl
                /\ tl_file_spec_tla.st_setup sr = Some true.

Definition fdatasync_arg_eq (sr : tl_file_spec_tla.state) : Prop :=
        tl_file_spec_tla.st_arg sr =
                tl_file_spec_tla.arg_fdatasync.

Definition fdatasync_ret_eq (sl' : state) (sr' : tl_file_spec_tla.state) : Prop :=
        tl_file_spec_tla.st_res sr' =
                tl_file_spec_tla.res_fdatasync (abi_signed_res0 sl').

Definition fdatasync_stepcond (sl sl' : state) (sr' : tl_file_spec_tla.state) : Prop :=
        stepcond sl sl'
                /\ fdatasync_ret_eq sl' sr'.

(* tl_file *)

Definition tl_file_labels_eq (e : env) (sl : state) (sr : tl_file_spec_tla.state) : Prop :=
           setup_labels_eq     e sl sr
        /\ pread_labels_eq     e sl sr
        /\ pwrite_labels_eq    e sl sr
        /\ fdatasync_labels_eq e sl sr.

Definition tl_file_args_eq (e : env) (sl : state) (sr : tl_file_spec_tla.state) : Prop :=
           (setup_at_label     e sl -> setup_precond     sl    -> setup_arg_eq        sr)
        /\ (pread_at_label     e sl -> pread_precond     sl sr -> pread_arg_eq     sl sr)
        /\ (pwrite_at_label    e sl -> pwrite_precond    sl sr -> pwrite_arg_eq    sl sr)
        /\ (fdatasync_at_label e sl -> fdatasync_precond sl sr -> fdatasync_arg_eq    sr).

Definition tl_file_stepcond (e : env) (sl : state) (sr : tl_file_spec_tla.state) (sl' : state) (sr' : tl_file_spec_tla.state) : Prop :=
           (setup_at_label     e sl -> setup_precond     sl    -> setup_stepcond     sl sl' sr')
        /\ (pread_at_label     e sl -> pread_precond     sl sr -> pread_stepcond     sl sl' sr')
        /\ (pwrite_at_label    e sl -> pwrite_precond    sl sr -> pwrite_stepcond    sl sl' sr')
        /\ (fdatasync_at_label e sl -> fdatasync_precond sl sr -> fdatasync_stepcond sl sl' sr').

Definition tl_file_fair (e : env) (sl : state) (sr : tl_file_spec_tla.state) (sl' : state) (sr' : tl_file_spec_tla.state) : Prop :=
           (setup_at_label     e sl /\ setup_precond     sl    /\ setup_stepcond     sl sl' sr')
        \/ (pread_at_label     e sl /\ pread_precond     sl sr /\ pread_stepcond     sl sl' sr')
        \/ (pwrite_at_label    e sl /\ pwrite_precond    sl sr /\ pwrite_stepcond    sl sl' sr')
        \/ (fdatasync_at_label e sl /\ fdatasync_precond sl sr /\ fdatasync_stepcond sl sl' sr').

Definition unsafe_tl_file (e : env) : property (state * bool) :=
        (* Map from `state * bool * tl_file_spec_tla.state` to `state * bool` *)
        \map fst (
                (* Map from `tl_file_spec_tla.state` to `state * bool * tl_file_spec_tla.state`,
                        where `bool` is the `reset` flag from `exec_reset`
                        *)
                (\rel_map
                        (fun sr (s : state * bool * tl_file_spec_tla.state) => sr = snd s)
                        tl_file_spec_tla.spec)
                (* If labels are equal then args are equal
                        *)
                \land [] \lift1 (fun s =>
                        let sl := fst (fst s) in
                        let sr := snd s in
                        tl_file_labels_eq e sl sr
                        /\
                        tl_file_args_eq   e sl sr)
                (* Always reset else stepcond
                        *)
                \land [][\lift2 (fun s s' =>
                        let sl  := fst (fst s) in
                        let sr  := snd s in
                        let sl' := fst (fst s') in
                        let sr' := snd s' in
                        let reset' := snd (fst s') in
                        (reset' = true
                                <-> tl_file_spec_tla._st_reset sr' = true)
                        /\
                        (tl_file_spec_tla._st_reset sr' = false
                                -> tl_file_stepcond e sl sr sl' sr'))]_ id
                (* Fairness
                        *)
                \land \wf (\lift2 (fun s s' =>
                        let sl  := fst (fst s) in
                        let sr  := snd s in
                        let sl' := fst (fst s') in
                        let sr' := snd s' in
                        tl_file_spec_tla._st_reset sr' = false
                                /\ tl_file_fair e sl sr sl' sr')) \sub id).
