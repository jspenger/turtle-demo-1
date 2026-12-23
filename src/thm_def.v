Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.Strings.String.

Require Import turtle.tla.TLA.
Require Import turtle.compat.sail.riscv.prelude_all.
Require Import turtle.compat.sail.riscv.lib.unsafe.extern.prelude_all.

Require Import turtle.demo.log.exec_reset.
Require Import turtle.demo.log.conf_default.
Require turtle.demo.log.tl_file_spec.
Require Import turtle.demo.log.tl_log_impl.
Require Import turtle.demo.log.tl_log_spec.

#[local] Open Scope bool_scope.
#[local] Open Scope string_scope.
#[local] Open Scope Z_scope.
#[local] Open Scope tla_scope.

Definition e_static : env := fun name =>
        if String.eqb name "main"                        then 0x10000
        else if String.eqb name "tl_log_setup"           then 0x11000
        else if String.eqb name "tl_log_append"          then 0x11400
        else if String.eqb name "tl_log_read"            then 0x11800
        else if String.eqb name "tl_log_truncate_prefix" then 0x11c00
        else if String.eqb name "tl_log_flush"           then 0x12000
        else if String.eqb name "tl_log_stat"            then 0x12400
        else if String.eqb name ".tl_log"                then 0x100000
        else if String.eqb name "tl_file_setup"          then 0x14000
        else if String.eqb name "tl_file_pread"          then 0x14100
        else if String.eqb name "tl_file_pwrite"         then 0x14200
        else if String.eqb name "tl_file_fdatasync"      then 0x14300
        else -1.

Definition exec_static (src : source) : property (state * bool) :=
        exec_reset (exec
                conf_default
                e_static
                (Some "main")
                (Some (conf_stack_addr + conf_stack_size))
                src).

Definition addr_in_sec (e : env) (name : string) (sec : source_section) (addr : Z) : bool :=
        (e name <=? addr)
                && (addr <? e name + _section_size sec).

Definition addr_in_log_sec (e : env) (addr : Z) : bool :=
        addr_in_sec e "tl_log_setup"             (tl_log_setup_sec e) addr
                || addr_in_sec e "tl_log_append" (tl_log_append_sec e) addr
                || addr_in_sec e "tl_log_read"   (tl_log_read_sec e) addr
                || addr_in_sec e "tl_log_truncate_prefix" (tl_log_truncate_prefix_sec e) addr 
                || addr_in_sec e "tl_log_flush"  (tl_log_flush_sec e) addr
                || addr_in_sec e "tl_log_stat"   (tl_log_stat_sec e) addr
                (* Or, at tl_file *)
                || (addr =? e "tl_file_setup")
                || (addr =? e "tl_file_pread")
                || (addr =? e "tl_file_pwrite")
                || (addr =? e "tl_file_fdatasync").

Definition at_label (e : env) (s : state) : bool :=
        (_pc_addr s =? e "tl_log_setup")
                || (_pc_addr s =? e "tl_log_append")
                || (_pc_addr s =? e "tl_log_read")
                || (_pc_addr s =? e "tl_log_truncate_prefix")
                || (_pc_addr s =? e "tl_log_flush")
                || (_pc_addr s =? e "tl_log_stat").

(* PC is internal in tl_log, i.e., not at label but within the boundary
        of the tl_log source, or within the boundary of tl_file.
        *)
Definition pc_internal (e : env) (s : state) : bool :=
        addr_in_log_sec e (_pc_addr s)
                && negb (at_label e s).

Definition addr_in_data_sec (e : env) (addr : Z) : Prop :=
        e ".tl_log" <= addr < e ".tl_log" + _section_size _tl_log_sec.

Definition rm (e : env) (s : state * bool) : option state * bool :=
        if pc_internal e (fst s)
                then (None, snd s)
                else (Some (fst s), snd s).

(* Hide the memory region of `addr_in_data_sec` *)
Definition hide (e : env) (s1 s2 : state * bool) : Prop :=
        snd s2 = snd s1
        /\
        st_regs (fst s2) = st_regs (fst s1)
        /\
        forall addr,
                ~(addr_in_data_sec e (definitions.bv_unsigned addr))
                ->
                st_mem (fst s2) addr = st_mem (fst s1) addr
        .

Definition addr_not_in_tl_log (e : env) (addr count : Z) : Prop :=
        forall a,
        addr <= a < addr + count
        ->
        ~(addr_in_data_sec e a)
        .

Definition addr_in_mem_or_stack (addr count : Z) : Prop :=
        conf_memory_addr <= addr <= conf_memory_addr + conf_memory_size - count
        \/
        conf_stack_addr  <= addr <= conf_stack_addr  + conf_stack_size  - count
        .

Definition E_precond (e : env) (s : state) : Prop :=
        abi_precond s
                (* config is OK *)
                /\ conf_default s
                (* RISC-V convention, only necessary because we don't have
                        access to caller's code *)
                /\ abi_ra s mod 2 = 0
                (* return address `ra` is not into tl_log *)
                /\ addr_in_log_sec e (abi_ra s) = false
                (* the pointer arguments passed to tl_log are not in the
                        memory of tl_log *)
                /\ (append_at_label e s -> addr_not_in_tl_log e (abi_arg0 s) (abi_arg1 s))
                /\ (read_at_label e s   -> addr_not_in_tl_log e (abi_arg0 s) (abi_arg1 s))
                /\ (stat_at_label e s   -> addr_not_in_tl_log e (abi_arg0 s) 32)
                (* overflow *)
                /\ (append_at_label e s -> abi_arg0 s + abi_arg1 s <= 2^64)
                /\ (read_at_label e s   -> abi_arg0 s + abi_arg1 s <= 2^64)
                (* the pointer argument passed to tl_stat is in mem or in
                        stack *)
                /\ (stat_at_label e s   -> addr_in_mem_or_stack (abi_arg0 s) 32)
                (* the source code is in mem *)
                /\ exec_init_src_1 (tl_log_setup_sec e)           (e "tl_log_setup") s
                /\ exec_init_src_1 (tl_log_append_sec e)          (e "tl_log_append") s
                /\ exec_init_src_1 (tl_log_read_sec e)            (e "tl_log_read") s
                /\ exec_init_src_1 (tl_log_truncate_prefix_sec e) (e "tl_log_truncate_prefix") s
                /\ exec_init_src_1 (tl_log_flush_sec e)           (e "tl_log_flush") s
                /\ exec_init_src_1 (tl_log_stat_sec e)            (e "tl_log_stat") s.

(* Environment assumptions... *)
Definition E (e : env) : property (state * bool) :=
        []
        \lift2 (
        fun s s' =>
        let sl  := fst s  in
        let sl' := fst s' in
        (       (* tl_log always entered at label
                        *)
                pc_internal e sl = false
                ->
                pc_internal e sl' = true
                ->
                at_label e sl = true
                )
        /\ 
        (       (* preconditions satisfied upon tl_log entered
                        at label *)
                addr_in_log_sec e (_pc_addr sl) = false
                ->
                at_label e sl' = true
                ->
                E_precond e sl'
                )
        /\
        (       (* the data section of tl_log is not modified outside of
                        tl_log *)
                addr_in_log_sec e (_pc_addr sl) = false
                ->
                snd s' = false (* not a 'reset' step *)
                ->
                forall addr,
                        addr_in_data_sec e (definitions.bv_unsigned addr)
                        ->
                        st_mem sl' addr = st_mem sl addr
                )
        )
        .

Definition thm_def : Prop :=
        let impl := (E e_static) 
                    \land
                    (exec_static tl_log_impl_s)
                    \land
                    (tl_file_spec.unsafe_tl_file e_static)
        in
        let spec := tl_log_spec e_static
        in
        valid (
                (\map (rm e_static) impl)
                \impl
                (\map (rm e_static) (\rel_map (hide e_static) (spec)))
        )
        .
