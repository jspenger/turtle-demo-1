(* GENERATED_BY_AI: CLAUDE_FABLE_5_2 OR OPUS_5_5 *)

Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Strings.String.

Require Import turtle.tla.TLA.
Require Import turtle.compat.sail.riscv.prelude_all.
Require Import turtle.compat.sail.riscv.lib.unsafe.extern.prelude_all.
Require Import turtle.compat.sail.riscv.lib.unsafe.libc.prelude_all.

Require Import turtle.demo.log.exec_reset.
Require Import turtle.demo.log.conf_default.
Require turtle.demo.log.tl_file_spec.
Require Import turtle.demo.log.tl_log_impl.
Require Import turtle.demo.log.tl_log_spec.
Require Import turtle.demo.log.thm_def.

#[local] Open Scope Z_scope.
#[local] Open Scope string_scope.
#[local] Open Scope asm_scope.
#[local] Open Scope tla_scope.

Definition main_sec (e : env) : source_section :=
        let getrandom              := e "getrandom" in
        let exit                   := e "exit" in
        let tl_log_setup           := e "tl_log_setup" in
        let tl_log_append          := e "tl_log_append" in
        let tl_log_read            := e "tl_log_read" in
        let tl_log_truncate_prefix := e "tl_log_truncate_prefix" in
        let tl_log_flush           := e "tl_log_flush" in
        let tl_log_stat            := e "tl_log_stat" in
        s_text (
        (* main: *)
                addi    sp, sp, (-48)           ::
        (* tl_log_setup() *)
                lui     ra, %hi(tl_log_setup)   ::
                jalr    ra, ra, %lo(tl_log_setup)       ::
                bne     a0, zero, 228           ::
        (* s1: number of calls, random *)
                addi    a0, sp, 0               ::
                addi    a1, zero, 8             ::
                addi    a2, zero, 0             ::
                lui     ra, %hi(getrandom)      ::
                jalr    ra, ra, %lo(getrandom)  ::
                addi    t0, zero, 8             ::
                bne     a0, t0, 200             ::
                lw      s1, 0(sp)            ::
                andi    s1, s1, 1023            ::
        (* .loop: *)
                beq     s1, zero, 176           ::
                addi    s1, s1, (-1)            ::
        (* 8 random bytes *)
                addi    a0, sp, 0               ::
                addi    a1, zero, 8             ::
                addi    a2, zero, 0             ::
                lui     ra, %hi(getrandom)      ::
                jalr    ra, ra, %lo(getrandom)  ::
                addi    t0, zero, 8             ::
                bne     a0, t0, 156             ::
        (* select the function, random *)
                lw      t0, 0(sp)            ::
                andi    t0, t0, 7               ::
                addi    t1, zero, 1             ::
                beq     t0, t1, 48              ::
                addi    t1, zero, 2             ::
                beq     t0, t1, 68              ::
                addi    t1, zero, 3             ::
                beq     t0, t1, 80              ::
                addi    t1, zero, 4             ::
                beq     t0, t1, 88              ::
        (* .append: tl_log_append(sp, 8) *)
                addi    a0, sp, 0               ::
                addi    a1, zero, 8             ::
                lui     ra, %hi(tl_log_append)  ::
                jalr    ra, ra, %lo(tl_log_append)      ::
                jal     zero, (-92)             ::
        (* .read: tl_log_read(sp + 8, 8, random) *)
                addi    a0, sp, 8               ::
                addi    a1, zero, 8             ::
                lw      a2, 4(sp)            ::
                andi    a2, a2, 1023            ::
                lui     ra, %hi(tl_log_read)    ::
                jalr    ra, ra, %lo(tl_log_read)        ::
                jal     zero, (-120)            ::
        (* .truncate_prefix: tl_log_truncate_prefix(random) *)
                lw      a0, 4(sp)            ::
                andi    a0, a0, 1023            ::
                lui     ra, %hi(tl_log_truncate_prefix) ::
                jalr    ra, ra, %lo(tl_log_truncate_prefix)     ::
                jal     zero, (-140)            ::
        (* .flush: tl_log_flush() *)
                lui     ra, %hi(tl_log_flush)   ::
                jalr    ra, ra, %lo(tl_log_flush)       ::
                bne     a0, zero, 36            ::
                jal     zero, (-156)            ::
        (* .stat: tl_log_stat(sp + 16) *)
                addi    a0, sp, 16              ::
                lui     ra, %hi(tl_log_stat)    ::
                jalr    ra, ra, %lo(tl_log_stat)        ::
                jal     zero, (-172)            ::
        (* .done: exit(0) *)
                addi    a0, zero, 0             ::
                lui     ra, %hi(exit)           ::
                jalr    ra, ra, %lo(exit)       ::
        (* .err: exit(1), restart required *)
                addi    a0, zero, 1             ::
                lui     ra, %hi(exit)           ::
                jalr    ra, ra, %lo(exit)       ::
        nil).

Definition main_s : source := fun e =>
        ("main", main_sec e) ::
        nil.

Definition e_linked : env := fun name =>
        if String.eqb name "printf"         then 0x15000
        else if String.eqb name "exit"      then 0x15100
        else if String.eqb name "getrandom" then 0x15200
        else e_static name.

Definition exec_linked (src : source) : property (state * bool) :=
        exec_reset (exec
                (conf_default)
                (e_linked)
                (Some "main")
                (Some (conf_stack_addr + conf_stack_size))
                (src)).

Definition impl_linked : property (state * bool) :=
        (exec_static tl_log_impl_s)
                \land (tl_file_spec.unsafe_tl_file e_static)
                \land (exec_reset (unsafe_libc e_linked))
                \land (exec_linked main_s).

Definition spec_linked : property (state * bool) :=
        (\rel_map (hide e_static) (tl_log_spec e_static))
                \land (exec_reset (unsafe_libc e_linked))
                \land (exec_linked main_s).

Definition thm_2_independence_1_def : Prop :=
        valid (
                (\map (rm e_static) ( 
                        E e_static
                        \land
                        exec_reset (unsafe_libc e_linked)))
                \impl
                (\univ_map (rm e_static)
                        (exec_reset (unsafe_libc e_linked)))).

Definition thm_2_independence_2_def : Prop :=
        valid (
                (\map (rm e_static) (
                        E e_static
                        \land
                        exec_linked main_s))
                \impl
                (\univ_map (rm e_static) (
                        exec_linked main_s))).

Definition thm_2_def : Prop :=
        valid (
                (\map (rm e_static) impl_linked)
                \impl
                (\map (rm e_static) spec_linked)).

Definition stack_ok : property (state * bool) := \lift1 (fun s =>
        let sl := fst s in
        conf_stack_addr <= abi_sp sl
        /\
        abi_sp sl <= conf_stack_addr + conf_stack_size).

Definition thm_2_stack_ok_def : Prop :=
        valid (
                impl_linked
                \impl
                [] stack_ok).

Definition resets_finite : property (state * bool) :=
        <>[] \lift1 (fun s => snd s = false).

Definition pc_at_exit : property (state * bool) :=
        \lift1 (fun s => _pc_addr (fst s) = e_linked "exit").

Definition thm_2_termination_1_def : Prop :=
        valid (
                (impl_linked \land resets_finite)
                \impl
                <>[] pc_at_exit).

Definition thm_2_termination_2_def : Prop :=
        valid (
                (spec_linked \land resets_finite)
                \impl
                <>[] pc_at_exit).

Definition non_trivial (F : property (state * bool)) : Prop :=
        (exists beh, F beh)
                /\ (exists beh, ~ F beh).

Definition thm_2_non_trivial_1_def : Prop :=
        non_trivial impl_linked.

Definition thm_2_non_trivial_2_def : Prop :=
        non_trivial spec_linked.
