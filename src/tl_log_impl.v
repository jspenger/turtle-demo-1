(* GENERATED_BY_AI: CLAUDE_FABLE_5_2 OR OPUS_5_5 *)

Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Strings.String.

Require Import turtle.compat.sail.riscv.prelude_all.

#[local] Open Scope Z_scope.
#[local] Open Scope string_scope.
#[local] Open Scope asm_scope.

Definition _tl_log_sec : source_section :=
        s_data (
                .space  48
        ).

Definition tl_log_setup_sec (e : env) : source_section :=
        let tl_file_setup := e "tl_file_setup" in
        let tl_file_pread := e "tl_file_pread" in
        let _tl_log       := e ".tl_log" in
        s_text (
        (* tl_log_setup: *)
                lui     t0, %hi(_tl_log)        ::
                addi    t0, t0, %lo(_tl_log)    ::
                sw      ra, 24(t0)              ::
                srli    t1, ra, 32              ::
                sw      t1, 28(t0)              ::
                lw      t1, 0(t0)               ::
                addi    a0, zero, 0             ::
                addi    t2, zero, 1             ::
                beq     t1, t2, 152             ::
                bne     t1, zero, 144           ::
                addi    t1, zero, 2             ::
                sw      t1, 0(t0)               ::
                lui     ra, %hi(tl_file_setup)  ::
                jalr    ra, ra, %lo(tl_file_setup)      ::
                bne     a0, zero, 124           ::
                lui     a0, %hi(_tl_log)        ::
                addi    a0, a0, %lo(_tl_log)    ::
                addi    a0, a0, 4               ::
                addi    a1, zero, 1             ::
                addi    a2, zero, 0             ::
                lui     ra, %hi(tl_file_pread)  ::
                jalr    ra, ra, %lo(tl_file_pread)      ::
                addi    t1, zero, 1             ::
                bne     a0, t1, 88              ::
                lui     t0, %hi(_tl_log)        ::
                addi    t0, t0, %lo(_tl_log)    ::
                lw      t1, 4(t0)               ::
                slli    a2, t1, 3               ::
                addi    a2, a2, 8               ::
                addi    a0, t0, 16              ::
                addi    a1, zero, 8             ::
                lui     ra, %hi(tl_file_pread)  ::
                jalr    ra, ra, %lo(tl_file_pread)      ::
                addi    t1, zero, 8             ::
                bne     a0, t1, 44              ::
                lui     t0, %hi(_tl_log)        ::
                addi    t0, t0, %lo(_tl_log)    ::
                lw      t1, 16(t0)              ::
                sw      t1, 8(t0)               ::
                lw      t1, 20(t0)              ::
                sw      t1, 12(t0)              ::
                addi    t1, zero, 1             ::
                sw      t1, 0(t0)               ::
                addi    a0, zero, 0             ::
                jal     zero, 8                 ::
        (* .err: *)
                addi    a0, zero, (-1)          ::
        (* .exit: *)
                lui     t0, %hi(_tl_log)        ::
                addi    t0, t0, %lo(_tl_log)    ::
                lw      t1, 28(t0)              ::
                slli    t1, t1, 32              ::
                lw      ra, 24(t0)              ::
                slli    ra, ra, 32              ::
                srli    ra, ra, 32              ::
                or      ra, ra, t1              ::
                jalr    zero, ra, 0             ::
        nil).

Definition tl_log_append_sec (e : env) : source_section :=
        let tl_file_pwrite := e "tl_file_pwrite" in
        let _tl_log        := e ".tl_log" in
        s_text (
        (* tl_log_append: *)
                lui     t0, %hi(_tl_log)        ::
                addi    t0, t0, %lo(_tl_log)    ::
                sw      ra, 24(t0)              ::
                srli    t1, ra, 32              ::
                sw      t1, 28(t0)              ::
                lw      t1, 0(t0)               ::
                addi    t2, zero, 1             ::
                bne     t1, t2, 192             ::
                lw      t1, 12(t0)              ::
                lw      t2, 16(t0)              ::
                sub     t2, t1, t2              ::
                lui     t3, 128                 ::
                sub     t2, t3, t2              ::
                bltu    t2, a1, 168             ::
                add     t2, t1, a1              ::
                lui     t3, 262144              ::
                bgeu    t2, t3, 156             ::
                sw      a0, 32(t0)              ::
                srli    t2, a0, 32              ::
                sw      t2, 36(t0)              ::
                sw      a1, 40(t0)              ::
                sw      zero, 44(t0)            ::
        (* .loop: *)
                lw      t4, 44(t0)              ::
                lw      a1, 40(t0)              ::
                sub     a1, a1, t4              ::
                beq     a1, zero, 104           ::
                lw      t1, 12(t0)              ::
                add     t1, t1, t4              ::
                lui     t3, 128                 ::
                addi    t2, t3, (-1)            ::
                and     t1, t1, t2              ::
                sub     t2, t3, t1              ::
                bgeu    t2, a1, 8               ::
                addi    a1, t2, 0               ::
        (* .min: *)
                add     a2, t3, t1              ::
                lw      a0, 32(t0)              ::
                slli    a0, a0, 32              ::
                srli    a0, a0, 32              ::
                lw      t2, 36(t0)              ::
                slli    t2, t2, 32              ::
                or      a0, a0, t2              ::
                add     a0, a0, t4              ::
                lui     ra, %hi(tl_file_pwrite) ::
                jalr    ra, ra, %lo(tl_file_pwrite)     ::
                bge     zero, a0, 44            ::
                lui     t0, %hi(_tl_log)        ::
                addi    t0, t0, %lo(_tl_log)    ::
                lw      t4, 44(t0)              ::
                add     t4, t4, a0              ::
                sw      t4, 44(t0)              ::
                jal     zero, (-112)            ::
        (* .done: *)
                lw      a0, 12(t0)              ::
                add     a0, a0, t4              ::
                sw      a0, 12(t0)              ::
                jal     zero, 8                 ::
        (* .err: *)
                addi    a0, zero, (-1)          ::
        (* .exit: *)
                lui     t0, %hi(_tl_log)        ::
                addi    t0, t0, %lo(_tl_log)    ::
                lw      t1, 28(t0)              ::
                slli    t1, t1, 32              ::
                lw      ra, 24(t0)              ::
                slli    ra, ra, 32              ::
                srli    ra, ra, 32              ::
                or      ra, ra, t1              ::
                jalr    zero, ra, 0             ::
        nil).

Definition tl_log_read_sec (e : env) : source_section :=
        let tl_file_pread := e "tl_file_pread" in
        let _tl_log       := e ".tl_log" in
        s_text (
        (* tl_log_read: *)
                lui     t0, %hi(_tl_log)        ::
                addi    t0, t0, %lo(_tl_log)    ::
                lw      t1, 0(t0)               ::
                addi    t2, zero, 1             ::
                bne     t1, t2, 72              ::
                beq     a1, zero, 68            ::
                lw      t1, 16(t0)              ::
                blt     a2, t1, 60              ::
                lw      t1, 20(t0)              ::
                bge     a2, t1, 52              ::
                sub     t1, t1, a2              ::
                bgeu    t1, a1, 8               ::
                addi    a1, t1, 0               ::
        (* .min_1: *)
                lui     t3, 128                 ::
                addi    t2, t3, (-1)            ::
                and     t1, a2, t2              ::
                sub     t2, t3, t1              ::
                bgeu    t2, a1, 8               ::
                addi    a1, t2, 0               ::
        (* .min_2: *)
                add     a2, t3, t1              ::
                lui     t0, %hi(tl_file_pread)  ::
                jalr    zero, t0, %lo(tl_file_pread)    ::
        (* .err: *)
                addi    a0, zero, (-1)          ::
                jalr    zero, ra, 0             ::
        nil).

Definition tl_log_truncate_prefix_sec (e : env) : source_section :=
        let _tl_log := e ".tl_log" in
        s_text (
        (* tl_log_truncate_prefix: *)
                lui     t0, %hi(_tl_log)        ::
                addi    t0, t0, %lo(_tl_log)    ::
                lw      t1, 0(t0)               ::
                addi    t2, zero, 1             ::
                bne     t1, t2, 32              ::
                lw      t1, 8(t0)               ::
                blt     a0, t1, 24              ::
                lw      t1, 20(t0)              ::
                blt     t1, a0, 16              ::
                sw      a0, 8(t0)               ::
                addi    a0, zero, 0             ::
                jalr    zero, ra, 0             ::
        (* .err: *)
                addi    a0, zero, (-1)          ::
                jalr    zero, ra, 0             ::
        nil).

Definition tl_log_flush_sec (e : env) : source_section :=
        let tl_file_pwrite    := e "tl_file_pwrite" in
        let tl_file_fdatasync := e "tl_file_fdatasync" in
        let _tl_log           := e ".tl_log" in
        s_text (
        (* tl_log_flush: *)
                lui     t0, %hi(_tl_log)        ::
                addi    t0, t0, %lo(_tl_log)    ::
                sw      ra, 24(t0)              ::
                srli    t1, ra, 32              ::
                sw      t1, 28(t0)              ::
                lw      t1, 0(t0)               ::
                addi    t2, zero, 1             ::
                bne     t1, t2, 164             ::
                addi    t1, zero, 2             ::
                sw      t1, 0(t0)               ::
                lw      t1, 4(t0)               ::
                slli    t1, t1, 3               ::
                addi    a2, zero, 16            ::
                sub     a2, a2, t1              ::
                addi    a0, t0, 8               ::
                addi    a1, zero, 8             ::
                lui     ra, %hi(tl_file_pwrite) ::
                jalr    ra, ra, %lo(tl_file_pwrite)     ::
                addi    t1, zero, 8             ::
                bne     a0, t1, 116             ::
                lui     ra, %hi(tl_file_fdatasync)      ::
                jalr    ra, ra, %lo(tl_file_fdatasync)  ::
                bne     a0, zero, 104           ::
                lui     t0, %hi(_tl_log)        ::
                addi    t0, t0, %lo(_tl_log)    ::
                lw      t1, 4(t0)               ::
                xori    t1, t1, 1               ::
                sw      t1, 4(t0)               ::
                addi    a0, t0, 4               ::
                addi    a1, zero, 1             ::
                addi    a2, zero, 0             ::
                lui     ra, %hi(tl_file_pwrite) ::
                jalr    ra, ra, %lo(tl_file_pwrite)     ::
                addi    t1, zero, 1             ::
                bne     a0, t1, 56              ::
                lui     ra, %hi(tl_file_fdatasync)       ::
                jalr    ra, ra, %lo(tl_file_fdatasync)   ::
                bne     a0, zero, 44            ::
                lui     t0, %hi(_tl_log)        ::
                addi    t0, t0, %lo(_tl_log)    ::
                lw      t1, 8(t0)               ::
                sw      t1, 16(t0)              ::
                lw      t1, 12(t0)              ::
                sw      t1, 20(t0)              ::
                addi    t1, zero, 1             ::
                sw      t1, 0(t0)               ::
                addi    a0, zero, 0             ::
                jal     zero, 8                 ::
        (* .err: *)
                addi    a0, zero, (-1)          ::
        (* .exit: *)
                lui     t0, %hi(_tl_log)        ::
                addi    t0, t0, %lo(_tl_log)    ::
                lw      t1, 28(t0)              ::
                slli    t1, t1, 32              ::
                lw      ra, 24(t0)              ::
                slli    ra, ra, 32              ::
                srli    ra, ra, 32              ::
                or      ra, ra, t1              ::
                jalr    zero, ra, 0             ::
        nil).

Definition tl_log_stat_sec (e : env) : source_section :=
        let _tl_log := e ".tl_log" in
        s_text (
        (* tl_log_stat: *)
                lui     t0, %hi(_tl_log)        ::
                addi    t0, t0, %lo(_tl_log)    ::
                lw      t1, 0(t0)               ::
                addi    t2, zero, 1             ::
                bne     t1, t2, 60              ::
                lui     t1, 128                 ::
                sw      t1, 0(a0)               ::
                sw      zero, 4(a0)             ::
                lw      t1, 16(t0)              ::
                sw      t1, 8(a0)               ::
                sw      zero, 12(a0)            ::
                lw      t1, 20(t0)              ::
                sw      t1, 16(a0)              ::
                sw      zero, 20(a0)            ::
                lw      t1, 12(t0)              ::
                sw      t1, 24(a0)              ::
                sw      zero, 28(a0)            ::
                addi    a0, zero, 0             ::
                jalr    zero, ra, 0             ::
        (* .err: *)
                addi    a0, zero, (-1)          ::
                jalr    zero, ra, 0             ::
        nil).

Definition tl_log_impl_s : source :=
        fun e =>
                (".tl_log", _tl_log_sec) ::
                ("tl_log_setup", tl_log_setup_sec e) ::
                ("tl_log_append", tl_log_append_sec e) ::
                ("tl_log_read", tl_log_read_sec e) ::
                ("tl_log_truncate_prefix", tl_log_truncate_prefix_sec e) ::
                ("tl_log_flush", tl_log_flush_sec e) ::
                ("tl_log_stat", tl_log_stat_sec e) ::
                nil.
