/* GENERATED_BY_AI: CLAUDE_FABLE_5_2 OR OPUS_5_5 */
        .option norvc
        .option norelax
        .section        .data
.tl_log:
        .space  48
        .text
        .globl  tl_log_setup
tl_log_setup:
        lui     t0, %hi(.tl_log)
        addi    t0, t0, %lo(.tl_log)
        sw      ra, 24(t0)
        srli    t1, ra, 32
        sw      t1, 28(t0)
        lw      t1, 0(t0)
        addi    a0, zero, 0
        addi    t2, zero, 1
        beq     t1, t2, . + 152
        bne     t1, zero, . + 144
        addi    t1, zero, 2
        sw      t1, 0(t0)
        lui     ra, %hi(tl_file_setup)
        jalr    ra, ra, %lo(tl_file_setup)
        bne     a0, zero, . + 124
        lui     a0, %hi(.tl_log)
        addi    a0, a0, %lo(.tl_log)
        addi    a0, a0, 4
        addi    a1, zero, 1
        addi    a2, zero, 0
        lui     ra, %hi(tl_file_pread)
        jalr    ra, ra, %lo(tl_file_pread)
        addi    t1, zero, 1
        bne     a0, t1, . + 88
        lui     t0, %hi(.tl_log)
        addi    t0, t0, %lo(.tl_log)
        lw      t1, 4(t0)
        slli    a2, t1, 3
        addi    a2, a2, 8
        addi    a0, t0, 16
        addi    a1, zero, 8
        lui     ra, %hi(tl_file_pread)
        jalr    ra, ra, %lo(tl_file_pread)
        addi    t1, zero, 8
        bne     a0, t1, . + 44
        lui     t0, %hi(.tl_log)
        addi    t0, t0, %lo(.tl_log)
        lw      t1, 16(t0)
        sw      t1, 8(t0)
        lw      t1, 20(t0)
        sw      t1, 12(t0)
        addi    t1, zero, 1
        sw      t1, 0(t0)
        addi    a0, zero, 0
        jal     zero, . + 8
        addi    a0, zero, -1
        lui     t0, %hi(.tl_log)
        addi    t0, t0, %lo(.tl_log)
        lw      t1, 28(t0)
        slli    t1, t1, 32
        lw      ra, 24(t0)
        slli    ra, ra, 32
        srli    ra, ra, 32
        or      ra, ra, t1
        jalr    zero, ra, 0
        .globl  tl_log_append
tl_log_append:
        lui     t0, %hi(.tl_log)
        addi    t0, t0, %lo(.tl_log)
        sw      ra, 24(t0)
        srli    t1, ra, 32
        sw      t1, 28(t0)
        lw      t1, 0(t0)
        addi    t2, zero, 1
        bne     t1, t2, . + 192
        lw      t1, 12(t0)
        lw      t2, 16(t0)
        sub     t2, t1, t2
        lui     t3, 128
        sub     t2, t3, t2
        bltu    t2, a1, . + 168
        add     t2, t1, a1
        lui     t3, 262144
        bgeu    t2, t3, . + 156
        sw      a0, 32(t0)
        srli    t2, a0, 32
        sw      t2, 36(t0)
        sw      a1, 40(t0)
        sw      zero, 44(t0)
        lw      t4, 44(t0)
        lw      a1, 40(t0)
        sub     a1, a1, t4
        beq     a1, zero, . + 104
        lw      t1, 12(t0)
        add     t1, t1, t4
        lui     t3, 128
        addi    t2, t3, -1
        and     t1, t1, t2
        sub     t2, t3, t1
        bgeu    t2, a1, . + 8
        addi    a1, t2, 0
        add     a2, t3, t1
        lw      a0, 32(t0)
        slli    a0, a0, 32
        srli    a0, a0, 32
        lw      t2, 36(t0)
        slli    t2, t2, 32
        or      a0, a0, t2
        add     a0, a0, t4
        lui     ra, %hi(tl_file_pwrite)
        jalr    ra, ra, %lo(tl_file_pwrite)
        bge     zero, a0, . + 44
        lui     t0, %hi(.tl_log)
        addi    t0, t0, %lo(.tl_log)
        lw      t4, 44(t0)
        add     t4, t4, a0
        sw      t4, 44(t0)
        jal     zero, . - 112
        lw      a0, 12(t0)
        add     a0, a0, t4
        sw      a0, 12(t0)
        jal     zero, . + 8
        addi    a0, zero, -1
        lui     t0, %hi(.tl_log)
        addi    t0, t0, %lo(.tl_log)
        lw      t1, 28(t0)
        slli    t1, t1, 32
        lw      ra, 24(t0)
        slli    ra, ra, 32
        srli    ra, ra, 32
        or      ra, ra, t1
        jalr    zero, ra, 0
        .globl  tl_log_read
tl_log_read:
        lui     t0, %hi(.tl_log)
        addi    t0, t0, %lo(.tl_log)
        lw      t1, 0(t0)
        addi    t2, zero, 1
        bne     t1, t2, . + 72
        beq     a1, zero, . + 68
        lw      t1, 16(t0)
        blt     a2, t1, . + 60
        lw      t1, 20(t0)
        bge     a2, t1, . + 52
        sub     t1, t1, a2
        bgeu    t1, a1, . + 8
        addi    a1, t1, 0
        lui     t3, 128
        addi    t2, t3, -1
        and     t1, a2, t2
        sub     t2, t3, t1
        bgeu    t2, a1, . + 8
        addi    a1, t2, 0
        add     a2, t3, t1
        lui     t0, %hi(tl_file_pread)
        jalr    zero, t0, %lo(tl_file_pread)
        addi    a0, zero, -1
        jalr    zero, ra, 0
        .globl  tl_log_truncate_prefix
tl_log_truncate_prefix:
        lui     t0, %hi(.tl_log)
        addi    t0, t0, %lo(.tl_log)
        lw      t1, 0(t0)
        addi    t2, zero, 1
        bne     t1, t2, . + 32
        lw      t1, 8(t0)
        blt     a0, t1, . + 24
        lw      t1, 20(t0)
        blt     t1, a0, . + 16
        sw      a0, 8(t0)
        addi    a0, zero, 0
        jalr    zero, ra, 0
        addi    a0, zero, -1
        jalr    zero, ra, 0
        .globl  tl_log_flush
tl_log_flush:
        lui     t0, %hi(.tl_log)
        addi    t0, t0, %lo(.tl_log)
        sw      ra, 24(t0)
        srli    t1, ra, 32
        sw      t1, 28(t0)
        lw      t1, 0(t0)
        addi    t2, zero, 1
        bne     t1, t2, . + 164
        addi    t1, zero, 2
        sw      t1, 0(t0)
        lw      t1, 4(t0)
        slli    t1, t1, 3
        addi    a2, zero, 16
        sub     a2, a2, t1
        addi    a0, t0, 8
        addi    a1, zero, 8
        lui     ra, %hi(tl_file_pwrite)
        jalr    ra, ra, %lo(tl_file_pwrite)
        addi    t1, zero, 8
        bne     a0, t1, . + 116
        lui     ra, %hi(tl_file_fdatasync)
        jalr    ra, ra, %lo(tl_file_fdatasync)
        bne     a0, zero, . + 104
        lui     t0, %hi(.tl_log)
        addi    t0, t0, %lo(.tl_log)
        lw      t1, 4(t0)
        xori    t1, t1, 1
        sw      t1, 4(t0)
        addi    a0, t0, 4
        addi    a1, zero, 1
        addi    a2, zero, 0
        lui     ra, %hi(tl_file_pwrite)
        jalr    ra, ra, %lo(tl_file_pwrite)
        addi    t1, zero, 1
        bne     a0, t1, . + 56
        lui     ra, %hi(tl_file_fdatasync)
        jalr    ra, ra, %lo(tl_file_fdatasync)
        bne     a0, zero, . + 44
        lui     t0, %hi(.tl_log)
        addi    t0, t0, %lo(.tl_log)
        lw      t1, 8(t0)
        sw      t1, 16(t0)
        lw      t1, 12(t0)
        sw      t1, 20(t0)
        addi    t1, zero, 1
        sw      t1, 0(t0)
        addi    a0, zero, 0
        jal     zero, . + 8
        addi    a0, zero, -1
        lui     t0, %hi(.tl_log)
        addi    t0, t0, %lo(.tl_log)
        lw      t1, 28(t0)
        slli    t1, t1, 32
        lw      ra, 24(t0)
        slli    ra, ra, 32
        srli    ra, ra, 32
        or      ra, ra, t1
        jalr    zero, ra, 0
        .globl  tl_log_stat
tl_log_stat:
        lui     t0, %hi(.tl_log)
        addi    t0, t0, %lo(.tl_log)
        lw      t1, 0(t0)
        addi    t2, zero, 1
        bne     t1, t2, . + 60
        lui     t1, 128
        sw      t1, 0(a0)
        sw      zero, 4(a0)
        lw      t1, 16(t0)
        sw      t1, 8(a0)
        sw      zero, 12(a0)
        lw      t1, 20(t0)
        sw      t1, 16(a0)
        sw      zero, 20(a0)
        lw      t1, 12(t0)
        sw      t1, 24(a0)
        sw      zero, 28(a0)
        addi    a0, zero, 0
        jalr    zero, ra, 0
        addi    a0, zero, -1
        jalr    zero, ra, 0
