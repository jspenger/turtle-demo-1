/* GENERATED_BY_AI: CLAUDE_FABLE_5_2 OR OPUS_5_5 */
        .option norvc
        .option norelax
        .text
        .globl  main
main:
        addi    sp, sp, -48
        lui     ra, %hi(tl_log_setup)
        jalr    ra, ra, %lo(tl_log_setup)
        bne     a0, zero, . + 228
        addi    a0, sp, 0
        addi    a1, zero, 8
        addi    a2, zero, 0
        lui     ra, %hi(getrandom)
        jalr    ra, ra, %lo(getrandom)
        addi    t0, zero, 8
        bne     a0, t0, . + 200
        lw      s1, 0(sp)
        andi    s1, s1, 1023
        beq     s1, zero, . + 176
        addi    s1, s1, -1
        addi    a0, sp, 0
        addi    a1, zero, 8
        addi    a2, zero, 0
        lui     ra, %hi(getrandom)
        jalr    ra, ra, %lo(getrandom)
        addi    t0, zero, 8
        bne     a0, t0, . + 156
        lw      t0, 0(sp)
        andi    t0, t0, 7
        addi    t1, zero, 1
        beq     t0, t1, . + 48
        addi    t1, zero, 2
        beq     t0, t1, . + 68
        addi    t1, zero, 3
        beq     t0, t1, . + 80
        addi    t1, zero, 4
        beq     t0, t1, . + 88
        addi    a0, sp, 0
        addi    a1, zero, 8
        lui     ra, %hi(tl_log_append)
        jalr    ra, ra, %lo(tl_log_append)
        jal     zero, . - 92
        addi    a0, sp, 8
        addi    a1, zero, 8
        lw      a2, 4(sp)
        andi    a2, a2, 1023
        lui     ra, %hi(tl_log_read)
        jalr    ra, ra, %lo(tl_log_read)
        jal     zero, . - 120
        lw      a0, 4(sp)
        andi    a0, a0, 1023
        lui     ra, %hi(tl_log_truncate_prefix)
        jalr    ra, ra, %lo(tl_log_truncate_prefix)
        jal     zero, . - 140
        lui     ra, %hi(tl_log_flush)
        jalr    ra, ra, %lo(tl_log_flush)
        bne     a0, zero, . + 36
        jal     zero, . - 156
        addi    a0, sp, 16
        lui     ra, %hi(tl_log_stat)
        jalr    ra, ra, %lo(tl_log_stat)
        jal     zero, . - 172
        addi    a0, zero, 0
        lui     ra, %hi(exit)
        jalr    ra, ra, %lo(exit)
        addi    a0, zero, 1
        lui     ra, %hi(exit)
        jalr    ra, ra, %lo(exit)
