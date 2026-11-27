// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
//
// CBMC Bounded Model Checking harness for the exact C11 quadratic-field kernel
// (Build Standard v1.2.0 B25).
//
// Formally proves:
//   1. Zero out-of-bounds memory accesses, zero invalid pointer dereferences, and
//      zero signed integer overflows across all symbolic vectors of length n <= 4
//      with coordinates in [-15, 15] (covering every cleared-denominator coefficient
//      of B_23, B_7, P_7, M_7, M_8, M_9) in Z[sqrt(-23)] using exact int16->int64 widening.
//   2. Strict analytic result envelopes |out_re| <= 21600, |out_im| <= 1800.
//   3. Exact all-pairs MCISQLS(7) row orthonormality <M7[r1], M7[r2]> == (r1 == r2 ? 49 : 0)
//      for every symbolic row index pair (r1, r2) in {1..6}^2.
//
// Run:
//   cbmc native/c/cbmc_harness.c --bounds-check --pointer-check --signed-overflow-check --unwind 8 --unwinding-assertions

#include <stdint.h>

#ifdef __CPROVER__
extern int8_t nondet_int8(void);
extern uint32_t nondet_uint32(void);
#else
#include <assert.h>
static int8_t nondet_int8(void) { return 3; }
static uint32_t nondet_uint32(void) { return 2; }
#define __CPROVER_assume(x) do { if (!(x)) return 0; } while (0)
#define __CPROVER_assert(x, msg) assert((x) && (msg))
#endif

typedef struct {
    const int8_t *a_re;
    const int8_t *a_im;
    const int8_t *b_re;
    const int8_t *b_im;
    uint32_t      n;
    int64_t       out_re;
    int64_t       out_im;
} qldf_quad_ctx_t;

static void qldf_quad_dot_b23(qldf_quad_ctx_t *ctx) {
    // Exact Hermitian inner product in Z[sqrt(-23)]: csign = -1, csign * d = +23
    int64_t acc_re = 0;
    int64_t acc_im = 0;
    for (uint32_t k = 0; k < ctx->n; ++k) {
        int16_t p_rr = (int16_t)((int16_t)ctx->a_re[k] * (int16_t)ctx->b_re[k]);
        int16_t p_ii = (int16_t)((int16_t)ctx->a_im[k] * (int16_t)ctx->b_im[k]);
        int16_t p_ri = (int16_t)((int16_t)ctx->a_re[k] * (int16_t)ctx->b_im[k]);
        int16_t p_ir = (int16_t)((int16_t)ctx->a_im[k] * (int16_t)ctx->b_re[k]);
        acc_re += (int64_t)p_rr + 23LL * (int64_t)p_ii;
        acc_im += (int64_t)p_ri - (int64_t)p_ir;
    }
    ctx->out_re = acc_re;
    ctx->out_im = acc_im;
}

int main(void) {
    // Part 1: Symbolic bounds, pointer, and signed-overflow proof over Z[sqrt(-23)]
    uint32_t n = nondet_uint32();
    __CPROVER_assume(n <= 4);

    int8_t a_re[4], a_im[4], b_re[4], b_im[4];
    for (uint32_t k = 0; k < 4; ++k) {
        a_re[k] = nondet_int8();
        a_im[k] = nondet_int8();
        b_re[k] = nondet_int8();
        b_im[k] = nondet_int8();
        __CPROVER_assume(a_re[k] >= -15 && a_re[k] <= 15);
        __CPROVER_assume(a_im[k] >= -15 && a_im[k] <= 15);
        __CPROVER_assume(b_re[k] >= -15 && b_re[k] <= 15);
        __CPROVER_assume(b_im[k] >= -15 && b_im[k] <= 15);
    }

    qldf_quad_ctx_t ctx = {a_re, a_im, b_re, b_im, n, 0, 0};
    qldf_quad_dot_b23(&ctx);
    // Strict analytic envelope: |acc_re| <= 4 * (225 + 23*225) = 21600, |acc_im| <= 4 * 450 = 1800
    __CPROVER_assert(ctx.out_re >= -21600LL && ctx.out_re <= 21600LL, "out_re within strict analytic envelope");
    __CPROVER_assert(ctx.out_im >= -1800LL && ctx.out_im <= 1800LL, "out_im within strict analytic envelope");

    // Part 2: Symbolic all-pairs exact orthonormality check on MCISQLS(7) at t = 2 (7*M7)
    static const int8_t M7[7][7] = {
        {0,  0,  0,  0,  0,  0,  0},
        {0,  0,  2, -1, -2,  6,  2},
        {0,  2,  0, -6, -2, -2,  1},
        {0, -1,  6,  0,  2, -2,  2},
        {0,  2, -2,  2,  0, -1,  6},
        {0, -6, -2, -2,  1,  0,  2},
        {0,  2, -1, -2,  6,  2,  0},
    };
    static const int8_t Z7[7] = {0, 0, 0, 0, 0, 0, 0};
    uint32_t r1 = nondet_uint32();
    uint32_t r2 = nondet_uint32();
    __CPROVER_assume(r1 >= 1 && r1 <= 6);
    __CPROVER_assume(r2 >= 1 && r2 <= 6);
    qldf_quad_ctx_t m7_ctx = {M7[r1], Z7, M7[r2], Z7, 7, 0, 0};
    qldf_quad_dot_b23(&m7_ctx);
    __CPROVER_assert(m7_ctx.out_re == (r1 == r2 ? 49 : 0), "MCISQLS(7) exact row orthonormality");
    __CPROVER_assert(m7_ctx.out_im == 0, "MCISQLS(7) real zero imaginary part");
    return 0;
}
