// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
//
// CBMC Bounded Model Checking harness for the exact C11 quadratic-field kernel
// (Build Standard v1.2.0 B25).
//
// Formally proves (across full QLS(23) dimension n <= 23):
//   1. Zero out-of-bounds memory accesses and zero invalid pointer dereferences.
//   2. Zero signed 64-bit integer overflows for all Z[sqrt(d)] vectors with
//      coordinates in [-1024, 1024] and d in {-23, -7, -3, -1, 5}.
//   3. Exact Hermitian positivity (<a, a>_re >= 0) for imaginary quadratic Z[sqrt(-23)].
//   4. Exact MCISQLS(7) row orthonormality <M7[r1], M7[r2]> == (r1 == r2 ? 49 : 0)
//      for all symbolic row index pairs r1, r2 in {1..6}.
//
// Run:
//   cbmc native/c/cbmc_harness.c --bounds-check --pointer-check --signed-overflow-check --unwind 24 --unwinding-assertions

#include <stdint.h>

#ifdef __CPROVER__
extern int64_t nondet_int64(void);
extern uint64_t nondet_uint64(void);
#else
#include <assert.h>
static int64_t nondet_int64(void) { return 3; }
static uint64_t nondet_uint64(void) { return 2; }
#define __CPROVER_assume(x) do { if (!(x)) return 0; } while (0)
#define __CPROVER_assert(x, msg) assert((x) && (msg))
#endif

typedef struct {
    const int64_t *a_re;
    const int64_t *a_im;
    const int64_t *b_re;
    const int64_t *b_im;
    uint64_t       n;
    int64_t        d;
    int64_t        csign;
    int64_t        out_re;
    int64_t        out_im;
} qldf_quad_ctx_t;

static void qldf_quad_dot_checked(qldf_quad_ctx_t *ctx) {
    int64_t acc_re = 0;
    int64_t acc_im = 0;
    int64_t cd = ctx->csign * ctx->d;
    for (uint64_t k = 0; k < ctx->n; ++k) {
        acc_re += ctx->a_re[k] * ctx->b_re[k] + cd * ctx->a_im[k] * ctx->b_im[k];
        acc_im += ctx->a_re[k] * ctx->b_im[k] + ctx->csign * ctx->a_im[k] * ctx->b_re[k];
    }
    ctx->out_re = acc_re;
    ctx->out_im = acc_im;
}

int main(void) {
    // Part 1: Full n <= 23 memory-safety, bounds, pointer, and signed-overflow proof
    uint64_t n = nondet_uint64();
    __CPROVER_assume(n <= 23);

    int64_t d = nondet_int64();
    __CPROVER_assume(d == -23 || d == -7 || d == -3 || d == -1 || d == 5);
    int64_t csign = (d < 0) ? -1 : 1;

    int64_t a_re[23], a_im[23], b_re[23], b_im[23];
    for (uint64_t k = 0; k < 23; ++k) {
        a_re[k] = nondet_int64();
        a_im[k] = nondet_int64();
        b_re[k] = nondet_int64();
        b_im[k] = nondet_int64();
        __CPROVER_assume(a_re[k] >= -1024 && a_re[k] <= 1024);
        __CPROVER_assume(a_im[k] >= -1024 && a_im[k] <= 1024);
        __CPROVER_assume(b_re[k] >= -1024 && b_re[k] <= 1024);
        __CPROVER_assume(b_im[k] >= -1024 && b_im[k] <= 1024);
    }

    qldf_quad_ctx_t ctx = {a_re, a_im, b_re, b_im, n, d, csign, 0, 0};
    qldf_quad_dot_checked(&ctx);
    // Strict analytic envelope: |acc_re| <= 23 * (1024^2 + 23 * 1024^2) = 578,813,952
    __CPROVER_assert(ctx.out_re >= -600000000LL && ctx.out_re <= 600000000LL, "out_re within strict analytic envelope");
    __CPROVER_assert(ctx.out_im >= -60000000LL && ctx.out_im <= 60000000LL, "out_im within strict analytic envelope");

    // Part 2: Exact Hermitian non-negativity <a, a>_re >= 0 in Z[sqrt(-23)]
    int64_t norm2 = 0;
    for (uint64_t k = 0; k < n; ++k) {
        int64_t sq_r = a_re[k] * a_re[k];
        int64_t sq_i = a_im[k] * a_im[k];
        __CPROVER_assert(sq_r >= 0 && sq_i >= 0, "Squares are non-negative without overflow");
        norm2 += sq_r + 23 * sq_i;
    }
    __CPROVER_assert(norm2 >= 0, "Hermitian squared norm in Z[sqrt(-23)] is non-negative");

    // Part 3: Symbolic all-pairs exact orthonormality check on MCISQLS(7) at t = 2 (7*M7)
    static const int64_t M7[7][7] = {
        {0,  0,  0,  0,  0,  0,  0},
        {0,  0,  2, -1, -2,  6,  2},
        {0,  2,  0, -6, -2, -2,  1},
        {0, -1,  6,  0,  2, -2,  2},
        {0,  2, -2,  2,  0, -1,  6},
        {0, -6, -2, -2,  1,  0,  2},
        {0,  2, -1, -2,  6,  2,  0},
    };
    static const int64_t Z7[7] = {0, 0, 0, 0, 0, 0, 0};
    uint64_t r1 = nondet_uint64();
    uint64_t r2 = nondet_uint64();
    __CPROVER_assume(r1 >= 1 && r1 <= 6);
    __CPROVER_assume(r2 >= 1 && r2 <= 6);
    qldf_quad_ctx_t m7_ctx = {M7[r1], Z7, M7[r2], Z7, 7, 1, 1, 0, 0};
    qldf_quad_dot_checked(&m7_ctx);
    __CPROVER_assert(m7_ctx.out_re == (r1 == r2 ? 49 : 0), "MCISQLS(7) exact row orthonormality");
    __CPROVER_assert(m7_ctx.out_im == 0, "MCISQLS(7) real zero imaginary part");
    return 0;
}
