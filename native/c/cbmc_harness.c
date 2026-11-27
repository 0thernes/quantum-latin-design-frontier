// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
//
// CBMC Bounded Model Checking harness for the exact C11 quadratic-field kernel
// (Build Standard v1.2.0 B25).
//
// Proves absence of signed integer overflow, absence of out-of-bounds memory access,
// exact Hermitian conjugate symmetry <u, v> = star(<v, u>), and Hermitian positivity
// (<u, u>_im == 0, <u, u>_re >= 0) across all bounded vectors (n <= 2, entries in
// [-15, 15] covering every cleared-denominator coefficient of B_23, B_7, P_7, M_7, M_8, M_9)
// for both imaginary quadratic Z[sqrt(-23)] and real quadratic Z[sqrt(5)].
//
// Run:
//   cbmc native/c/cbmc_harness.c --bounds-check --pointer-check --signed-overflow-check --unwind 3 --unwinding-assertions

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
    const int16_t *a_re;
    const int16_t *a_im;
    const int16_t *b_re;
    const int16_t *b_im;
    uint32_t       n;
    int32_t        d;
    int32_t        csign;
    int64_t        out_re;
    int64_t        out_im;
} qldf_quad_ctx_t;

static void qldf_quad_dot_checked(qldf_quad_ctx_t *ctx) {
    int64_t acc_re = 0;
    int64_t acc_im = 0;
    int32_t cd = ctx->csign * ctx->d;
    for (uint32_t k = 0; k < ctx->n; ++k) {
        int32_t p_rr = (int32_t)ctx->a_re[k] * (int32_t)ctx->b_re[k];
        int32_t p_ii = (int32_t)ctx->a_im[k] * (int32_t)ctx->b_im[k];
        int32_t p_ri = (int32_t)ctx->a_re[k] * (int32_t)ctx->b_im[k];
        int32_t p_ir = (int32_t)ctx->a_im[k] * (int32_t)ctx->b_re[k];
        acc_re += (int64_t)p_rr + (int64_t)cd * (int64_t)p_ii;
        acc_im += (int64_t)p_ri + (int64_t)ctx->csign * (int64_t)p_ir;
    }
    ctx->out_re = acc_re;
    ctx->out_im = acc_im;
}

static int verify_disc(int32_t d, int32_t csign) {
    uint32_t n = nondet_uint32();
    __CPROVER_assume(n <= 2);

    int16_t a_re[2], a_im[2], b_re[2], b_im[2];
    for (uint32_t k = 0; k < 2; ++k) {
        int8_t x0 = nondet_int8(), x1 = nondet_int8(), y0 = nondet_int8(), y1 = nondet_int8();
        __CPROVER_assume(x0 >= -15 && x0 <= 15);
        __CPROVER_assume(x1 >= -15 && x1 <= 15);
        __CPROVER_assume(y0 >= -15 && y0 <= 15);
        __CPROVER_assume(y1 >= -15 && y1 <= 15);
        a_re[k] = (int16_t)x0;
        a_im[k] = (int16_t)x1;
        b_re[k] = (int16_t)y0;
        b_im[k] = (int16_t)y1;
    }

    qldf_quad_ctx_t fwd = {a_re, a_im, b_re, b_im, n, d, csign, 0, 0};
    qldf_quad_ctx_t rev = {b_re, b_im, a_re, a_im, n, d, csign, 0, 0};
    qldf_quad_dot_checked(&fwd);
    qldf_quad_dot_checked(&rev);

    // Property 1: Exact Hermitian/star symmetry <a, b> = star(<b, a>)
    __CPROVER_assert(fwd.out_re == rev.out_re, "Real part of <a,b> must match <b,a>");
    __CPROVER_assert(fwd.out_im == (int64_t)csign * rev.out_im, "Imag/sqrt part must satisfy star symmetry");

    // Property 2: Self inner product has zero imaginary part and non-negative norm for Hermitian fields
    if (csign == -1) {
        qldf_quad_ctx_t self = {a_re, a_im, a_re, a_im, n, d, csign, 0, 0};
        qldf_quad_dot_checked(&self);
        __CPROVER_assert(self.out_im == 0, "Imaginary part of <a,a> must vanish for Hermitian fields");
        __CPROVER_assert(self.out_re >= 0, "Hermitian norm squared <a,a> must be non-negative");
    }
    return 0;
}

int main(void) {
    verify_disc(-23, -1); // B_23 imaginary quadratic field Z[sqrt(-23)]
    verify_disc(5, 1);    // MCISQLS(9) real quadratic field Z[sqrt(5)]
    return 0;
}
