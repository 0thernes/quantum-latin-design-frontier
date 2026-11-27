// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
//
// CBMC Bounded Model Checking harness for the exact C11 quadratic-field kernel
// (Build Standard v1.2.0 B25).
//
// Proves absence of signed integer overflow, absence of out-of-bounds access,
// and exact Hermitian conjugate symmetry <u, v> = star(<v, u>) over all bounded
// Z[sqrt(d)] vectors of length n <= 3 with int8_t coordinates promoted to int64_t.
//
// Run:
//   cbmc native/c/cbmc_harness.c --bounds-check --pointer-check --signed-overflow-check --unwind 4 --unwinding-assertions

#include <stdint.h>

#ifdef __CPROVER__
extern int8_t nondet_int8(void);
extern uint64_t nondet_uint64(void);
#else
#include <assert.h>
static int8_t nondet_int8(void) { return 3; }
static uint64_t nondet_uint64(void) { return 3; }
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
    uint64_t n = nondet_uint64();
    __CPROVER_assume(n <= 3);

    int8_t d_sel = nondet_int8();
    __CPROVER_assume(d_sel == -23 || d_sel == -7 || d_sel == -3 || d_sel == -1 || d_sel == 5);
    int64_t d = (int64_t)d_sel;
    int64_t csign = (d < 0) ? -1 : 1;

    int64_t a_re[3], a_im[3], b_re[3], b_im[3];
    for (uint64_t k = 0; k < 3; ++k) {
        a_re[k] = (int64_t)nondet_int8();
        a_im[k] = (int64_t)nondet_int8();
        b_re[k] = (int64_t)nondet_int8();
        b_im[k] = (int64_t)nondet_int8();
    }

    qldf_quad_ctx_t fwd = {a_re, a_im, b_re, b_im, n, d, csign, 0, 0};
    qldf_quad_ctx_t rev = {b_re, b_im, a_re, a_im, n, d, csign, 0, 0};
    qldf_quad_dot_checked(&fwd);
    qldf_quad_dot_checked(&rev);

    // Property 1: Hermitian conjugate symmetry <a, b> = star(<b, a>)
    __CPROVER_assert(fwd.out_re == rev.out_re, "Real part of <a,b> must match <b,a>");
    __CPROVER_assert(fwd.out_im == csign * rev.out_im, "Imag/sqrt part must satisfy star symmetry");

    // Property 2: Self inner product has zero imaginary part and non-negative norm for Hermitian fields
    qldf_quad_ctx_t self = {a_re, a_im, a_re, a_im, n, d, csign, 0, 0};
    qldf_quad_dot_checked(&self);
    if (csign == -1) {
        __CPROVER_assert(self.out_im == 0, "Imaginary part of <a,a> must vanish for Hermitian fields");
        __CPROVER_assert(self.out_re >= 0, "Hermitian norm squared <a,a> must be non-negative");
    }
    return 0;
}
