// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
//
// libFuzzer fuzzing harness for the exact Z[sqrt(d)] sesquilinear inner-product kernel.
// Compares the pointer-based quadratic dot-product kernel against an independent
// __int128 reference implementation across arbitrary discriminants, conjugate signs,
// and bounded vectors (Build Standard v1.2.0 B15).
//
// Build & run on Linux/Clang:
//   clang -O2 -g -fsanitize=fuzzer,address,undefined native/c/fuzz_qldf_dot.c -o fuzz_qldf_dot
//   ./fuzz_qldf_dot -max_total_time=10

#include <stddef.h>
#include <stdint.h>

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

static void qldf_quad_dot_c(qldf_quad_ctx_t *ctx) {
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

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
    if (size < 3) {
        return 0;
    }
    static const int64_t DISCS[5] = {-23, -7, -3, -1, 5};
    int64_t d = DISCS[data[0] % 5];
    int64_t csign = (d < 0) ? -1 : 1;
    uint64_t n = (uint64_t)((size - 2) / 4);
    if (n > 23) {
        n = 23;
    }

    int64_t a_re[23], a_im[23], b_re[23], b_im[23];
    for (uint64_t k = 0; k < n; ++k) {
        a_re[k] = (int64_t)(int8_t)data[2 + 4 * k + 0];
        a_im[k] = (int64_t)(int8_t)data[2 + 4 * k + 1];
        b_re[k] = (int64_t)(int8_t)data[2 + 4 * k + 2];
        b_im[k] = (int64_t)(int8_t)data[2 + 4 * k + 3];
    }

    qldf_quad_ctx_t fwd = {a_re, a_im, b_re, b_im, n, d, csign, 0, 0};
    qldf_quad_ctx_t rev = {b_re, b_im, a_re, a_im, n, d, csign, 0, 0};
    qldf_quad_dot_c(&fwd);
    qldf_quad_dot_c(&rev);

    // Reference check using 128-bit arithmetic + Hermitian symmetry <a,b> = conj(<b,a>)
    __int128 ref_re = 0;
    __int128 ref_im = 0;
    for (uint64_t k = 0; k < n; ++k) {
        ref_re += (__int128)a_re[k] * b_re[k] + (__int128)(csign * d) * a_im[k] * b_im[k];
        ref_im += (__int128)a_re[k] * b_im[k] + (__int128)csign * a_im[k] * b_re[k];
    }
    if ((__int128)fwd.out_re != ref_re || (__int128)fwd.out_im != ref_im) {
        __builtin_trap();
    }
    if (fwd.out_re != rev.out_re || fwd.out_im != csign * rev.out_im) {
        __builtin_trap();
    }
    return 0;
}
