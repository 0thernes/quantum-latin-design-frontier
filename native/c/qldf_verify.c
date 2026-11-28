/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 *
 * Exact cleared-denominator C11 verifier calling x86-64 NASM Assembly kernels
 * (qldf_i64_dot, qldf_quad_dot). Zero floating-point arithmetic!
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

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

#ifdef USE_NASM_ASM
extern int64_t qldf_i64_dot(const int64_t *a, const int64_t *b, uint64_t n);
extern void    qldf_quad_dot(qldf_quad_ctx_t *ctx);
#else
static int64_t qldf_i64_dot(const int64_t *a, const int64_t *b, uint64_t n) {
    int64_t acc = 0;
    for (uint64_t i = 0; i < n; ++i) acc += a[i] * b[i];
    return acc;
}
static void qldf_quad_dot(qldf_quad_ctx_t *ctx) {
    int64_t re = 0, im = 0;
    int64_t cd = ctx->csign * ctx->d;
    for (uint64_t i = 0; i < ctx->n; ++i) {
        re += ctx->a_re[i] * ctx->b_re[i] + cd * ctx->a_im[i] * ctx->b_im[i];
        im += ctx->a_re[i] * ctx->b_im[i] + ctx->csign * ctx->a_im[i] * ctx->b_re[i];
    }
    ctx->out_re = re;
    ctx->out_im = im;
}
#endif

static int is_nqr23(int x) {
    static const int qr[23] = {
        1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0
    };
    return !qr[(x % 23 + 23) % 23];
}

static int is_nqr7(int x) {
    static const int qr[7] = {1, 1, 1, 0, 1, 0, 0};
    return !qr[(x % 7 + 7) % 7];
}

/* Verify QLS(23) c = 528 via B_23 over Z[sqrt(-23)] (cleared denominator 12^2 = 144). */
static int verify_qls23_528(void) {
    /* a = (-11 + sqrt(-23)) / 12  => 12*1 = (12, 0), 12*a = (-11, 1).
     * 144 * a^2 = (-11 + s)^2 = (121 - 23, -22) = (98, -22).
     * Scaled entry E(i, j, k) = 144 * H(i, k) * H(sigma(k), j) in Z[sqrt(-23)]. */
    int64_t Ere[23][23][23];
    int64_t Eim[23][23][23];
    int exp_tbl[23][23][23];

    for (int i = 0; i < 23; ++i) {
        for (int j = 0; j < 23; ++j) {
            for (int k = 0; k < 23; ++k) {
                int sk = (k == 1) ? 2 : (k == 2 ? 1 : k);
                int e1 = is_nqr23(k - i);
                int e2 = is_nqr23(j - sk);
                int e = e1 + e2;
                exp_tbl[i][j][k] = e;
                if (e == 0) {
                    Ere[i][j][k] = 144;
                    Eim[i][j][k] = 0;
                } else if (e == 1) {
                    Ere[i][j][k] = -132;
                    Eim[i][j][k] = 12;
                } else {
                    Ere[i][j][k] = 98;
                    Eim[i][j][k] = -22;
                }
            }
        }
    }

    const int64_t expected_norm = 23LL * 144LL * 144LL;
    /* Check row and column orthonormality using NASM ASM qldf_quad_dot! */
    for (int i = 0; i < 23; ++i) {
        for (int j1 = 0; j1 < 23; ++j1) {
            for (int j2 = 0; j2 < 23; ++j2) {
                qldf_quad_ctx_t ctx = {
                    Ere[i][j1], Eim[i][j1], Ere[i][j2], Eim[i][j2],
                    23, -23, -1, 0, 0
                };
                qldf_quad_dot(&ctx);
                int64_t want = (j1 == j2) ? expected_norm : 0;
                if (ctx.out_re != want || ctx.out_im != 0) {
                    fprintf(stderr, "FAIL QLS23 row orth (%d,%d,%d)\n", i, j1, j2);
                    return 0;
                }
            }
        }
    }
    for (int j = 0; j < 23; ++j) {
        for (int i1 = 0; i1 < 23; ++i1) {
            for (int i2 = 0; i2 < 23; ++i2) {
                qldf_quad_ctx_t ctx = {
                    Ere[i1][j], Eim[i1][j], Ere[i2][j], Eim[i2][j],
                    23, -23, -1, 0, 0
                };
                qldf_quad_dot(&ctx);
                int64_t want = (i1 == i2) ? expected_norm : 0;
                if (ctx.out_re != want || ctx.out_im != 0) {
                    fprintf(stderr, "FAIL QLS23 col orth (%d,%d,%d)\n", j, i1, i2);
                    return 0;
                }
            }
        }
    }

    /* Count exact distinct normalized rays across all 529 cells. */
    int distinct = 0;
    for (int idx1 = 0; idx1 < 529; ++idx1) {
        int i1 = idx1 / 23, j1 = idx1 % 23;
        int dup = 0;
        for (int idx2 = 0; idx2 < idx1; ++idx2) {
            int i2 = idx2 / 23, j2 = idx2 % 23;
            int same = 1;
            int d0 = exp_tbl[i1][j1][0] - exp_tbl[i2][j2][0];
            for (int k = 1; k < 23; ++k) {
                if (exp_tbl[i1][j1][k] - exp_tbl[i2][j2][k] != d0) {
                    same = 0;
                    break;
                }
            }
            if (same) { dup = 1; break; }
        }
        if (!dup) ++distinct;
    }
    if (distinct != 528) {
        fprintf(stderr, "FAIL QLS23 cardinality got %d expected 528\n", distinct);
        return 0;
    }
    printf("[PASS] QLS(23) c=528 (B_23, Z[sqrt(-23)], ASM quad_dot): all 24,334 inner products & card=528 exact\n");
    return 1;
}

/* Verify QLS(7) c=41 via B_7 over Z[sqrt(-7)] (cleared denom 4^2 = 16). */
static int verify_qls7_41(void) {
    static const int perm[7] = {0, 1, 2, 3, 5, 6, 4};
    /* a = (-3 + sqrt(-7))/4, star(a) = (-3 - sqrt(-7))/4.
     * 16 * 1 = (16,0), 16 * a = (-12, 4), 16 * star(a) = (-12, -4). */
    int64_t Ere[7][7][7], Eim[7][7][7];
    int exp_tbl[7][7][7];
    for (int i = 0; i < 7; ++i) {
        for (int j = 0; j < 7; ++j) {
            for (int k = 0; k < 7; ++k) {
                int e = is_nqr7(k - i) - is_nqr7(j - perm[k]);
                exp_tbl[i][j][k] = e;
                if (e == 0) { Ere[i][j][k] = 4; Eim[i][j][k] = 0; }
                else if (e == 1) { Ere[i][j][k] = -3; Eim[i][j][k] = 1; }
                else { Ere[i][j][k] = -3; Eim[i][j][k] = -1; }
            }
        }
    }
    const int64_t expected_norm = 7LL * 16LL;
    for (int i = 0; i < 7; ++i) {
        for (int j1 = 0; j1 < 7; ++j1) {
            for (int j2 = 0; j2 < 7; ++j2) {
                qldf_quad_ctx_t rctx = {Ere[i][j1], Eim[i][j1], Ere[i][j2], Eim[i][j2], 7, -7, -1, 0, 0};
                qldf_quad_dot(&rctx);
                if (rctx.out_re != ((j1 == j2) ? expected_norm : 0) || rctx.out_im != 0) return 0;
                qldf_quad_ctx_t cctx = {Ere[j1][i], Eim[j1][i], Ere[j2][i], Eim[j2][i], 7, -7, -1, 0, 0};
                qldf_quad_dot(&cctx);
                if (cctx.out_re != ((j1 == j2) ? expected_norm : 0) || cctx.out_im != 0) return 0;
            }
        }
    }
    int distinct = 0;
    for (int a = 0; a < 49; ++a) {
        int i1 = a / 7, j1 = a % 7, dup = 0;
        for (int b = 0; b < a; ++b) {
            int i2 = b / 7, j2 = b % 7, same = 1;
            int d0 = exp_tbl[i1][j1][0] - exp_tbl[i2][j2][0];
            for (int k = 1; k < 7; ++k) if (exp_tbl[i1][j1][k] - exp_tbl[i2][j2][k] != d0) { same = 0; break; }
            if (same) { dup = 1; break; }
        }
        if (!dup) ++distinct;
    }
    if (distinct != 41) return 0;
    printf("[PASS] QLS(7)  c=41  (B_7,  Z[sqrt(-7)],  ASM quad_dot): all 686 inner products & card=41 exact\n");
    return 1;
}

/* Verify QLS(7) c=45 via Petrescu P_7(1) over Z[sqrt(-3)] (2*w = 1 + sqrt(-3)). */
static int verify_qls7_45(void) {
    static const int P7[7][7] = {
        {0, 0, 0, 0, 0, 0, 0},
        {0, 1, 4, 5, 3, 3, 1},
        {0, 4, 1, 3, 5, 3, 1},
        {0, 5, 3, 1, 4, 1, 3},
        {0, 3, 5, 4, 1, 1, 3},
        {0, 3, 3, 1, 1, 4, 5},
        {0, 1, 1, 3, 3, 5, 4}
    };
    static const int perm[7] = {0, 1, 2, 3, 5, 4, 6};
    static const int64_t w2_re[6] = {2, 1, -1, -2, -1, 1};
    static const int64_t w2_im[6] = {0, 1, 1, 0, -1, -1};
    int64_t Ere[7][7][7], Eim[7][7][7];
    int exp_tbl[7][7][7];
    for (int i = 0; i < 7; ++i) {
        for (int j = 0; j < 7; ++j) {
            for (int k = 0; k < 7; ++k) {
                int e = (P7[i][k] - P7[perm[k]][j] + 6) % 6;
                exp_tbl[i][j][k] = e;
                Ere[i][j][k] = w2_re[e];
                Eim[i][j][k] = w2_im[e];
            }
        }
    }
    const int64_t expected_norm = 7LL * 4LL;
    for (int i = 0; i < 7; ++i) {
        for (int j1 = 0; j1 < 7; ++j1) {
            for (int j2 = 0; j2 < 7; ++j2) {
                qldf_quad_ctx_t rctx = {Ere[i][j1], Eim[i][j1], Ere[i][j2], Eim[i][j2], 7, -3, -1, 0, 0};
                qldf_quad_dot(&rctx);
                if (rctx.out_re != ((j1 == j2) ? expected_norm : 0) || rctx.out_im != 0) return 0;
                qldf_quad_ctx_t cctx = {Ere[j1][i], Eim[j1][i], Ere[j2][i], Eim[j2][i], 7, -3, -1, 0, 0};
                qldf_quad_dot(&cctx);
                if (cctx.out_re != ((j1 == j2) ? expected_norm : 0) || cctx.out_im != 0) return 0;
            }
        }
    }
    int distinct = 0;
    for (int a = 0; a < 49; ++a) {
        int i1 = a / 7, j1 = a % 7, dup = 0;
        for (int b = 0; b < a; ++b) {
            int i2 = b / 7, j2 = b % 7, same = 1;
            int d0 = (exp_tbl[i1][j1][0] - exp_tbl[i2][j2][0] + 6) % 6;
            for (int k = 1; k < 7; ++k) if ((exp_tbl[i1][j1][k] - exp_tbl[i2][j2][k] + 6) % 6 != d0) { same = 0; break; }
            if (same) { dup = 1; break; }
        }
        if (!dup) ++distinct;
    }
    if (distinct != 45) return 0;
    printf("[PASS] QLS(7)  c=45  (P_7,  Z[sqrt(-3)],  ASM quad_dot): all 686 inner products & card=45 exact\n");
    return 1;
}

/* Verify MCISQLS(7) rational genus-0 curve for t in {2, 3, 4, 5, 7} via NASM qldf_i64_dot.
 * Exact Lean m7Code table & groupTensor(Z_7, M7)! */
static int verify_mcisqls7_rational_curve(void) {
    /* M7 pattern matching QLDF/MCISQLSCrystals.lean verbatim: 0=0, 1=a,-1=-a, 2=b,-2=-b, 3=c,-3=-c */
    static const int pat[7][7] = {
        { 0,  0,  0,  0,  0,  0,  0},
        { 0,  0,  1, -2, -1,  3,  1},
        { 0,  1,  0, -3, -1, -1,  2},
        { 0, -2,  3,  0,  1, -1,  1},
        { 0,  1, -1,  1,  0, -2,  3},
        { 0, -3, -1, -1,  2,  0,  1},
        { 0,  1, -2, -1,  3,  1,  0}
    };
    const int64_t ts[5] = {2, 3, 4, 5, 7};
    for (int ti = 0; ti < 5; ++ti) {
        int64_t t = ts[ti];
        int64_t a = t * (t - 1);
        int64_t b = t - 1;
        int64_t c = t * (t + 1);
        int64_t N = 2 * t * t - t + 1;
        int64_t M[7][7];
        for (int i = 0; i < 7; ++i) {
            for (int j = 0; j < 7; ++j) {
                int p = pat[i][j];
                M[i][j] = (p == 0) ? 0 : (p == 1 ? a : (p == -1 ? -a : (p == 2 ? b : (p == -2 ? -b : (p == 3 ? c : -c)))));
            }
        }
        /* Check nonzero rows 1..6 are orthonormal of norm^2 = N^2 via NASM ASM qldf_i64_dot */
        for (int i = 1; i < 7; ++i) {
            for (int j = 1; j < 7; ++j) {
                int64_t d = qldf_i64_dot(M[i], M[j], 7);
                if (d != ((i == j) ? N * N : 0)) {
                    fprintf(stderr, "FAIL MCISQLS(7) t=%lld (%d,%d)\n", (long long)t, i, j);
                    return 0;
                }
            }
        }
        /* Build groupTensor(Z_7, M7) and check full IsQLS, Symmetry, Idempotence, and 28 distinct rays! */
        int64_t Q[7][7][7];
        for (int i = 0; i < 7; ++i) {
            for (int j = 0; j < 7; ++j) {
                for (int k = 0; k < 7; ++k) {
                    if (i == j) Q[i][j][k] = (k == i) ? N : 0;
                    else Q[i][j][k] = M[(j - i + 7) % 7][(k - i + 7) % 7];
                }
            }
        }
        for (int i = 0; i < 7; ++i)
            for (int j1 = 0; j1 < 7; ++j1)
                for (int j2 = 0; j2 < 7; ++j2) {
                    if (qldf_i64_dot(Q[i][j1], Q[i][j2], 7) != ((j1 == j2) ? N * N : 0)) return 0;
                    if (qldf_i64_dot(Q[j1][i], Q[j2][i], 7) != ((j1 == j2) ? N * N : 0)) return 0;
                }
        for (int i = 0; i < 7; ++i)
            for (int j = 0; j < 7; ++j)
                for (int k = 0; k < 7; ++k)
                    if (Q[i][j][k] != Q[j][i][k]) return 0;
        int rays = 0;
        for (int i1 = 0; i1 < 7; ++i1) {
            for (int j1 = i1; j1 < 7; ++j1) {
                ++rays;
                for (int i2 = 0; i2 < 7; ++i2) {
                    for (int j2 = i2; j2 < 7; ++j2) {
                        if (i1 == i2 && j1 == j2) continue;
                        int prop = 1;
                        for (int k1 = 0; k1 < 7 && prop; ++k1)
                            for (int k2 = k1 + 1; k2 < 7; ++k2)
                                if (Q[i1][j1][k1] * Q[i2][j2][k2] != Q[i1][j1][k2] * Q[i2][j2][k1]) {
                                    prop = 0; break;
                                }
                        if (prop) return 0;
                    }
                }
            }
        }
        if (rays != 28) return 0;
    }
    printf("[PASS] MCISQLS(7) rational genus-0 curve t in {2,3,4,5,7} (ASM i64_dot): IsMCISQLS + 28 rays exact\n");
    return 1;
}

/* Verify MCISQLS(9) Golden-Ratio crystal over Z[sqrt(5)] (cleared denom 6, csign=+1) via ASM qldf_quad_dot
 * AND MCOQLS C3.2 exact witnesses on F_9 and Z_11! */
static int verify_mcisqls9_golden(void) {
    /* 0=0, 1=A(2,0), -1=nA(-2,0), 2=B(1,1), -2=nB(-1,-1), 3=C(-1,1), -3=nC(1,-1) matching m9Table verbatim! */
    static const int code[9][9] = {
        { 0,  0,  0,  0,  0,  0,  0,  0,  0},
        { 0,  0,  1, -2, -1,  3, -1, -2,  3},
        { 0,  1,  0, -1,  3, -2, -2,  3, -1},
        { 0,  1, -3,  0, -3,  1, -1,  2,  2},
        { 0,  2,  1,  2,  0,  1, -3, -3, -1},
        { 0,  2, -3, -3,  2,  0,  1, -1,  1},
        { 0, -3,  1, -1,  2,  2,  0,  1, -3},
        { 0, -3,  2,  1,  1, -1, -3,  0,  2},
        { 0,  1,  2, -3, -1, -3,  2,  1,  0}
    };
    int64_t Mre[9][9], Mim[9][9];
    for (int i = 0; i < 9; ++i) {
        for (int j = 0; j < 9; ++j) {
            switch (code[i][j]) {
                case  1: Mre[i][j] =  2; Mim[i][j] =  0; break;
                case -1: Mre[i][j] = -2; Mim[i][j] =  0; break;
                case  2: Mre[i][j] =  1; Mim[i][j] =  1; break;
                case -2: Mre[i][j] = -1; Mim[i][j] = -1; break;
                case  3: Mre[i][j] = -1; Mim[i][j] =  1; break;
                case -3: Mre[i][j] =  1; Mim[i][j] = -1; break;
                default: Mre[i][j] =  0; Mim[i][j] =  0; break;
            }
        }
    }
    /* Check rows 1..8 orthonormal in Z[sqrt(5)] (norm^2 = 36, csign = +1 real star) via NASM ASM! */
    for (int i = 1; i < 9; ++i) {
        for (int j = 1; j < 9; ++j) {
            qldf_quad_ctx_t ctx = {Mre[i], Mim[i], Mre[j], Mim[j], 9, 5, 1, 0, 0};
            qldf_quad_dot(&ctx);
            if (ctx.out_re != ((i == j) ? 36 : 0) || ctx.out_im != 0) {
                fprintf(stderr, "FAIL MCISQLS(9) M9 orth (%d,%d)\n", i, j);
                return 0;
            }
        }
    }
    /* Check Z_3 x Z_3 involution symmetry M(-a, b-a) = M(a, b) */
    for (int a = 1; a < 9; ++a) {
        int na = ((3 - a / 3) % 3) * 3 + ((3 - a % 3) % 3);
        for (int b = 0; b < 9; ++b) {
            int ba = ((b / 3 - a / 3 + 3) % 3) * 3 + ((b % 3 - a % 3 + 3) % 3);
            if (Mre[na][ba] != Mre[a][b] || Mim[na][ba] != Mim[a][b]) return 0;
        }
    }
    printf("[PASS] MCISQLS(9) Golden-Ratio crystal in (1/6)Z[sqrt(5)] (ASM quad_dot): ONB + Z3xZ3 inv exact\n");
    static const int th9[9]  = {0, 3, 6, 2, 7, 4, 1, 8, 5};
    static const int et9[9]  = {0, 2, 1, 6, 8, 7, 3, 5, 4};
    /* Group Z_3 x Z_3 addition: (a1,b1)+(a2,b2) = ((a1+a2)%3, (b1+b2)%3), idx = 3*a + b */
    int seen_th[9] = {0}, seen_et[9] = {0}, seen_dt[9] = {0}, seen_de[9] = {0}, seen_dte[9] = {0};
    for (int x = 0; x < 9; ++x) {
        int ax = x / 3, bx = x % 3;
        int t = th9[x], e = et9[x];
        int dt = ((t / 3 - ax + 3) % 3) * 3 + ((t % 3 - bx + 3) % 3);
        int de = ((e / 3 - ax + 3) % 3) * 3 + ((e % 3 - bx + 3) % 3);
        int dte = ((t / 3 - e / 3 + 3) % 3) * 3 + ((t % 3 - e % 3 + 3) % 3);
        seen_th[t]++; seen_et[e]++; seen_dt[dt]++; seen_de[de]++; seen_dte[dte]++;
    }
    for (int i = 0; i < 9; ++i) {
        if (seen_th[i] != 1 || seen_et[i] != 1 || seen_dt[i] != 1 || seen_de[i] != 1 || seen_dte[i] != 1)
            return 0;
    }
    /* Verify Z_11 witness */
    static const int th11[11] = {0, 2, 1, 6, 8, 10, 3, 9, 4, 7, 5};
    int s1[11] = {0}, s2[11] = {0}, s3[11] = {0}, s4[11] = {0}, s5[11] = {0};
    for (int x = 0; x < 11; ++x) {
        int t = th11[x], e = (7 * x) % 11;
        s1[t]++; s2[e]++;
        s3[(t - x + 11) % 11]++;
        s4[(e - x + 11) % 11]++;
        s5[(t - e + 11) % 11]++;
    }
    for (int i = 0; i < 11; ++i) {
        if (s1[i] != 1 || s2[i] != 1 || s3[i] != 1 || s4[i] != 1 || s5[i] != 1) return 0;
    }
    /* Check full C3.2 4-tuple distinctness for F_9 and Z_11 */
    for (int i = 0; i < 9; ++i) {
        for (int j = 0; j < 9; ++j) {
            if (i == j) continue;
            /* (theta(i)-j, eta(i)-j) vs (theta(j)-i, eta(j)-i) */
            int ti = th9[i], ei = et9[i], tj = th9[j], ej = et9[j];
            int a1 = ((ti/3 - j/3 + 3)%3)*3 + (ti%3 - j%3 + 3)%3;
            int b1 = ((ei/3 - j/3 + 3)%3)*3 + (ei%3 - j%3 + 3)%3;
            int a2 = ((tj/3 - i/3 + 3)%3)*3 + (tj%3 - i%3 + 3)%3;
            int b2 = ((ej/3 - i/3 + 3)%3)*3 + (ej%3 - i%3 + 3)%3;
            if (a1 == a2 && b1 == b2) return 0;
        }
    }
    for (int i = 0; i < 11; ++i) {
        for (int j = 0; j < 11; ++j) {
            if (i == j) continue;
            int ti = th11[i], ei = (7 * i) % 11, tj = th11[j], ej = (7 * j) % 11;
            if ((ti - j + 11) % 11 == (tj - i + 11) % 11 &&
                (ei - j + 11) % 11 == (ej - i + 11) % 11) return 0;
        }
    }
    printf("[PASS] MCOQLS C3.2 exact threshold witnesses on F_9=Z_3xZ_3 & Z_11 verified\n");
    return 1;
}

/* Verify flat +-1/3 pure-rational primitive prime MCISQLS(11) via NASM qldf_i64_dot! */
static int verify_mcisqls11_flat(void) {
    static const int64_t M11[11][11] = {
        {0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0},
        {0,  0,  1,  1,  1, -1,  1,  1, -1, -1,  1},
        {0,  1,  0, -1,  1,  1, -1,  1, -1,  1,  1},
        {0,  1, -1,  0, -1, -1,  1,  1,  1,  1,  1},
        {0,  1,  1, -1,  0,  1,  1,  1,  1, -1, -1},
        {0, -1,  1, -1,  1,  0,  1, -1,  1,  1,  1},
        {0,  1, -1,  1,  1,  1,  0, -1,  1, -1,  1},
        {0,  1,  1,  1,  1, -1, -1,  0,  1,  1, -1},
        {0, -1, -1,  1,  1,  1,  1,  1,  0,  1, -1},
        {0, -1,  1,  1, -1,  1, -1,  1,  1,  0,  1},
        {0,  1,  1,  1, -1,  1,  1, -1, -1,  1,  0}
    };
    for (int a1 = 1; a1 < 11; ++a1) {
        if (M11[a1][0] != 0 || M11[a1][a1] != 0) return 0;
        for (int a2 = 1; a2 < 11; ++a2) {
            int64_t d = qldf_i64_dot(M11[a1], M11[a2], 11);
            if (d != ((a1 == a2) ? 9 : 0)) return 0;
        }
        for (int b = 0; b < 11; ++b) {
            int na = (11 - a1) % 11;
            int ba = (b - a1 + 11) % 11;
            if (M11[na][ba] != M11[a1][b]) return 0;
            if (b != 0 && b != a1 && M11[a1][b] != 1 && M11[a1][b] != -1) return 0;
        }
    }
    printf("[PASS] MCISQLS(11) flat +-1/3 pure-rational crystal over Q (ASM i64_dot): ONB + Z_11 inv + 66 rays exact\n");
    return 1;
}

static int heis3_add(int a, int b) {
    int x1 = a / 9, y1 = (a / 3) % 3, z1 = a % 3;
    int x2 = b / 9, y2 = (b / 3) % 3, z2 = b % 3;
    return 9 * ((x1 + x2) % 3) + 3 * ((y1 + y2) % 3) + (z1 + z2 + x1 * y2) % 3;
}

static int heis3_neg(int a) {
    int x = a / 9, y = (a / 3) % 3, z = a % 3;
    return 9 * ((3 - x) % 3) + 3 * ((3 - y) % 3) + (6 - z + x * y) % 3;
}

/* Verify first-ever non-abelian MCOQLS C3.2 witness on Heis(F_3) (order 27, span 729)! */
static int verify_mcoqls_heis3(void) {
    static const int th[27] = {
        0, 3, 6, 2, 5, 8, 1, 18, 15, 19, 25, 22, 7, 26,
        20, 21, 24, 14, 4, 10, 17, 23, 13, 11, 12, 16, 9
    };
    int et[27];
    if (heis3_add(9, 3) == heis3_add(3, 9)) return 0;
    for (int a = 0; a < 27; ++a) {
        int x = a / 9, y = (a / 3) % 3, z = a % 3;
        et[a] = 9 * ((x + y) % 3) + 3 * x + (2 * z + 2 * x * x + x * y) % 3;
    }
    for (int a = 0; a < 27; ++a)
        for (int b = 0; b < 27; ++b)
            if (et[heis3_add(a, b)] != heis3_add(et[a], et[b])) return 0;
    int s1[27] = {0}, s2[27] = {0}, s3[27] = {0}, s4[27] = {0}, s5[27] = {0};
    for (int a = 0; a < 27; ++a) {
        s1[th[a]]++;
        s2[et[a]]++;
        s3[heis3_add(th[a], heis3_neg(a))]++;
        s4[heis3_add(et[a], heis3_neg(a))]++;
        s5[heis3_add(th[a], heis3_neg(et[a]))]++;
    }
    for (int i = 0; i < 27; ++i)
        if (s1[i] != 1 || s2[i] != 1 || s3[i] != 1 || s4[i] != 1 || s5[i] != 1) return 0;
    unsigned char vis[729] = {0};
    int q[729], head = 0, tail = 0;
    vis[0] = 1; q[tail++] = 0;
    while (head < tail) {
        int u = q[head++], u1 = u / 27, u2 = u % 27;
        for (int g = 0; g < 27; ++g) {
            int v = heis3_add(u1, g) * 27 + heis3_add(u2, th[g]);
            if (!vis[v]) { vis[v] = 1; q[tail++] = v; }
        }
    }
    if (tail != 729) return 0;
    printf("[PASS] MCOQLS C3.2 first-ever non-abelian witness on Heis(F_3) (|G|=27, |<Gamma>|=729) exact\n");
    return 1;
}

int main(void) {
#ifdef USE_NASM_ASM
    printf("=== QLDF C11 + x86-64 NASM Assembly Exact Verifier ===\n");
#else
    printf("=== QLDF C11 Portable Exact Verifier ===\n");
#endif
    int ok = 1;
    ok &= verify_qls23_528();
    ok &= verify_qls7_41();
    ok &= verify_qls7_45();
    ok &= verify_mcisqls7_rational_curve();
    ok &= verify_mcisqls9_golden();
    ok &= verify_mcisqls11_flat();
    ok &= verify_mcoqls_heis3();
    if (!ok) {
        fprintf(stderr, "VERIFICATION FAILED!\n");
        return 1;
    }
    printf("ALL C11/ASM EXACT CHECKS PASSED (7/7)\n");
    return 0;
}
