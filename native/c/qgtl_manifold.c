/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 *
 * QGTL-Aligned Fubini-Study Quantum Geometric Tensor & Geodesic Arc-Length Verifier
 * for our Genus-0 Rational MCISQLS(7) Manifold:
 *   a(t) = t(t-1) / (2t^2 - t + 1)
 *   b(t) = (t-1)  / (2t^2 - t + 1)
 *   c(t) = t(t+1) / (2t^2 - t + 1)
 *
 * Exact Quantum Geometric Tensor (QGT):
 *   Q_tt(t) = <d_t psi | d_t psi> - <d_t psi | psi><psi | d_t psi>
 *           = g_tt(t) + (i/2) F_tt(t)
 *   g_tt(t) = 4 / (2t^2 - t + 1)^2    (exact Fubini-Study metric!)
 *   A_t(t)  = i <psi | d_t psi> = 0   (exact zero Berry connection!)
 *   L       = integral_{-inf}^{+inf} sqrt(g_tt(t)) dt = 4*pi / sqrt(7)
 */

#include <math.h>
#include <stdio.h>
#include <stdlib.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846264338327950288
#endif

static void mcisqls7_state(double t, double psi[7]) {
    double D = 2.0 * t * t - t + 1.0;
    double a = (t * (t - 1.0)) / D;
    double b = (t - 1.0) / D;
    double c = (t * (t + 1.0)) / D;
    /* Row 0 of M7: [c, 0, 0, a, -a, a, b] */
    psi[0] = c; psi[1] = 0.0; psi[2] = 0.0;
    psi[3] = a; psi[4] = -a;  psi[5] = a; psi[6] = b;
}

static void mcisqls7_dstate(double t, double dpsi[7]) {
    double D  = 2.0 * t * t - t + 1.0;
    double D2 = D * D;
    /* Exact analytical derivatives:
     * a'(t) = ((2t-1)*D - (t^2-t)*(4t-1)) / D^2 = (t^2 + 2t - 1) / D^2
     * b'(t) = (D - (t-1)*(4t-1)) / D^2          = (-2t^2 + 4t) / D^2
     * c'(t) = ((2t+1)*D - (t^2+t)*(4t-1)) / D^2 = (-3t^2 + 2t + 1) / D^2 */
    double da = (t * t + 2.0 * t - 1.0) / D2;
    double db = (-2.0 * t * t + 4.0 * t) / D2;
    double dc = (-3.0 * t * t + 2.0 * t + 1.0) / D2;
    dpsi[0] = dc; dpsi[1] = 0.0; dpsi[2] = 0.0;
    dpsi[3] = da; dpsi[4] = -da; dpsi[5] = da; dpsi[6] = db;
}

int main(void) {
    printf("=== QGTL-Aligned Fubini-Study Quantum Geometric Tensor Verifier (MCISQLS(7)) ===\n");
    double max_gtt_err = 0.0;
    double max_berry_err = 0.0;
    double max_fd_err = 0.0;

    const int N = 1000;
    const double h = 1e-6;
    for (int k = 0; k < N; ++k) {
        double t = -5.0 + 10.0 * ((double)k / (double)(N - 1));
        double psi[7], dpsi[7], psi_p[7], psi_m[7];
        mcisqls7_state(t, psi);
        mcisqls7_dstate(t, dpsi);
        mcisqls7_state(t + h, psi_p);
        mcisqls7_state(t - h, psi_m);

        double norm_dpsi2 = 0.0, overlap = 0.0, fd_err = 0.0;
        for (int i = 0; i < 7; ++i) {
            norm_dpsi2 += dpsi[i] * dpsi[i];
            overlap    += psi[i] * dpsi[i];
            double fd = (psi_p[i] - psi_m[i]) / (2.0 * h);
            double e = fabs(fd - dpsi[i]);
            if (e > fd_err) fd_err = e;
        }
        double gtt_qgt = norm_dpsi2 - overlap * overlap;
        double D = 2.0 * t * t - t + 1.0;
        double gtt_closed = 4.0 / (D * D);
        double err = fabs(gtt_qgt - gtt_closed);
        if (err > max_gtt_err) max_gtt_err = err;
        if (fabs(overlap) > max_berry_err) max_berry_err = fabs(overlap);
        if (fd_err > max_fd_err) max_fd_err = fd_err;
    }

    /* Integrate projective arc length L = int_{-inf}^{+inf} sqrt(g_tt(t)) dt via u = atan(t) substitution:
     * t = tan(u), dt = sec^2(u) du, u in (-pi/2, pi/2) using composite Simpson's rule (M = 20000). */
    const int M = 20000;
    double a = -0.5 * M_PI + 1e-12, b = 0.5 * M_PI - 1e-12;
    double du = (b - a) / (double)M;
    double acc = 0.0;
    for (int k = 0; k <= M; ++k) {
        double u = a + k * du;
        double c = cos(u);
        double t = tan(u);
        double D = 2.0 * t * t - t + 1.0;
        double f = (2.0 / D) / (c * c);
        double w = (k == 0 || k == M) ? 1.0 : ((k % 2 == 1) ? 4.0 : 2.0);
        acc += w * f;
    }
    double L_num = acc * du / 3.0;
    double L_exact = 4.0 * M_PI / sqrt(7.0);
    double L_err = fabs(L_num - L_exact);

    printf("Grid samples: %d points on t in [-5, 5]\n", N);
    printf("Max |g_tt(QGT) - 4/(2t^2-t+1)^2| = %.3e\n", max_gtt_err);
    printf("Max |<psi|d_t psi>| (Berry)      = %.3e\n", max_berry_err);
    printf("Max |FD - analytical d_t psi|    = %.3e\n", max_fd_err);
    printf("Geodesic arc length L_num        = %.15f\n", L_num);
    printf("Closed form 4*pi/sqrt(7)         = %.15f  (|err| = %.3e)\n", L_exact, L_err);

    if (max_gtt_err > 1e-13 || max_berry_err > 1e-13 || max_fd_err > 1e-8 || L_err > 1e-9) {
        fprintf(stderr, "FAIL: QGTL metric verification failed!\n");
        return 1;
    }
    printf("[PASS] QGTL Fubini-Study metric g_tt = 4/(2t^2-t+1)^2 & arc length 4*pi/sqrt(7) verified!\n");
    return 0;
}
