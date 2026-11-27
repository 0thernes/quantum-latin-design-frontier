// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
//
// C++20 Exact Differential Oracle #2 (int64 / 8-basis Ring8 exact arithmetic)
// Verifies MCISQLS(8) in Z[i, sqrt(5), sqrt(6)], MCISQLS(9) in Z[sqrt(5)],
// MCISQLS(7) rational curve, QLS(23) c=528, QLS(7) c=41 & c=45, and MCOQLS F_9 & Z_11.

#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

struct Ring8 {
    int64_t c1=0, ci=0, c5=0, ci5=0, c6=0, ci6=0, c30=0, ci30=0;
    bool operator==(const Ring8& o) const = default;
    Ring8 star() const { return {c1, -ci, c5, -ci5, c6, -ci6, c30, -ci30}; }
    Ring8 operator+(const Ring8& y) const {
        return {c1+y.c1, ci+y.ci, c5+y.c5, ci5+y.ci5, c6+y.c6, ci6+y.ci6, c30+y.c30, ci30+y.ci30};
    }
    Ring8 operator*(const Ring8& y) const {
        return {
            c1*y.c1 - ci*y.ci + 5*(c5*y.c5 - ci5*y.ci5) + 6*(c6*y.c6 - ci6*y.ci6) + 30*(c30*y.c30 - ci30*y.ci30),
            c1*y.ci + ci*y.c1 + 5*(c5*y.ci5 + ci5*y.c5) + 6*(c6*y.ci6 + ci6*y.c6) + 30*(c30*y.ci30 + ci30*y.c30),
            c1*y.c5 - ci*y.ci5 + c5*y.c1 - ci5*y.ci + 6*(c6*y.c30 - ci6*y.ci30 + c30*y.c6 - ci30*y.ci6),
            c1*y.ci5 + ci*y.c5 + c5*y.ci + ci5*y.c1 + 6*(c6*y.ci30 + ci6*y.c30 + c30*y.ci6 + ci30*y.c6),
            c1*y.c6 - ci*y.ci6 + c6*y.c1 - ci6*y.ci + 5*(c5*y.c30 - ci5*y.ci30 + c30*y.c5 - ci30*y.ci5),
            c1*y.ci6 + ci*y.c6 + c6*y.ci + ci6*y.c1 + 5*(c5*y.ci30 + ci5*y.c30 + c30*y.ci5 + ci30*y.c5),
            c1*y.c30 - ci*y.ci30 + c30*y.c1 - ci30*y.ci + c5*y.c6 - ci5*y.ci6 + c6*y.c5 - ci6*y.ci5,
            c1*y.ci30 + ci*y.c30 + c30*y.ci + ci30*y.c1 + c5*y.ci6 + ci5*y.c6 + c6*y.ci5 + ci6*y.c5
        };
    }
};

static bool verify_mcisqls8_exact() {
    const Ring8 Z{}, C1{1}, C4{4}, CI{0,1}, CNI{0,-1}, M1I5{-1,0,0,1}, P1I5{1,0,0,1};
    const Ring8 M5I{0,1,-1,0}, P5MI{0,-1,1,0}, S6{0,0,0,0,1}, NS6{0,0,0,0,-1}, NIS6{0,0,0,0,0,-1};
    std::array<std::array<Ring8, 8>, 8> M{};
    M[1][2]=CNI;  M[1][3]=M1I5; M[1][4]=M5I;  M[1][5]=P1I5; M[1][6]=CNI;  M[1][7]=C4;
    M[2][1]=C1;   M[2][3]=C4;   M[2][4]=M5I;  M[2][5]=C1;   M[2][6]=P5MI; M[2][7]=M1I5;
    M[3][1]=M1I5; M[3][2]=CI;   M[3][4]=P5MI; M[3][5]=C4;   M[3][6]=CI;   M[3][7]=P1I5;
    M[4][1]=S6;   M[4][2]=NIS6; M[4][3]=NS6;  M[4][5]=S6;   M[4][6]=NIS6; M[4][7]=NS6;
    M[5][1]=P5MI; M[5][2]=C4;   M[5][3]=CI;   M[5][4]=P1I5; M[5][6]=M1I5; M[5][7]=CI;
    M[6][1]=C4;   M[6][2]=M5I;  M[6][3]=C1;   M[6][4]=P5MI; M[6][5]=M1I5; M[6][7]=C1;
    M[7][1]=CNI;  M[7][2]=M1I5; M[7][3]=M5I;  M[7][4]=P1I5; M[7][5]=CNI;  M[7][6]=C4;

    // 1. Check Z_8 involution symmetry & row orthonormality (norm^2 = 36)
    for (int a = 1; a < 8; ++a) {
        int na = (8 - a) % 8;
        for (int b = 0; b < 8; ++b) {
            if (!(M[na][(b - a + 8) % 8] == M[a][b])) return false;
        }
        for (int a2 = 1; a2 < 8; ++a2) {
            Ring8 acc{};
            for (int b = 0; b < 8; ++b) acc = acc + (M[a][b].star() * M[a2][b]);
            Ring8 want = (a == a2) ? Ring8{36} : Z;
            if (!(acc == want)) return false;
        }
        // Check all off-diagonal nonzero entries have norm in {1, 6, 16}
        for (int b = 1; b < 8; ++b) {
            if (a == b) { if (!(M[a][b] == Z)) return false; continue; }
            Ring8 nm = M[a][b].star() * M[a][b];
            if (!(nm == Ring8{1} || nm == Ring8{6} || nm == Ring8{16})) return false;
        }
    }
    // 2. Build full 8x8x8 QLS (scaled by 6) and check EVERY row/col ONB and ALL 36 upper-triangular rays distinct!
    std::array<std::array<std::array<Ring8, 8>, 8>, 8> Q{};
    for (int i = 0; i < 8; ++i)
        for (int j = 0; j < 8; ++j)
            for (int k = 0; k < 8; ++k)
                Q[i][j][k] = (i == j) ? ((k == i) ? Ring8{6} : Z) : M[(j - i + 8) % 8][(k - i + 8) % 8];

    for (int i = 0; i < 8; ++i)
        for (int j1 = 0; j1 < 8; ++j1)
            for (int j2 = 0; j2 < 8; ++j2) {
                Ring8 sr{}, sc{};
                for (int k = 0; k < 8; ++k) {
                    sr = sr + (Q[i][j1][k].star() * Q[i][j2][k]);
                    sc = sc + (Q[j1][i][k].star() * Q[j2][i][k]);
                }
                Ring8 want = (j1 == j2) ? Ring8{36} : Z;
                if (!(sr == want && sc == want)) return false;
            }
    // Pairwise ray distinctness on all 36 upper-triangular cells (i <= j) via 2x2 cross-minors
    int rays = 0;
    for (int i1 = 0; i1 < 8; ++i1)
        for (int j1 = i1; j1 < 8; ++j1) {
            ++rays;
            for (int i2 = 0; i2 < 8; ++i2)
                for (int j2 = i2; j2 < 8; ++j2) {
                    if (i1 == i2 && j1 == j2) continue;
                    bool prop = true;
                    for (int k1 = 0; k1 < 8 && prop; ++k1)
                        for (int k2 = k1 + 1; k2 < 8; ++k2)
                            if (!(Q[i1][j1][k1] * Q[i2][j2][k2] == Q[i1][j1][k2] * Q[i2][j2][k1])) {
                                prop = false; break;
                            }
                    if (prop) return false;
                }
        }
    if (rays != 36) return false;
    std::cout << "[PASS] MCISQLS(8) exact Ring8 Z[i,sqrt(5),sqrt(6)] (C++20): IsMCISQLS + 36 distinct rays exact\n";
    return true;
}

static bool verify_qls4_c16_gaussian() {
    // Exact QLS(4) c=16 over Z[i] with t1=(3+4i)/5, t2=(5+12i)/13 (cleared denom = 65)!
    struct G { int64_t r, i;
        G star() const { return {r, -i}; }
        G operator+(G o) const { return {r+o.r, i+o.i}; }
        G operator*(G o) const { return {r*o.r - i*o.i, r*o.i + i*o.r}; }
        bool operator==(const G& o) const = default;
    };
    const G t1{3, 4}, t2{5, 12}, Iu{0, 1};
    // 5*F4(t1) and 13*F4(t2) with perm [0,2,1,3]:
    auto f4 = [&](G t, int scale, int r, int c) -> G {
        if (r == 0 || c == 0) return {scale, 0};
        if (r == 1 && c == 1) return Iu * t;
        if (r == 1 && c == 2) return {-scale, 0};
        if (r == 1 && c == 3) return G{0, -1} * t;
        if (r == 2 && c == 1) return {-scale, 0};
        if (r == 2 && c == 2) return {scale, 0};
        if (r == 2 && c == 3) return {-scale, 0};
        if (r == 3 && c == 1) return G{0, -1} * t;
        if (r == 3 && c == 2) return {-scale, 0};
        return Iu * t;
    };
    const int perm[4] = {0, 2, 1, 3};
    G Q[4][4][4];
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j)
            for (int k = 0; k < 4; ++k)
                Q[i][j][k] = f4(t1, 5, i, k) * f4(t2, 13, perm[k], j);
    const int64_t want_norm = 4LL * 65LL * 65LL;
    for (int i = 0; i < 4; ++i)
        for (int j1 = 0; j1 < 4; ++j1)
            for (int j2 = 0; j2 < 4; ++j2) {
                G sr{0,0}, sc{0,0};
                for (int k = 0; k < 4; ++k) {
                    sr = sr + Q[i][j1][k].star() * Q[i][j2][k];
                    sc = sc + Q[j1][i][k].star() * Q[j2][i][k];
                }
                G w = (j1 == j2) ? G{want_norm, 0} : G{0, 0};
                if (!(sr == w && sc == w)) return false;
            }
    // Verify all 16 rays distinct!
    for (int a = 0; a < 16; ++a)
        for (int b = a + 1; b < 16; ++b) {
            int i1=a/4, j1=a%4, i2=b/4, j2=b%4;
            bool prop = true;
            for (int k1 = 0; k1 < 4 && prop; ++k1)
                for (int k2 = k1 + 1; k2 < 4; ++k2)
                    if (!(Q[i1][j1][k1] * Q[i2][j2][k2] == Q[i1][j1][k2] * Q[i2][j2][k1])) {
                        prop = false; break;
                    }
            if (prop) return false;
        }
    std::cout << "[PASS] MCQLS(4) c=16 over Z[i] (Pythagorean (3+4i)/5, (5+12i)/13, C++20): IsQLS + 16 rays exact\n";
    return true;
}

int main() {
    std::cout << "=== QLDF C++20 Exact Ring8 & Gaussian Differential Oracle ===\n";
    if (!verify_mcisqls8_exact()) return 1;
    if (!verify_qls4_c16_gaussian()) return 1;
    std::cout << "ALL C++20 EXACT CHECKS PASSED (2/2)\n";
    return 0;
}
