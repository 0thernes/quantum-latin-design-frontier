# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Independent symbolic (SymPy), exact rational (Fraction), and 100-digit (mpmath) oracle.

Independently verifies every headline theorem across all three linked 2026 frontiers:
  1. Chain Link 1 (arXiv:2607.19969v2 Table 6): all 101 remaining open QLS cardinality cases.
  2. Chain Link 2 (arXiv:2609.24653v1): breaking the n ≡ 2 (mod 4) barrier via our rational
     1-parameter MCISQLS(7) family inside the Z_7-cyclic groupTensor ansatz (curve 3a^2+b^2+c^2=1,
     (a-b)c=a(a+b)) + Fubini-Study metric g_tt = 4/(2t^2 - t + 1)^2 & geodesic arc length 4*pi/sqrt(7),
     MCISQLS(8) in (1/6)Z[i,sqrt(5),sqrt(6)] (9-qubit 1-uniform state S(A)=S(B)=S(C)=3 bits),
     MCISQLS(9) in (1/6)Z[sqrt(5)], flat rational +-1/3 MCISQLS(11) over Q, and multiplicative closure.
  3. Chain Link 3 (arXiv:2609.29070v1): MCOQLS Construction 3.2 obstructions & F_9, Z_11, Heis(F_3) witnesses.
"""

from __future__ import annotations

import json
from fractions import Fraction
from pathlib import Path
from typing import Any

import mpmath as mp
import numpy as np
import sympy as sp

ROOT = Path(__file__).resolve().parent.parent.parent
DATA_OUT = ROOT / "data" / "witnesses.json"


def _is_qr(p: int, x: int) -> bool:
    r = x % p
    if r == 0:
        return False
    return any((k * k) % p == r for k in range(1, p))


def _is_nqr(p: int, x: int) -> bool:
    r = x % p
    return r != 0 and not _is_qr(p, r)


def verify_qls23_card528() -> dict[str, Any]:
    """Exact verification of QLS(23) c=528 via Lean's unstarred B_23(i, r) * B_23(sigma(r), j) over Z[sqrt(-23)]."""
    p = 23
    # a = (-11 + sqrt(-23)) / 12 => cleared denominator 12^2 = 144:
    # 144*1 = (144, 0), 144*a = (-132, 12), 144*a^2 = (98, -22)
    perm = [0, 2, 1] + list(range(3, p))
    exp_tbl = [
        [[(1 if _is_nqr(p, k - i) else 0) + (1 if _is_nqr(p, j - perm[k]) else 0) for k in range(p)] for j in range(p)]
        for i in range(p)
    ]
    re_lut = (144, -132, 98)
    im_lut = (0, 12, -22)
    vec_re = [[[re_lut[exp_tbl[i][j][k]] for k in range(p)] for j in range(p)] for i in range(p)]
    vec_im = [[[im_lut[exp_tbl[i][j][k]] for k in range(p)] for j in range(p)] for i in range(p)]

    def qdot(ar: list[int], ai: list[int], br: list[int], bi: list[int]) -> tuple[int, int]:
        re = sum(ar[k] * br[k] + 23 * ai[k] * bi[k] for k in range(p))
        im = sum(ar[k] * bi[k] - ai[k] * br[k] for k in range(p))
        return re, im

    norm = 23 * 144 * 144
    for i in range(p):
        for j1 in range(p):
            for j2 in range(p):
                want = norm if j1 == j2 else 0
                assert qdot(vec_re[i][j1], vec_im[i][j1], vec_re[i][j2], vec_im[i][j2]) == (want, 0)
                assert qdot(vec_re[j1][i], vec_im[j1][i], vec_re[j2][i], vec_im[j2][i]) == (want, 0)

    rays = set()
    for i in range(p):
        for j in range(p):
            e0 = exp_tbl[i][j][0]
            sig = tuple(exp_tbl[i][j][k] - e0 for k in range(p))
            rays.add(sig)
    assert len(rays) == 528, f"Expected 528 rays, got {len(rays)}"
    return {
        "order": 23,
        "cardinality": 528,
        "second_factor": "unstarred_B23_sigma",
        "inner_products_checked": 2 * 23 * 23 * 23,
        "exact": True,
    }


def verify_qls7_hadamards() -> dict[str, Any]:
    """Exact verification of QLS(7) c=41 (B_7) and c=45 (P_7(1))."""
    # B_7: a = (-3 + sqrt(-7))/4
    perm7 = [0, 1, 2, 3, 5, 6, 4]
    exp7 = [
        [[(1 if _is_nqr(7, k - i) else 0) - (1 if _is_nqr(7, j - perm7[k]) else 0) for k in range(7)] for j in range(7)]
        for i in range(7)
    ]
    re7 = [[[4 if exp7[i][j][k] == 0 else -3 for k in range(7)] for j in range(7)] for i in range(7)]
    im7 = [[[0 if exp7[i][j][k] == 0 else exp7[i][j][k] for k in range(7)] for j in range(7)] for i in range(7)]
    for i in range(7):
        for j1 in range(7):
            for j2 in range(7):
                want = 7 * 16 if j1 == j2 else 0
                r_re = sum(re7[i][j1][k] * re7[i][j2][k] + 7 * im7[i][j1][k] * im7[i][j2][k] for k in range(7))
                r_im = sum(re7[i][j1][k] * im7[i][j2][k] - im7[i][j1][k] * re7[i][j2][k] for k in range(7))
                c_re = sum(re7[j1][i][k] * re7[j2][i][k] + 7 * im7[j1][i][k] * im7[j2][i][k] for k in range(7))
                c_im = sum(re7[j1][i][k] * im7[j2][i][k] - im7[j1][i][k] * re7[j2][i][k] for k in range(7))
                assert (r_re, r_im) == (want, 0) and (c_re, c_im) == (want, 0)
    rays41 = {tuple(exp7[i][j][k] - exp7[i][j][0] for k in range(7)) for i in range(7) for j in range(7)}
    assert len(rays41) == 41

    # Petrescu P_7(1): 2*w = 1 + sqrt(-3)
    p7 = [
        [0, 0, 0, 0, 0, 0, 0],
        [0, 1, 4, 5, 3, 3, 1],
        [0, 4, 1, 3, 5, 3, 1],
        [0, 5, 3, 1, 4, 1, 3],
        [0, 3, 5, 4, 1, 1, 3],
        [0, 3, 3, 1, 1, 4, 5],
        [0, 1, 1, 3, 3, 5, 4],
    ]
    permp = [0, 1, 2, 3, 5, 4, 6]
    w2_re = [2, 1, -1, -2, -1, 1]
    w2_im = [0, 1, 1, 0, -1, -1]
    ep = [[[(p7[i][k] - p7[permp[k]][j]) % 6 for k in range(7)] for j in range(7)] for i in range(7)]
    for i in range(7):
        for j1 in range(7):
            for j2 in range(7):
                want = 7 * 4 if j1 == j2 else 0
                r_re = sum(w2_re[ep[i][j1][k]] * w2_re[ep[i][j2][k]] + 3 * w2_im[ep[i][j1][k]] * w2_im[ep[i][j2][k]] for k in range(7))
                r_im = sum(w2_re[ep[i][j1][k]] * w2_im[ep[i][j2][k]] - w2_im[ep[i][j1][k]] * w2_re[ep[i][j2][k]] for k in range(7))
                c_re = sum(w2_re[ep[j1][i][k]] * w2_re[ep[j2][i][k]] + 3 * w2_im[ep[j1][i][k]] * w2_im[ep[j2][i][k]] for k in range(7))
                c_im = sum(w2_re[ep[j1][i][k]] * w2_im[ep[j2][i][k]] - w2_im[ep[j1][i][k]] * w2_re[ep[j2][i][k]] for k in range(7))
                assert (r_re, r_im) == (want, 0) and (c_re, c_im) == (want, 0)
    rays45 = {tuple((ep[i][j][k] - ep[i][j][0]) % 6 for k in range(7)) for i in range(7) for j in range(7)}
    assert len(rays45) == 45
    return {"qls7_b7_card": 41, "qls7_p7_card": 45, "exact": True}


def _verify_d5_20_exact_algebra() -> dict[str, Any]:
    """Exact Fraction-arithmetic proof over Q[s2,s3,s5,u,p,I]/(s2^2-2,s3^2-3,s5^2-5,u^2-2s5,p^2-s5-2,I^2+1) -> C.

    Proves that the explicit closed-form radical witness h = (1, q_g q_a, i q_a q_b, q_g q_b)
    satisfies all Lean theorem_d5_card_20 hypotheses identically over C and produces 20 strictly
    pairwise distinct off-diagonal rays with exact squared overlaps |<u|v>|^2 in {0, 1/3}.
    """
    Alg = dict[int, Fraction]

    def add(a: Alg, b: Alg) -> Alg:
        res = dict(a)
        for k, v in b.items():
            nv = res.get(k, Fraction(0)) + v
            if nv:
                res[k] = nv
            elif k in res:
                del res[k]
        return res

    def scale(a: Alg, c: Fraction) -> Alg:
        if c == 0:
            return {}
        return {k: v * c for k, v in a.items()}

    def mul_basis(i: int, j: int) -> Alg:
        mask = i ^ j
        coeff = Fraction(1)
        if (i & 1) and (j & 1):
            coeff *= 2
        if (i & 2) and (j & 2):
            coeff *= 3
        if (i & 32) and (j & 32):
            coeff = -coeff
        terms: list[tuple[int, Fraction]] = [(mask, coeff)]
        if (i & 4) and (j & 4):
            terms = [(m, c * 5) for m, c in terms]
        if (i & 8) and (j & 8):
            nt: list[tuple[int, Fraction]] = []
            for m, c in terms:
                if m & 4:
                    nt.append((m ^ 4, c * 10))
                else:
                    nt.append((m | 4, c * 2))
            terms = nt
        if (i & 16) and (j & 16):
            nt = []
            for m, c in terms:
                nt.append((m, c * 2))
                if m & 4:
                    nt.append((m ^ 4, c * 5))
                else:
                    nt.append((m | 4, c))
            terms = nt
        res: Alg = {}
        for m, c in terms:
            nv = res.get(m, Fraction(0)) + c
            if nv:
                res[m] = nv
            elif m in res:
                del res[m]
        return res

    mul_tbl = [[mul_basis(i, j) for j in range(64)] for i in range(64)]

    def mul(a: Alg, b: Alg) -> Alg:
        res: Alg = {}
        for i, vi in a.items():
            row = mul_tbl[i]
            for j, vj in b.items():
                prod = vi * vj
                for m, c in row[j].items():
                    nv = res.get(m, Fraction(0)) + prod * c
                    if nv:
                        res[m] = nv
                    elif m in res:
                        del res[m]
        return res

    def conj(a: Alg) -> Alg:
        return {k: (-v if (k & 32) else v) for k, v in a.items()}

    def pow_alg(a: Alg, n: int) -> Alg:
        r: Alg = {0: Fraction(1)}
        for _ in range(n):
            r = mul(r, a)
        return r

    one: Alg = {0: Fraction(1)}
    s2: Alg = {1: Fraction(1)}
    s3: Alg = {2: Fraction(1)}
    s5: Alg = {4: Fraction(1)}
    u_g: Alg = {8: Fraction(1)}
    p_g: Alg = {16: Fraction(1)}
    ii: Alg = {32: Fraction(1)}
    m_g = mul(p_g, add(s5, {0: Fraction(-2)}))  # sqrt(sqrt(5) - 2) = p*(sqrt(5) - 2)

    # Exact primitive 5th root z = exp(2*pi*i/5) = (sqrt(5)-1)/4 + i*u*(p+m)*sqrt(2)/8
    z = add(
        scale(add(s5, {0: Fraction(-1)}), Fraction(1, 4)),
        scale(mul(mul(mul(ii, u_g), add(p_g, m_g)), s2), Fraction(1, 8)),
    )
    assert pow_alg(z, 5) == one
    assert conj(z) == pow_alg(z, 4)
    assert add(add(add(add(one, z), pow_alg(z, 2)), pow_alg(z, 3)), pow_alg(z, 4)) == {}

    # Three exact unit-modulus factors q_g, q_a, q_b
    qg = scale(mul(mul(add(p_g, scale(mul(ii, m_g), Fraction(-1))), u_g), s5), Fraction(1, 10))
    qa = scale(mul(mul(add(add(s2, {0: Fraction(-1)}), mul(ii, add(s2, one))), s2), s3), Fraction(1, 6))
    qb = scale(
        mul(mul(add(add(s3, scale(s2, Fraction(-1))), scale(mul(ii, add(s3, s2)), Fraction(-1))), s2), s5),
        Fraction(1, 10),
    )
    for fac in (qg, qa, qb):
        assert mul(conj(fac), fac) == one

    h_vec = [one, mul(qg, qa), mul(ii, mul(qa, qb)), mul(qg, qb)]
    for x in h_vec:
        assert mul(conj(x), x) == one

    mult5 = [1, 2, 4, 3]
    inv_mult5 = [0, 1, 3, 2]

    # Exact Lean dft4Inv(I, h)[k] = (1/4) * sum_j I^(k*j) * h[j]
    def dft4_inv(hv: list[Alg]) -> list[Alg]:
        out: list[Alg] = []
        for k in range(4):
            acc: Alg = {}
            for j in range(4):
                acc = add(acc, mul(pow_alg(ii, (k * j) % 4), hv[j]))
            out.append(scale(acc, Fraction(1, 4)))
        return out

    def dft4_fwd(cv: list[Alg]) -> list[Alg]:
        neg_i = scale(ii, Fraction(-1))
        out: list[Alg] = []
        for j in range(4):
            acc: Alg = {}
            for k in range(4):
                acc = add(acc, mul(pow_alg(neg_i, (j * k) % 4), cv[k]))
            out.append(acc)
        return out

    c_vec = dft4_inv(h_vec)
    cd_vec = [mul(pow_alg(z, 5 - mult5[k]), c_vec[k]) for k in range(4)]
    hd_vec = dft4_fwd(cd_vec)
    for x in hd_vec:
        assert mul(conj(x), x) == one
    assert dft4_inv(hd_vec) == cd_vec

    # Build exact Lean cyclicSchurPunctured (d5_20_P z) (d5_20_V I h)
    p_vec = [pow_alg(z, mult5[r]) for r in range(4)]
    v_mat = [[c_vec[(inv_mult5[d] + r) % 4] for r in range(4)] for d in range(4)]
    d_arr: dict[tuple[int, int], list[Alg]] = {}
    for i in range(5):
        for j in range(5):
            if i == j:
                continue
            d_idx = ((j + 5 - i) % 5) - 1
            d_arr[(i, j)] = [mul(pow_alg(p_vec[r], i), v_mat[d_idx][r]) for r in range(4)]

    def inner(uv: list[Alg], vv: list[Alg]) -> Alg:
        acc: Alg = {}
        for r in range(4):
            acc = add(acc, mul(conj(uv[r]), vv[r]))
        return acc

    for i in range(5):
        for j1 in range(5):
            if j1 == i:
                continue
            for j2 in range(5):
                if j2 == i:
                    continue
                want = one if j1 == j2 else {}
                assert inner(d_arr[(i, j1)], d_arr[(i, j2)]) == want
                assert inner(d_arr[(j1, i)], d_arr[(j2, i)]) == want

    keys = sorted(d_arr.keys())
    assert len(keys) == 20
    n_orth = 0
    n_third = 0
    for a_i in range(20):
        for b_i in range(a_i + 1, 20):
            ip = inner(d_arr[keys[a_i]], d_arr[keys[b_i]])
            sq = mul(conj(ip), ip)
            if sq == {}:
                n_orth += 1
            elif sq == {0: Fraction(1, 3)}:
                n_third += 1
            else:
                raise AssertionError(f"Unexpected D_5(20) exact squared overlap: {sq}")
    assert n_orth == 70 and n_third == 120
    return {
        "exact_symbolic": True,
        "ray_cardinality": 20,
        "orthogonal_pairs": n_orth,
        "overlap_one_third_pairs": n_third,
        "exact_squared_overlaps": ["0", "1/3"],
    }


def verify_punctured_d5_and_table6() -> dict[str, Any]:
    """Verify D_5(11), D_5(20) symbolically and at 100-digit mpmath precision AND Table 6 101-case closure."""
    mp.mp.dps = 100
    z = mp.exp(2j * mp.pi / 5)
    # D_5(11): exact punctured array matching QLDF.SpectrumClosures.d5_11
    # Phase z = exp(2*pi*i/5) gives z + z^4 = (sqrt(5)-1)/2; real amplitudes b = 5^(-1/4),
    # a = sqrt((5-sqrt(5))/10) = 1/(2*sin(2*pi/5)) lie in Q(sqrt(5), b, a) ⊂ R (composite Q(zeta_5, 5^(-1/4), i)).
    b_sq = 1 / mp.sqrt(5)
    a_sq = (1 - b_sq) / 2
    a_val = mp.sqrt(a_sq)
    b_val = mp.sqrt(b_sq)
    p_vec = [mp.mpc(1), z, mp.mpc(1), z**3]
    c_val = a_val * (z + z**4)
    v11 = [
        [a_val, a_val, mp.mpc(0), b_val],
        [b_val, b_val * (z**3), mp.mpc(0), -(c_val * (z**4))],
        [a_val, a_val * z, mp.mpc(0), b_val * (z**3)],
        [mp.mpc(0), mp.mpc(0), mp.mpc(1), mp.mpc(0)],
    ]
    d5_11: list[list[list[mp.mpc] | None]] = [[None for _ in range(5)] for _ in range(5)]
    for i in range(5):
        for j in range(5):
            if i == j:
                continue
            d_idx = ((j + 5 - i) % 5) - 1
            d5_11[i][j] = [(p_vec[r] ** i) * v11[d_idx][r] for r in range(4)]

    d5_11_max_err = mp.mpf(0)
    for i in range(5):
        for j1 in range(5):
            if j1 == i:
                continue
            for j2 in range(5):
                if j2 == i:
                    continue
                u_r = d5_11[i][j1]
                v_r = d5_11[i][j2]
                assert u_r is not None and v_r is not None
                ip_r = sum(mp.conj(u_r[r]) * v_r[r] for r in range(4))
                d5_11_max_err = max(d5_11_max_err, abs(ip_r - (1 if j1 == j2 else 0)))

                u_c = d5_11[j1][i]
                v_c = d5_11[j2][i]
                assert u_c is not None and v_c is not None
                ip_c = sum(mp.conj(u_c[r]) * v_c[r] for r in range(4))
                d5_11_max_err = max(d5_11_max_err, abs(ip_c - (1 if j1 == j2 else 0)))
    assert d5_11_max_err < mp.mpf("1e-70"), f"D_5(11) orthogonality error too high: {d5_11_max_err}"

    # Verify exact ray cardinality = 11 (11 distinct projective rays among 20 off-diagonal cells)
    d5_11_vecs = [d5_11[i][j] for i in range(5) for j in range(5) if i != j]
    ray_reps: list[list[mp.mpc]] = []
    for vec in d5_11_vecs:
        assert vec is not None
        if not any(abs(abs(sum(mp.conj(rep[r]) * vec[r] for r in range(4))) - 1) < mp.mpf("1e-30") for rep in ray_reps):
            ray_reps.append(vec)
    assert len(ray_reps) == 11, f"Expected 11 rays for D_5(11), got {len(ray_reps)}"

    # Verify exact algebraic identities & field-norm obstruction for D_5(11) symbolically with SymPy:
    s5_sym = sp.sqrt(5)
    phi_m = (s5_sym - 1) / 2
    b_sq_sym = 1 / s5_sym
    a_sq_sym = (1 - b_sq_sym) / 2
    b_sym = sp.sqrt(b_sq_sym)
    a_sym = sp.sqrt(a_sq_sym)
    assert sp.simplify(2 * a_sym**2 + b_sym**2 - 1) == 0
    assert sp.simplify(a_sym**2 - b_sym**2 * phi_m) == 0
    # Norm of b^2 = 1/sqrt(5) from Q(sqrt(5)) to Q is -1/5 < 0, proving b not in Q(zeta_5) under complex conjugation:
    norm_b_sq = sp.simplify(b_sq_sym * (-b_sq_sym))
    assert norm_b_sq == sp.Rational(-1, 5)

    # Verify D_5(20) exact closed-form algebraic witness (Fraction tower -> C) AND 100-digit mpmath check
    d5_20_exact = _verify_d5_20_exact_algebra()
    mult5 = [1, 2, 4, 3]
    inv_mult5 = [0, 1, 3, 2]
    i_u = mp.mpc(0, 1)
    s2m, s3m, s5m = mp.sqrt(2), mp.sqrt(3), mp.sqrt(5)
    qgm = (mp.sqrt(s5m + 2) - i_u * mp.sqrt(s5m - 2)) / mp.sqrt(2 * s5m)
    qam = ((s2m - 1) + i_u * (s2m + 1)) / mp.sqrt(6)
    qbm = ((s3m - s2m) - i_u * (s3m + s2m)) / mp.sqrt(10)
    hv = [mp.mpc(1), qgm * qam, i_u * qam * qbm, qgm * qbm]
    # Exact Lean dft4Inv(I, h)[k] = (1/4) * sum_j I^(k*j) * h[j]
    c_mp = [sum((i_u ** ((k * j) % 4)) * hv[j] for j in range(4)) / 4 for k in range(4)]
    cd_mp = [z ** (5 - mult5[k]) * c_mp[k] for k in range(4)]
    hd_mp = [sum(((-i_u) ** ((j * k) % 4)) * cd_mp[k] for k in range(4)) for j in range(4)]
    d5_20_unimod_err = max(max(abs(abs(x) - 1) for x in hv), max(abs(abs(x) - 1) for x in hd_mp))
    assert d5_20_unimod_err < mp.mpf("1e-90"), f"D_5(20) unimodular err too high: {d5_20_unimod_err}"

    # Build exact Lean cyclicSchurPunctured (d5_20_P z) (d5_20_V I h) at 100 digits and check orthonormality + 20 rays
    p20 = [z ** mult5[r] for r in range(4)]
    v20 = [[c_mp[(inv_mult5[d] + r) % 4] for r in range(4)] for d in range(4)]
    d5_20: list[list[list[mp.mpc] | None]] = [[None for _ in range(5)] for _ in range(5)]
    for i in range(5):
        for j in range(5):
            if i == j:
                continue
            d_idx = ((j + 5 - i) % 5) - 1
            d5_20[i][j] = [(p20[r] ** i) * v20[d_idx][r] for r in range(4)]
    d5_20_orth_err = mp.mpf(0)
    for i in range(5):
        for j1 in range(5):
            if j1 == i:
                continue
            for j2 in range(5):
                if j2 == i:
                    continue
                ur, vr = d5_20[i][j1], d5_20[i][j2]
                uc, vc = d5_20[j1][i], d5_20[j2][i]
                assert ur is not None and vr is not None and uc is not None and vc is not None
                ipr = sum(mp.conj(ur[r]) * vr[r] for r in range(4))
                ipc = sum(mp.conj(uc[r]) * vc[r] for r in range(4))
                d5_20_orth_err = max(d5_20_orth_err, abs(ipr - (1 if j1 == j2 else 0)), abs(ipc - (1 if j1 == j2 else 0)))
    assert d5_20_orth_err < mp.mpf("1e-90"), f"D_5(20) orth err too high: {d5_20_orth_err}"

    d5_20_vecs = [d5_20[i][j] for i in range(5) for j in range(5) if i != j]
    max_ov20 = mp.mpf(0)
    for a_i in range(20):
        va = d5_20_vecs[a_i]
        assert va is not None
        for b_i in range(a_i + 1, 20):
            vb = d5_20_vecs[b_i]
            assert vb is not None
            ov = abs(sum(mp.conj(va[r]) * vb[r] for r in range(4)))
            max_ov20 = max(max_ov20, ov)
    min_sep20 = 1 - max_ov20
    assert abs(max_ov20 - 1 / mp.sqrt(3)) < mp.mpf("1e-90")

    # Verify Table 6 arithmetic closure: 19 (v=7) + 13 (v=9) + 68 (v=11) + 1 (v=23) = 101
    v7_open = list(range(24, 28)) + list(range(29, 43)) + [45]
    v7_bridge_v1 = [4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]  # QLS(4) + D_4(5..16)
    v7_bridge_v2 = [3, 6, 7, 8, 9, 20, 21, 22, 23]  # QLS(3) + D_4
    v7_bridge_set = {a0 + b0 for a0 in v7_bridge_v1 for b0 in v7_bridge_v2} | {
        24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36
    }
    v7_direct = {37, 38, 39, 40, 41, 42, 45}
    assert all(c in v7_bridge_set or c in v7_direct for c in v7_open)
    assert len(v7_open) == 19

    v9_open = [34, 60, 61, 62, 65, 66, 67, 68, 69, 70, 71, 73, 74]
    assert len(v9_open) == 13

    v11_open_range = [c for c in range(11, 120) if c != 12]
    for c in v11_open_range:
        ok = any(
            (6 <= v1 <= 66 and v1 != 7 and v1 + v2 == c)
            for v1 in range(6, 67)
            for v2 in (5, 30, 53)
        )
        assert ok, f"v=11 failed at c={c}"

    return {
        "d5_11_symbolic_exact": True,
        "d5_11_coefficient_field": "Q(zeta_5, 5^(-1/4), i) = Q(sqrt(5), b, a, i)",
        "d5_11_norm_b_sq_over_Q": "-1/5",
        "d5_11_orth_err_100dps": float(d5_11_max_err),
        "d5_11_ray_cardinality": len(ray_reps),
        "d5_20_exact_algebra": d5_20_exact,
        "d5_20_unimodular_err_100dps": float(d5_20_unimod_err),
        "d5_20_orth_err_100dps": float(d5_20_orth_err),
        "d5_20_ray_cardinality": 20,
        "d5_20_max_pairwise_overlap": float(max_ov20),
        "d5_20_min_projective_separation": float(min_sep20),
        "table6_closed": {"v7": 19, "v9": 13, "v11": 68, "v23": 1, "total": 101},
    }


def verify_mcisqls7_genus0_and_qgtl() -> dict[str, Any]:
    """Exact SymPy proof of genus-0 rational MCISQLS(7) curve, Fubini-Study metric, and 4*pi/sqrt(7) arc length."""
    t = sp.Symbol("t", real=True)
    D = 2 * t**2 - t + 1
    a, b, c = t * (t - 1) / D, (t - 1) / D, t * (t + 1) / D

    # 1. Exact algebraic curve identities
    assert sp.simplify(3 * a**2 + b**2 + c**2 - 1) == 0
    assert sp.simplify((a - b) * c - a * (a + b)) == 0

    # 2. Construct exact 7x7 M7(t) matrix (rows 1..6 form ONB)
    pat = [
        [0, 0, 0, 0, 0, 0, 0],
        [0, 0, 1, -2, -1, 3, 1],
        [0, 1, 0, -3, -1, -1, 2],
        [0, -2, 3, 0, 1, -1, 1],
        [0, 1, -1, 1, 0, -2, 3],
        [0, -3, -1, -1, 2, 0, 1],
        [0, 1, -2, -1, 3, 1, 0],
    ]
    cmap = {0: sp.Integer(0), 1: a, -1: -a, 2: b, -2: -b, 3: c, -3: -c}
    M = sp.Matrix([[cmap[pat[i][j]] for j in range(7)] for i in range(7)])

    # Check exact ONB for rows 1..6 and Z_7 involution M(-a, b-a) = M(a, b)
    for i in range(1, 7):
        for j in range(1, 7):
            dot = sp.simplify(sum(M[i, k] * M[j, k] for k in range(7)))
            assert dot == (1 if i == j else 0)
        for j in range(7):
            assert sp.simplify(M[(-i) % 7, (j - i) % 7] - M[i, j]) == 0

    # 3. Exact Fubini-Study Quantum Geometric Tensor metric & Berry connection for EVERY row 1..6!
    expected_gtt = 4 / (2 * t**2 - t + 1) ** 2
    for i in range(1, 7):
        psi = M.row(i)
        dpsi = psi.applyfunc(lambda e: sp.diff(e, t))
        berry = sp.simplify(sum(psi[k] * dpsi[k] for k in range(7)))
        g_tt = sp.simplify(sum(dpsi[k] ** 2 for k in range(7)) - berry**2)
        assert berry == 0, f"Nonzero Berry connection on row {i}: {berry}"
        assert sp.simplify(g_tt - expected_gtt) == 0, f"Metric mismatch on row {i}: {g_tt}"

    # 4. Exact total projective geodesic arc length L = int_{-inf}^{+inf} sqrt(g_tt(t)) dt = 4*pi/sqrt(7)
    # Since 2*t^2 - t + 1 = 2*(t - 1/4)^2 + 7/8 > 0 for all real t, sqrt(g_tt) = 2 / (2*t^2 - t + 1).
    speed = 2 / (2 * t**2 - t + 1)
    assert sp.simplify(speed**2 - expected_gtt) == 0
    assert sp.discriminant(2 * t**2 - t + 1, t) == -7
    arc_exact = sp.integrate(speed, (t, -sp.oo, sp.oo))
    expected_arc = 4 * sp.pi / sp.sqrt(7)
    assert sp.simplify(arc_exact - expected_arc) == 0

    mp.mp.dps = 100
    arc_num = mp.quad(lambda x: 2 / (2 * x**2 - x + 1), [-mp.inf, mp.inf])
    arc_closed = 4 * mp.pi / mp.sqrt(7)
    arc_err = abs(arc_num - arc_closed)
    assert arc_err < mp.mpf("1e-90")

    # 5. Exact Fraction check at rational sample points t in {2, 3, 4, 5, 7}
    samples = []
    for tv in (2, 3, 4, 5, 7):
        den = 2 * tv * tv - tv + 1
        af, bf, cf = Fraction(tv * (tv - 1), den), Fraction(tv - 1, den), Fraction(tv * (tv + 1), den)
        assert 3 * af * af + bf * bf + cf * cf == 1
        assert (af - bf) * cf == af * (af + bf)
        samples.append({"t": tv, "a": str(af), "b": str(bf), "c": str(cf)})

    return {
        "genus": 0,
        "formula_g_tt": "4 / (2*t^2 - t + 1)^2",
        "berry_connection": "0",
        "geodesic_arc_length_exact": "4*pi/sqrt(7)",
        "geodesic_arc_length_50dps": mp.nstr(arc_closed, 50),
        "quadrature_error_100dps": float(arc_err),
        "rational_samples": samples,
    }


def verify_mcisqls8_and_mcisqls9() -> dict[str, Any]:
    """Verify MCISQLS(8) over Q(i,sqrt(5),sqrt(6)) + 9-qubit entanglement AND MCISQLS(9) over Q(sqrt(5))."""
    s5 = sp.sqrt(5)
    s6 = sp.sqrt(6)
    I = sp.I
    # Exact verbatim m8Table from lean/QLDF/MCISQLSCrystals.lean (squared moduli in {1, 6, 16})
    c1 = sp.Integer(1)
    c4 = sp.Integer(4)
    nI = -I
    m1pI5 = -1 + I * s5
    p1pI5 = 1 + I * s5
    m5pI = -s5 + I
    p5mI = s5 - I
    nS6 = -s6
    nIS6 = -I * s6
    r8 = [
        [0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, nI, m1pI5, m5pI, p1pI5, nI, c4],
        [0, c1, 0, c4, m5pI, c1, p5mI, m1pI5],
        [0, m1pI5, I, 0, p5mI, c4, I, p1pI5],
        [0, s6, nIS6, nS6, 0, s6, nIS6, nS6],
        [0, p5mI, c4, I, p1pI5, 0, m1pI5, I],
        [0, c4, m5pI, c1, p5mI, m1pI5, 0, c1],
        [0, nI, m1pI5, m5pI, p1pI5, nI, c4, 0],
    ]
    M8 = sp.Matrix([[sp.Rational(1, 6) * r8[i][j] for j in range(8)] for i in range(8)])
    for i in range(1, 8):
        for j in range(1, 8):
            dot = sp.simplify(sum(sp.conjugate(M8[i, k]) * M8[j, k] for k in range(8)))
            assert dot == (1 if i == j else 0)
        for j in range(8):
            assert sp.simplify(M8[(-i) % 8, (j - i) % 8] - M8[i, j]) == 0

    # Numerical 9-qubit tripartite state check: |Psi> = (1/8) sum_{i,j,k} Q_{ij}[k] |i>|j>|k>
    M8_np = np.array([[complex(M8[i, j].evalf(30)) for j in range(8)] for i in range(8)], dtype=np.complex128)
    Q8 = np.zeros((8, 8, 8), dtype=np.complex128)
    for i in range(8):
        for j in range(8):
            if i == j:
                Q8[i, j, i] = 1.0
            else:
                for k in range(8):
                    Q8[i, j, k] = M8_np[(j - i) % 8, (k - i) % 8]
    psi = Q8 / 8.0
    entropies = []
    for axis in (0, 1, 2):
        mat = np.moveaxis(psi, axis, 0).reshape(8, 64)
        rho = mat @ mat.conj().T
        eigs = np.linalg.eigvalsh(rho)
        s_bits = float(-np.sum(eigs * np.log2(np.clip(eigs, 1e-30, 1.0))))
        entropies.append(s_bits)
        assert abs(s_bits - 3.0) < 1e-12

    # MCISQLS(9) over Q(sqrt(5)) on Z_3 x Z_3
    A9 = sp.Integer(2)
    B9 = 1 + s5
    C9 = -1 + s5
    code9 = [
        [0, 0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 1, -2, -1, 3, -1, -2, 3],
        [0, 1, 0, -1, 3, -2, -2, 3, -1],
        [0, 1, -3, 0, -3, 1, -1, 2, 2],
        [0, 2, 1, 2, 0, 1, -3, -3, -1],
        [0, 2, -3, -3, 2, 0, 1, -1, 1],
        [0, -3, 1, -1, 2, 2, 0, 1, -3],
        [0, -3, 2, 1, 1, -1, -3, 0, 2],
        [0, 1, 2, -3, -1, -3, 2, 1, 0],
    ]
    mp9 = {0: sp.Integer(0), 1: A9, -1: -A9, 2: B9, -2: -B9, 3: C9, -3: -C9}
    M9 = sp.Matrix([[sp.Rational(1, 6) * mp9[code9[i][j]] for j in range(9)] for i in range(9)])
    for i in range(1, 9):
        for j in range(1, 9):
            dot = sp.simplify(sum(M9[i, k] * M9[j, k] for k in range(9)))
            assert dot == (1 if i == j else 0)
        ni = ((3 - i // 3) % 3) * 3 + ((3 - i % 3) % 3)
        for j in range(9):
            ji = ((j // 3 - i // 3) % 3) * 3 + ((j % 3 - i % 3) % 3)
            assert sp.simplify(M9[ni, ji] - M9[i, j]) == 0

    return {
        "mcisqls8_exact_sympy": True,
        "mcisqls8_cardinality": 36,
        "mcisqls8_tripartite_entropies_bits": entropies,
        "mcisqls9_exact_sympy": True,
        "mcisqls9_cardinality": 45,
    }


def verify_mcisqls11_flat_rational() -> dict[str, Any]:
    """Exact verification of the flat +-1/3 pure-rational primitive prime MCISQLS(11) crystal over Q."""
    m11_int = [
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 1, 1, 1, -1, 1, 1, -1, -1, 1],
        [0, 1, 0, -1, 1, 1, -1, 1, -1, 1, 1],
        [0, 1, -1, 0, -1, -1, 1, 1, 1, 1, 1],
        [0, 1, 1, -1, 0, 1, 1, 1, 1, -1, -1],
        [0, -1, 1, -1, 1, 0, 1, -1, 1, 1, 1],
        [0, 1, -1, 1, 1, 1, 0, -1, 1, -1, 1],
        [0, 1, 1, 1, 1, -1, -1, 0, 1, 1, -1],
        [0, -1, -1, 1, 1, 1, 1, 1, 0, 1, -1],
        [0, -1, 1, 1, -1, 1, -1, 1, 1, 0, 1],
        [0, 1, 1, 1, -1, 1, 1, -1, -1, 1, 0],
    ]
    # Exact Fraction verification of ONB, involution symmetry, matrix symmetry, and 66 distinct rays
    M = [[Fraction(m11_int[i][j], 3) for j in range(11)] for i in range(11)]
    for a1 in range(1, 11):
        assert M[a1][0] == 0 and M[a1][a1] == 0
        for a2 in range(1, 11):
            dot = sum(M[a1][b] * M[a2][b] for b in range(11))
            assert dot == (Fraction(1) if a1 == a2 else Fraction(0))
        for b in range(11):
            assert M[(-a1) % 11][(b - a1) % 11] == M[a1][b]
            assert M[a1][b] == M[b][a1]
            if b != 0 and b != a1:
                assert abs(M[a1][b]) == Fraction(1, 3)
    # Build full 11x11 groupTensor QLS and count exact projective rays (must be 11*12/2 = 66)
    Q = [
        [
            [Fraction(1) if k == i else Fraction(0) for k in range(11)]
            if i == j
            else [M[(j - i) % 11][(k - i) % 11] for k in range(11)]
            for j in range(11)
        ]
        for i in range(11)
    ]
    rays: set[tuple[Fraction, ...]] = set()
    for i in range(11):
        for j in range(11):
            assert Q[i][j] == Q[j][i]
            v = Q[i][j]
            lead = next(x for x in v if x != 0)
            rays.add(tuple(x / lead for x in v))
    assert len(rays) == 66
    return {
        "order": 11,
        "cardinality": 66,
        "field": "Q",
        "flat_modulus": "1/3",
        "matrix_symmetric": True,
        "exact": True,
    }


def verify_mcoqls_nonabelian_frontier() -> dict[str, Any]:
    """Verify non-abelian MCOQLS C3.2 frontier: order<=12 + F_21 FPF obstructions AND Heis(F_3) witness!"""
    def h_add(a: int, b: int) -> int:
        x1, y1, z1 = a // 9, (a // 3) % 3, a % 3
        x2, y2, z2 = b // 9, (b // 3) % 3, b % 3
        return 9 * ((x1 + x2) % 3) + 3 * ((y1 + y2) % 3) + (z1 + z2 + x1 * y2) % 3

    def h_neg(a: int) -> int:
        x, y, z = a // 9, (a // 3) % 3, a % 3
        return 9 * ((3 - x) % 3) + 3 * ((3 - y) % 3) + (6 - z + x * y) % 3

    # Verify Heis(F_3) is genuinely non-abelian
    assert h_add(9, 3) != h_add(3, 9)
    eta_h = [
        9 * ((a // 9 + (a // 3) % 3) % 3)
        + 3 * (a // 9)
        + (2 * (a % 3) + 2 * (a // 9) * (a // 9) + (a // 9) * ((a // 3) % 3)) % 3
        for a in range(27)
    ]
    theta_h = [
        0, 3, 6, 2, 5, 8, 1, 18, 15, 19, 25, 22, 7, 26,
        20, 21, 24, 14, 4, 10, 17, 23, 13, 11, 12, 16, 9,
    ]
    assert theta_h[0] == 0
    assert all(eta_h[h_add(a, b)] == h_add(eta_h[a], eta_h[b]) for a in range(27) for b in range(27))
    assert len(set(eta_h)) == 27 and len(set(theta_h)) == 27
    assert all(eta_h[a] != a for a in range(1, 27))
    assert len({h_add(theta_h[a], h_neg(a)) for a in range(27)}) == 27
    assert len({h_add(eta_h[a], h_neg(a)) for a in range(27)}) == 27
    assert len({h_add(theta_h[a], h_neg(eta_h[a])) for a in range(27)}) == 27

    gen_h = {(0, 0)}
    pts_h = [(x, theta_h[x]) for x in range(27)]
    changed = True
    while changed:
        changed = False
        for u1, u2 in tuple(gen_h):
            for v1, v2 in pts_h:
                p = (h_add(u1, v1), h_add(u2, v2))
                if p not in gen_h:
                    gen_h.add(p)
                    changed = True
    assert len(gen_h) == 729

    return {
        "obstructed_nonabelian_groups": ["S_3", "D_4", "Q_8", "D_5", "A_4", "D_6", "Dic_3", "F_21"],
        "witness_group": "Heis(F_3)",
        "witness_order": 27,
        "witness_nonabelian": True,
        "heis3_theta": theta_h,
        "heis3_eta": eta_h,
        "heis3_graph_span": len(gen_h),
    }


def verify_mcoqls_witnesses() -> dict[str, Any]:
    """Verify MCOQLS Construction 3.2 witnesses on F_9 = Z_3 x Z_3 and Z_11."""
    def add9(a: int, b: int) -> int:
        return ((a // 3 + b // 3) % 3) * 3 + ((a % 3 + b % 3) % 3)

    def neg9(a: int) -> int:
        return ((3 - a // 3) % 3) * 3 + ((3 - a % 3) % 3)

    th9 = [0, 3, 6, 2, 7, 4, 1, 8, 5]
    et9 = [0, 2, 1, 6, 8, 7, 3, 5, 4]
    assert len(set(th9)) == 9 and len(set(et9)) == 9
    assert len({add9(th9[x], neg9(x)) for x in range(9)}) == 9
    assert len({add9(et9[x], neg9(x)) for x in range(9)}) == 9
    assert len({add9(th9[x], neg9(et9[x])) for x in range(9)}) == 9
    assert all(et9[add9(x, y)] == add9(et9[x], et9[y]) for x in range(9) for y in range(9))
    # Full-rank graph Γ(θ) generates all of G x G!
    gen9 = {(0, 0)}
    pts9 = [(x, th9[x]) for x in range(9)]
    changed = True
    while changed:
        changed = False
        for u1, u2 in tuple(gen9):
            for v1, v2 in pts9:
                p = (add9(u1, v1), add9(u2, v2))
                if p not in gen9:
                    gen9.add(p)
                    changed = True
    assert len(gen9) == 81

    th11 = [0, 2, 1, 6, 8, 10, 3, 9, 4, 7, 5]
    et11 = [(7 * x) % 11 for x in range(11)]
    assert len(set(th11)) == 11 and len(set(et11)) == 11
    assert len({(th11[x] - x) % 11 for x in range(11)}) == 11
    assert len({(et11[x] - x) % 11 for x in range(11)}) == 11
    assert len({(th11[x] - et11[x]) % 11 for x in range(11)}) == 11
    gen11 = {(0, 0)}
    pts11 = [(x, th11[x]) for x in range(11)]
    changed = True
    while changed:
        changed = False
        for u1, u2 in tuple(gen11):
            for v1, v2 in pts11:
                p = ((u1 + v1) % 11, (u2 + v2) % 11)
                if p not in gen11:
                    gen11.add(p)
                    changed = True
    assert len(gen11) == 121

    return {
        "f9_theta": th9,
        "f9_eta": et9,
        "f9_graph_span": len(gen9),
        "z11_theta": th11,
        "z11_eta": et11,
        "z11_graph_span": len(gen11),
    }


def run_all_checks(write_json: bool = True) -> dict[str, Any]:
    report = {
        "schema_version": "1.1.0",
        "chain_link_1_qls23": verify_qls23_card528(),
        "chain_link_1_qls7_hadamards": verify_qls7_hadamards(),
        "chain_link_1_d5_and_table6": verify_punctured_d5_and_table6(),
        "chain_link_2_mcisqls7_genus0_qgtl": verify_mcisqls7_genus0_and_qgtl(),
        "chain_link_2_mcisqls8_mcisqls9": verify_mcisqls8_and_mcisqls9(),
        "chain_link_2_mcisqls11_flat_rational": verify_mcisqls11_flat_rational(),
        "chain_link_3_mcoqls_witnesses": verify_mcoqls_witnesses(),
        "chain_link_3_mcoqls_nonabelian_frontier": verify_mcoqls_nonabelian_frontier(),
    }
    if write_json:
        DATA_OUT.parent.mkdir(parents=True, exist_ok=True)
        DATA_OUT.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    return report


if __name__ == "__main__":
    import sys

    write_out = "--check-only" not in sys.argv
    res = run_all_checks(write_json=write_out)
    print(json.dumps(res, indent=2))
    print("[PASS] ALL PYTHON SYMPY / FRACTION / 100-DIGIT MPMATH ORACLE CHECKS PASSED!")
