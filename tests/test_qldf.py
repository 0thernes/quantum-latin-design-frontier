# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Comprehensive pytest + Hypothesis property & adversarial test suite for QLDF."""

from __future__ import annotations

import json
from fractions import Fraction
from pathlib import Path

import pytest
from hypothesis import given, settings
from hypothesis import strategies as st
from qldf.oracle import (
    run_all_checks,
    verify_mcisqls7_genus0_and_qgtl,
    verify_mcisqls8_and_mcisqls9,
    verify_mcisqls11_flat_rational,
    verify_mcoqls_nonabelian_frontier,
    verify_mcoqls_witnesses,
    verify_punctured_d5_and_table6,
    verify_qls7_hadamards,
    verify_qls23_card528,
)

ROOT = Path(__file__).resolve().parent.parent


def test_qls23_card528_exact() -> None:
    res = verify_qls23_card528()
    assert res["order"] == 23
    assert res["cardinality"] == 528
    assert res["second_factor"] == "unstarred_B23_sigma"
    assert res["exact"] is True


def test_qls7_hadamards_exact() -> None:
    res = verify_qls7_hadamards()
    assert res["qls7_b7_card"] == 41
    assert res["qls7_p7_card"] == 45


def test_punctured_d5_and_table6_101() -> None:
    res = verify_punctured_d5_and_table6()
    assert res["d5_11_symbolic_exact"] is True
    assert res["d5_11_norm_b_sq_over_Q"] == "-1/5"
    assert res["d5_11_ray_cardinality"] == 11
    assert res["d5_20_exact_algebra"]["exact_symbolic"] is True
    assert res["d5_20_exact_algebra"]["ray_cardinality"] == 20
    assert res["d5_20_exact_algebra"]["orthogonal_pairs"] == 70
    assert res["d5_20_exact_algebra"]["overlap_one_third_pairs"] == 120
    assert res["d5_20_unimodular_err_100dps"] < 1e-90
    assert res["d5_20_orth_err_100dps"] < 1e-90
    assert res["d5_20_ray_cardinality"] == 20
    assert res["d5_20_min_projective_separation"] > 0.4226
    assert res["table6_closed"]["total"] == 101


def test_d5_20_degenerate_4ray_boundary_case() -> None:
    """Confirm that Lean's theorem_d5_card_20 phase hypotheses alone admit a 4-ray degenerate solution (h=1, hd=z^4)."""
    import cmath

    z = cmath.exp(2j * cmath.pi / 5)
    mult5 = [1, 2, 4, 3]
    inv_mult5 = [0, 1, 3, 2]
    h = [1 + 0j] * 4
    hd = [z**4] * 4
    c_h = [sum((1j ** ((k * j) % 4)) * h[j] for j in range(4)) / 4 for k in range(4)]
    c_hd = [sum((1j ** ((k * j) % 4)) * hd[j] for j in range(4)) / 4 for k in range(4)]
    for k in range(4):
        assert abs(z ** (5 - mult5[k]) * c_h[k] - c_hd[k]) < 1e-14
    p_vec = [z ** mult5[r] for r in range(4)]
    v_mat = [[c_h[(inv_mult5[d] + r) % 4] for r in range(4)] for d in range(4)]
    vecs = [
        [(p_vec[r] ** i) * v_mat[((j + 5 - i) % 5) - 1][r] for r in range(4)]
        for i in range(5)
        for j in range(5)
        if i != j
    ]
    reps: list[list[complex]] = []
    for vec in vecs:
        if not any(abs(abs(sum(rep[r].conjugate() * vec[r] for r in range(4))) - 1.0) < 1e-12 for rep in reps):
            reps.append(vec)
    assert len(reps) == 4


def test_mcisqls7_quick_example_rejects_excluded_integers() -> None:
    """Confirm integer exclusions t in {0, 1, -1} are enforced in examples/quick_verify_mcisqls7.py."""
    import importlib.util

    spec = importlib.util.spec_from_file_location("quick_verify_mcisqls7", ROOT / "examples" / "quick_verify_mcisqls7.py")
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    for bad in (0, 1, -1):
        with pytest.raises(ValueError):
            mod.verify_mcisqls7_at(Fraction(bad))
    mod.verify_mcisqls7_at(Fraction(3))


def test_mcisqls7_genus0_and_qgtl_exact() -> None:
    res = verify_mcisqls7_genus0_and_qgtl()
    assert res["genus"] == 0
    assert res["formula_g_tt"] == "4 / (2*t^2 - t + 1)^2"
    assert res["berry_connection"] == "0"
    assert res["geodesic_arc_length_exact"] == "4*pi/sqrt(7)"
    assert res["quadrature_error_100dps"] < 1e-90


def test_mcisqls8_and_mcisqls9_exact() -> None:
    res = verify_mcisqls8_and_mcisqls9()
    assert res["mcisqls8_exact_sympy"] is True
    assert res["mcisqls8_cardinality"] == 36
    assert all(abs(s - 3.0) < 1e-12 for s in res["mcisqls8_tripartite_entropies_bits"])
    assert res["mcisqls9_exact_sympy"] is True
    assert res["mcisqls9_cardinality"] == 45


def test_mcoqls_witnesses_f9_z11() -> None:
    res = verify_mcoqls_witnesses()
    assert res["f9_graph_span"] == 81
    assert res["z11_graph_span"] == 121


def test_mcisqls11_flat_rational_exact() -> None:
    res = verify_mcisqls11_flat_rational()
    assert res["order"] == 11
    assert res["cardinality"] == 66
    assert res["flat_modulus"] == "1/3"
    assert res["matrix_symmetric"] is True
    assert res["exact"] is True


def test_mcoqls_nonabelian_frontier_heis3() -> None:
    res = verify_mcoqls_nonabelian_frontier()
    assert res["witness_group"] == "Heis(F_3)"
    assert res["witness_order"] == 27
    assert res["witness_nonabelian"] is True
    assert res["heis3_graph_span"] == 729
    assert len(res["obstructed_nonabelian_groups"]) == 8


def test_adversarial_mutation_kills_mcisqls11() -> None:
    """Negative test: flipping ANY single +-1/3 sign in M11 breaks ONB (90/90 mutants killed)."""
    m11 = [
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
    mutants = 0
    for r in range(1, 11):
        for c in range(1, 11):
            if m11[r][c] == 0:
                continue
            mutants += 1
            mut = [row[:] for row in m11]
            mut[r][c] = -mut[r][c]
            still_orth = all(
                sum(mut[i][k] * mut[j][k] for k in range(11)) == (9 if i == j else 0)
                for i in range(1, 11)
                for j in range(1, 11)
            )
            assert not still_orth, f"M11 mutant at ({r},{c}) escaped!"
    assert mutants == 90


@given(
    num=st.integers(min_value=-50, max_value=50),
    den=st.integers(min_value=1, max_value=30),
)
@settings(max_examples=120)
def test_property_genus0_rational_curve_all_rationals(num: int, den: int) -> None:
    """Property test: EVERY rational t != 0, +-1 yields an EXACT rational MCISQLS(7)!"""
    t = Fraction(num, den)
    if t in (Fraction(0), Fraction(1), Fraction(-1)):
        return
    D = 2 * t * t - t + 1
    assert D > 0
    a, b, c = t * (t - 1) / D, (t - 1) / D, t * (t + 1) / D
    assert 3 * a * a + b * b + c * c == 1
    assert (a - b) * c == a * (a + b)
    assert a != 0 and b != 0 and c != 0


def test_adversarial_mutation_kills_mcisqls7() -> None:
    """Negative test: flipping ANY single nonzero entry sign in M7(2/7, 1/7, 6/7) breaks ONB."""
    a, b, c = Fraction(2, 7), Fraction(1, 7), Fraction(6, 7)
    pat = [
        [0, 0, 0, 0, 0, 0, 0],
        [0, 0, 1, -2, -1, 3, 1],
        [0, 1, 0, -3, -1, -1, 2],
        [0, -2, 3, 0, 1, -1, 1],
        [0, 1, -1, 1, 0, -2, 3],
        [0, -3, -1, -1, 2, 0, 1],
        [0, 1, -2, -1, 3, 1, 0],
    ]
    mp7 = {0: Fraction(0), 1: a, -1: -a, 2: b, -2: -b, 3: c, -3: -c}
    M = [[mp7[pat[i][j]] for j in range(7)] for i in range(7)]
    mutants_tested = 0
    for r in range(1, 7):
        for col in range(1, 7):
            if M[r][col] == 0:
                continue
            mutants_tested += 1
            M_mut = [row[:] for row in M]
            M_mut[r][col] = -M_mut[r][col]
            still_onb = all(
                sum(M_mut[i][k] * M_mut[j][k] for k in range(7)) == (1 if i == j else 0)
                for i in range(1, 7)
                for j in range(1, 7)
            )
            assert not still_onb, f"Mutant at ({r},{col}) escaped!"
    assert mutants_tested == 30


def test_deterministic_oracle_output() -> None:
    """Determinism test: two back-to-back runs produce byte-identical JSON."""
    r1 = json.dumps(run_all_checks(write_json=False), sort_keys=True)
    r2 = json.dumps(run_all_checks(write_json=False), sort_keys=True)
    assert r1 == r2


def test_drat_certificates_present_and_nonempty() -> None:
    summary_path = ROOT / "certificates" / "summary.json"
    if not summary_path.exists():
        pytest.skip("certificates/summary.json not generated yet")
    data = json.loads(summary_path.read_text(encoding="utf-8"))
    unsat_groups = {r["group"] for r in data if r["status"] == "UNSAT"}
    for required in ("Z_3", "Z_4", "Z_2 x Z_2", "Z_5", "Z_6", "Z_8"):
        assert required in unsat_groups
