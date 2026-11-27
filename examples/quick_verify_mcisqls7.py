# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Standalone quickstart example: construct & verify an exact rational MCISQLS(7) for any t in Q \\ {0, +-1}."""

from __future__ import annotations

import sys
from fractions import Fraction


def verify_mcisqls7_at(t: Fraction) -> None:
    if t in (Fraction(0), Fraction(1), Fraction(-1)):
        raise ValueError("t must not be in {0, 1, -1}")
    D = 2 * t * t - t + 1
    a, b, c = t * (t - 1) / D, (t - 1) / D, t * (t + 1) / D
    pat = [
        [0, 0, 0, 0, 0, 0, 0],
        [0, 0, 1, -2, -1, 3, 1],
        [0, 1, 0, -3, -1, -1, 2],
        [0, -2, 3, 0, 1, -1, 1],
        [0, 1, -1, 1, 0, -2, 3],
        [0, -3, -1, -1, 2, 0, 1],
        [0, 1, -2, -1, 3, 1, 0],
    ]
    lut = {0: Fraction(0), 1: a, -1: -a, 2: b, -2: -b, 3: c, -3: -c}
    M = [[lut[pat[i][j]] for j in range(7)] for i in range(7)]
    for i in range(1, 7):
        for j in range(1, 7):
            dot = sum(M[i][k] * M[j][k] for k in range(7))
            assert dot == (1 if i == j else 0), f"ONB failure at ({i},{j}): {dot}"
    g_tt = Fraction(4, 1) / (D * D)
    print(f"[PASS] Exact rational MCISQLS(7) at t = {t}:")
    print(f"       (a, b, c) = ({a}, {b}, {c})")
    print(f"       3a^2 + b^2 + c^2 = {3*a*a + b*b + c*c}")
    print(f"       Exact Fubini-Study metric g_tt({t}) = {g_tt} ({float(g_tt):.10f})")


if __name__ == "__main__":
    arg = Fraction(sys.argv[1]) if len(sys.argv) > 1 else Fraction(2)
    verify_mcisqls7_at(arg)
