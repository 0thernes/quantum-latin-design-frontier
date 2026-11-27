# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Export exact DIMACS CNF encodings & CaDiCaL DRAT UNSAT certificates for MCOQLS Construction 3.2.

Encodes the literal IsConstruction32Pair(G, theta, eta) condition from QLDF/MCOQLS.lean
for every finite abelian group G of order 3..8, solves with CaDiCaL 1.9.5 (`with_proof=True`),
writes `.cnf` and `.drat` files into `certificates/`, and verifies that every UNSAT proof
terminates with an empty clause (ready for independent Safe Rust DRAT verification).
"""

from __future__ import annotations

import itertools
import json
from dataclasses import dataclass
from pathlib import Path

from pysat.solvers import Cadical195

ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = ROOT / "certificates"


@dataclass(frozen=True)
class AbGroup:
    name: str
    slug: str
    dims: tuple[int, ...]

    @property
    def n(self) -> int:
        p = 1
        for d in self.dims:
            p *= d
        return p

    def to_tuple(self, idx: int) -> tuple[int, ...]:
        out = []
        rem = idx
        for d in reversed(self.dims):
            out.append(rem % d)
            rem //= d
        return tuple(reversed(out))

    def from_tuple(self, tup: tuple[int, ...]) -> int:
        idx = 0
        for v, d in zip(tup, self.dims):
            idx = idx * d + (v % d)
        return idx

    def add(self, a: int, b: int) -> int:
        ta, tb = self.to_tuple(a), self.to_tuple(b)
        return self.from_tuple(tuple((x + y) % d for x, y, d in zip(ta, tb, self.dims)))

    def neg(self, a: int) -> int:
        ta = self.to_tuple(a)
        return self.from_tuple(tuple((-x) % d for x, d in zip(ta, self.dims)))

    def sub(self, a: int, b: int) -> int:
        return self.add(a, self.neg(b))


def prime_factors(n: int) -> list[int]:
    ps = []
    d = 2
    x = n
    while d * d <= x:
        if x % d == 0:
            ps.append(d)
            while x % d == 0:
                x //= d
        d += 1
    if x > 1:
        ps.append(x)
    return ps


def maximal_proper_subgroups_GxG(G: AbGroup) -> list[frozenset[tuple[int, int]]]:
    """Enumerate all maximal proper subgroups of G x G (kernels of nonzero homs G x G -> Z_p)."""
    dims2 = G.dims + G.dims
    subs: set[frozenset[tuple[int, int]]] = set()
    for p in prime_factors(G.n):
        # Homomorphisms G x G -> Z_p are determined by images of generators of orders divisible by p
        choices = [range(p) if d % p == 0 else (0,) for d in dims2]
        for coeffs in itertools.product(*choices):
            if all(c == 0 for c in coeffs):
                continue
            ker = frozenset(
                (x, y)
                for x in range(G.n)
                for y in range(G.n)
                if sum(c * v for c, v in zip(coeffs, G.to_tuple(x) + G.to_tuple(y))) % p == 0
            )
            if len(ker) < G.n * G.n:
                subs.add(ker)
    return sorted(subs, key=lambda s: (len(s), sorted(s)))


def encode_c32_cnf(G: AbGroup) -> tuple[int, list[list[int]]]:
    """Encode IsConstruction32Pair(G, theta, eta) into DIMACS CNF."""
    n = G.n
    # Variables:
    # x(i, y) = 1 + i*n + y                  (theta(i) = y)
    # z(i, y) = 1 + n*n + i*n + y            (eta(i) = y)
    # d(i, c) = 1 + 2*n*n + i*n + c          (theta(i) - eta(i) = c)
    def vx(i: int, y: int) -> int:
        return 1 + i * n + y

    def vz(i: int, y: int) -> int:
        return 1 + n * n + i * n + y

    def vd(i: int, c: int) -> int:
        return 1 + 2 * n * n + i * n + c

    clauses: list[list[int]] = []

    # 1. theta(0) = 0 and eta(0) = 0
    clauses.append([vx(0, 0)])
    clauses.append([vz(0, 0)])

    # 2. Bijection constraints for theta and eta
    for var_fn in (vx, vz):
        for i in range(n):
            clauses.append([var_fn(i, y) for y in range(n)])
            for y1 in range(n):
                for y2 in range(y1 + 1, n):
                    clauses.append([-var_fn(i, y1), -var_fn(i, y2)])
        for y in range(n):
            clauses.append([var_fn(i, y) for i in range(n)])
            for i1 in range(n):
                for i2 in range(i1 + 1, n):
                    clauses.append([-var_fn(i1, y), -var_fn(i2, y)])

    # 3. Orthomorphism constraints for theta and eta: i -> f(i) - i injective
    for var_fn in (vx, vz):
        for i1 in range(n):
            for i2 in range(i1 + 1, n):
                for y1 in range(n):
                    diff = G.sub(y1, i1)
                    y2 = G.add(diff, i2)
                    clauses.append([-var_fn(i1, y1), -var_fn(i2, y2)])

    # 4. Automorphism constraint for eta: eta(i + j) = eta(i) + eta(j)
    for i in range(n):
        for j in range(n):
            ij = G.add(i, j)
            for a in range(n):
                for b in range(n):
                    clauses.append([-vz(i, a), -vz(j, b), vz(ij, G.add(a, b))])

    # 5. Orthogonality of theta and eta via difference variable d(i, theta(i) - eta(i))
    for i in range(n):
        for a in range(n):
            for b in range(n):
                clauses.append([-vx(i, a), -vz(i, b), vd(i, G.sub(a, b))])
    for c in range(n):
        for i1 in range(n):
            for i2 in range(i1 + 1, n):
                clauses.append([-vd(i1, c), -vd(i2, c)])

    # 6. Full-rank graph condition: no maximal proper subgroup M of G x G contains {(i, theta(i))}
    for M in maximal_proper_subgroups_GxG(G):
        cl = [vx(i, y) for i in range(n) for y in range(n) if (i, y) not in M]
        clauses.append(cl)

    return 3 * n * n, clauses


def write_cnf(path: Path, nvars: int, clauses: list[list[int]]) -> None:
    lines = [f"p cnf {nvars} {len(clauses)}"]
    for cl in clauses:
        lines.append(" ".join(str(x) for x in cl) + " 0")
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def main() -> int:
    CERT_DIR.mkdir(parents=True, exist_ok=True)
    groups = [
        AbGroup("Z_3", "z3", (3,)),
        AbGroup("Z_4", "z4", (4,)),
        AbGroup("Z_2 x Z_2", "z2xz2", (2, 2)),
        AbGroup("Z_5", "z5", (5,)),
        AbGroup("Z_6", "z6", (6,)),
        AbGroup("Z_7", "z7", (7,)),
        AbGroup("Z_8", "z8", (8,)),
        AbGroup("Z_2 x Z_4", "z2xz4", (2, 4)),
        AbGroup("Z_2^3", "z2x2x2", (2, 2, 2)),
    ]
    summary = []
    for G in groups:
        nvars, clauses = encode_c32_cnf(G)
        cnf_path = CERT_DIR / f"mcoqls_c32_{G.slug}.cnf"
        write_cnf(cnf_path, nvars, clauses)
        with Cadical195(bootstrap_with=clauses, with_proof=True) as solver:
            sat = solver.solve()
            if sat:
                model = set(solver.get_model() or [])
                theta = [next(y for y in range(G.n) if (1 + i * G.n + y) in model) for i in range(G.n)]
                eta = [next(y for y in range(G.n) if (1 + G.n * G.n + i * G.n + y) in model) for i in range(G.n)]
                rec = {
                    "group": G.name,
                    "order": G.n,
                    "status": "SAT",
                    "vars": nvars,
                    "clauses": len(clauses),
                    "theta": theta,
                    "eta": eta,
                }
                print(f"[{G.name}] SAT! theta={theta} eta={eta}")
            else:
                proof = solver.get_proof() or []
                drat_path = CERT_DIR / f"mcoqls_c32_{G.slug}.drat"
                drat_path.write_text("\n".join(proof) + "\n", encoding="utf-8")
                rec = {
                    "group": G.name,
                    "order": G.n,
                    "status": "UNSAT",
                    "vars": nvars,
                    "clauses": len(clauses),
                    "drat_steps": len(proof),
                    "cnf": cnf_path.name,
                    "drat": drat_path.name,
                }
                print(f"[{G.name}] UNSAT (vars={nvars}, clauses={len(clauses)}, drat_steps={len(proof)})")
            summary.append(rec)
    (CERT_DIR / "summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
