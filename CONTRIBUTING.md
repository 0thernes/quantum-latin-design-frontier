<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Contributing

Contributions that strengthen mathematical verification, extend formal proofs to
new orders, add independent checkers, or fix typos are warmly welcomed.

## Standards

1. **Zero `sorry`, zero custom axioms:** Any Lean 4 contribution must pass
   `lake build --wfail`, `lake env lean VerifyAxioms.lean` (axioms strictly within
   `[propext, Classical.choice, Quot.sound]`), and `lake comparator --config comparator.json --paranoid`.
2. **Literal statement fidelity:** Every formalized theorem must match its
   published mathematical statement verbatim and be documented in
   [`docs/STATEMENT_FIDELITY.md`](docs/STATEMENT_FIDELITY.md).
3. **REUSE SPDX headers:** Every source file carries `# SPDX-License-Identifier: Apache-2.0`
   (code) or `<!-- SPDX-License-Identifier: CC-BY-4.0 -->` (prose/docs).
4. **No committed binaries or build caches:** Keep `lean/.lake/`, `native/bin/`,
   `native/rust/target/`, `paper/build/`, and `.venv/` out of git.

## Workflow

- Open an issue describing the mathematical finding, counterexample, or improvement.
- Run `just verify` (or the individual commands in [`REPLICATION.md`](REPLICATION.md)) to check
  your changes locally.
- Note: Per Build Standard v1.2.0 Hard Rule R1/R2, CI is report-only and maintainer
  updates push directly to `main` without blocking hooks.
