<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Replication Guide (`REPLICATION.md`)

Every mathematical theorem, certificate, simulation, figure, and frozen PDF in this
repository can be independently replicated from scratch using the exact commands below.

## 1. Prerequisites

- **Lean 4.35.0** via `elan` (auto-selected by [`lean/lean-toolchain`](lean/lean-toolchain), zero Mathlib download).
- **Python 3.11+** (`sympy`, `mpmath`, `numpy`, `matplotlib`, `python-sat`, `pytest`, `hypothesis`, `jsonschema`, `pyyaml`).
- **Rust 1.80+** (`cargo`), **Zig 0.14–0.17** (`zig`), **GCC/G++ 13+** (`C11`/`C++20`), **NASM 2.16+** (`nasm`).
- **Tectonic** (`tectonic`) for zero-overfull AMS-LaTeX PDF compilation.
- *Optional Tsotchke engines:* **Eshkol v1.3.6+** (`eshkol-run`) and **Moonlab** (`libquantumsim`).

## 2. Layer 1 — Lean 4.35.0 6-Kernel Proof Verification

```bash
cd lean
lake build --wfail
lake env lean VerifyAxioms.lean
lake env leanchecker --fresh Solution
# On Linux (full bubblewrap sandbox):
lake comparator --config comparator.json --paranoid
# On Windows (no bwrap):
lake comparator --config comparator.json --paranoid --inadvisably-no-sandbox
```

Expected result: zero warnings, zero errors, every theorem strictly within
`[propext, Classical.choice, Quot.sound]`, and all 6 kernels (`lean`, `leanchecker`,
`lean4lean`, `nanoda_bin`, `con-leche`, `con-ron`) accept all 17 headline theorems.

## 3. Layer 2 & 3 — Native, Assembly & Tsotchke Differential Oracles

```bash
# 1. NASM x86-64 Assembly + C11 (Windows: -f win64 -DWIN64; Linux: -f elf64)
nasm -f elf64 native/asm/qldf_dot.asm -o native/bin/qldf_dot.o
gcc -O3 -std=c11 -Wall -Wextra -DUSE_NASM_ASM native/c/qldf_verify.c native/bin/qldf_dot.o -o native/bin/qldf_c_verify
./native/bin/qldf_c_verify

# 2. C++20 exact Ring8 Z[i,sqrt(5),sqrt(6)] & Gaussian Z[i] verifier
g++ -O3 -std=c++20 -Wall -Wextra native/cpp/qldf_verify.cpp -o native/bin/qldf_cpp_verify
./native/bin/qldf_cpp_verify

# 3. QGTL Fubini-Study metric & QRNG CHSH Bell + 10k mutant fuzzer
gcc -O3 -std=c11 -Wall -Wextra native/c/qgtl_manifold.c -lm -o native/bin/qgtl_manifold && ./native/bin/qgtl_manifold
gcc -O3 -std=c11 -Wall -Wextra native/c/qrng_search.c -lm -o native/bin/qrng_search && ./native/bin/qrng_search

# 4. Zig 128-bit exact verifier & unit tests
cd native/zig && zig build test && zig build run && cd ../..

# 5. Safe Rust (#![forbid(unsafe_code)]) oracle + independent RUP/RAT DRAT verifier
cd native/rust && cargo test --release && cargo run --release && cd ../..

# 6. Eshkol v1.3.6-evolve forward-mode AD (optional if eshkol-run installed)
eshkol-run -r eshkol/mcisqls7_manifold.esk
```

## 4. Layer 4 — Python Symbolic / 100-Digit Oracle, DRAT Export, Tests & Figures

```bash
python -m venv .venv
# Activate .venv (Windows: .venv\Scripts\Activate.ps1; Linux: source .venv/bin/activate)
pip install -e ".[dev]"
python -m qldf.oracle
python scripts/export_drat.py
cd native/rust && cargo run --release && cd ../..
pytest
python scripts/generate_figures.py
python scripts/check_citations.py
python scripts/check_readme_axioms.py
```

## 5. Layer 5 — AMS-LaTeX White Paper & Cryptographic Manifest

```bash
cd paper && tectonic -X compile main.tex --outdir build --keep-intermediates && cd ..
# Verify SHA-256 manifests:
sha256sum -c MANIFEST.sha256
sha256sum -c data/MANIFEST.sha256
```

## 6. Replication Log

Independent third-party replications are welcome! Please open a GitHub Issue with the `replication` label reporting your platform, commit SHA, commands run, and observed output.

| Date | Replicator | Scope | Platform | Verdict | Notes |
| --- | --- | --- | --- | --- | --- |
| 2026-11-27 | Alexander Stephen Donahue (author clean-room check) | Full 6-kernel Lean 4.35.0, all 9 polyglot/Tsotchke engines, 9/9 Safe Rust DRAT proofs, Tectonic PDF, manifests | Windows 11 x86-64 + GitHub Actions `ubuntu-latest` / `windows-latest` / `macos-latest` | **PASS** | Author self-replication (external third-party replications pending). |

