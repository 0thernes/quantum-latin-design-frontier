# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
# Unified task runner for Quantum Latin Design Frontier (Build Standard v1.2.0 A31/A36/B01)

set shell := ["pwsh", "-NoProfile", "-Command"]

# Clean-clone full end-to-end reproduction pipeline (B01)
reproduce: verify-lean verify-rust verify-zig verify-python lint

# Build and verify all 17 Lean 4.35.0 headline theorems + axiom audit + 6-kernel comparator
verify-lean:
    cd lean && lake build --wfail && lake env lean VerifyAxioms.lean && lake env leanchecker --fresh Solution && lake comparator --config comparator.json --paranoid --inadvisably-no-sandbox

# Run Safe Rust exact differential oracle + independent 9/9 DRAT certificate verifier
verify-rust:
    cd native/rust && cargo clippy --all-targets && cargo test --release && cargo run --release

# Run Zig 128-bit exact differential oracle & unit tests
verify-zig:
    cd native/zig && zig build test && zig build run

# Run Eshkol v1.3.6-evolve forward-mode AD manifold verification
verify-eshkol:
    eshkol-run -r eshkol/mcisqls7_manifold.esk

# Run Python SymPy/Fraction/100-digit mpmath oracle + pytest/Hypothesis suite
verify-python:
    .venv/Scripts/python -m qldf.oracle --check-only && .venv/Scripts/pytest && .venv/Scripts/python scripts/check_readme_axioms.py

# Static analysis & strict type/lint checks (B17/B18)
lint:
    .venv/Scripts/ruff check python scripts tests examples && cd native/rust && cargo check --all-targets

# Compile C11/C++20 verifiers with ASan + UBSan sanitizers on Linux/Clang/GCC (B16)
sanitizers:
    gcc -O1 -g -std=c11 -Wall -Wextra -fsanitize=address,undefined native/c/qldf_verify.c -o native/bin/qldf_c_asan && ./native/bin/qldf_c_asan

# Export CaDiCaL DRAT UNSAT certificates and verify all of them in Safe Rust
verify-drat:
    .venv/Scripts/python scripts/export_drat.py && cd native/rust && cargo run --release

# Compile AMS-LaTeX white paper via Tectonic
build-paper:
    New-Item -ItemType Directory -Force -Path paper/build | Out-Null; Set-Location paper; tectonic -X compile main.tex --outdir build --keep-intermediates

# Trigger GitHub Pages blueprint deployment workflow (A36)
deploy:
    gh workflow run ci.yml --ref main

# Roll back GitHub Pages deployment to a prior verified git tag (A36)
rollback tag:
    git checkout {{tag}} -- blueprint/index.html && git commit -m "rollback: restore blueprint from {{tag}}" && git push origin main

# Run full local verification pipeline
verify: reproduce
