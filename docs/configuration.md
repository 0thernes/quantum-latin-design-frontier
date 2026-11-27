<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Environment & Configuration Reference (`docs/configuration.md`)

All verification engines in **Quantum Latin Design Frontier** run 100% locally and offline with **zero API keys, zero telemetry, and zero secrets** (except optional live citation checks against public `export.arxiv.org` and `api.crossref.org` endpoints, and public RFC 3161 / OpenTimestamps timestamping).

## 1. Pinned Toolchains

| Component | Pin File | Exact Version / Requirement |
| --- | --- | --- |
| Lean 4 + 6-kernel comparator | [`lean/lean-toolchain`](../lean/lean-toolchain), [`lean/lake-manifest.json`](../lean/lake-manifest.json) | `leanprover/lean4:v4.35.0` (0 Mathlib deps) |
| Safe Rust DRAT & Oracle | [`native/rust/Cargo.toml`](../native/rust/Cargo.toml), [`native/rust/Cargo.lock`](../native/rust/Cargo.lock) | Rust 1.80+ (`#![forbid(unsafe_code)]`) |
| Zig Exact Oracle | [`native/zig/build.zig`](../native/zig/build.zig) | Zig `0.14.0`–`0.17.0` |
| C11 / C++20 / NASM ASM | [`native/asm/qldf_dot.asm`](../native/asm/qldf_dot.asm) | GCC/G++ 13+ or Clang 17+, NASM 2.16+ (`-f elf64` on Linux, `-f win64 -DWIN64` on Windows) |
| Python Symbolic / 100-digit Oracle | [`pyproject.toml`](../pyproject.toml) | Python 3.11–3.14 inside repo-local `.venv/` |
| LaTeX Manuscript Compiler | [`paper/main.tex`](../paper/main.tex) | Tectonic 0.15+ |
| Optional Tsotchke Engines | [`eshkol/`](../eshkol/), [`native/c/moonlab_verify.c`](../native/c/moonlab_verify.c) | Eshkol `v1.3.6-evolve`, Moonlab `libquantumsim` |

## 2. Optional Environment Variables (`.env.example`)

| Variable | Default | Purpose |
| --- | --- | --- |
| `MOONLAB_LIB_DIR` | *(empty)* | Directory containing `libquantumsim.dll` / `libquantumsim.so` when building `moonlab_verify.c` locally. |
| `ESHKOL_BIN` | `eshkol-run` | Explicit path to `eshkol-run` if not on system `PATH`. |
| `QLDF_CHECK_ONLY` | `0` | Pass `--check-only` to `python -m qldf.oracle` to verify without rewriting `data/witnesses.json`. |

## 3. Palomar 6-Kernel Comparator Configuration

[`lean/comparator.json`](../lean/comparator.json) defines the exact interface checked by `lake comparator --config comparator.json --paranoid`:

- `challenge_module`: `PalomarChallenge` (190-line statement contract)
- `solution_module`: `PalomarSolution` (verified proof suite)
- `theorem_names`: all 15 headline theorems across Chain Links 1, 2, and 3
- `permitted_axioms`: `["propext", "Classical.choice", "Quot.sound"]` (strictly disallowing `sorryAx` and `Lean.ofReduceBool`).
