<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Security Policy

## Reporting a Vulnerability or Soundness Defect

If you discover a mathematical soundness flaw, formalization fidelity discrepancy,
DRAT certificate defect, or security vulnerability in any verification script,
native engine, or build workflow in this repository, please report it directly:

- **Contact:** Alexander Stephen Donahue (`0_0@0thernes.art`)
- **Public Issue Tracker:** <https://github.com/0thernes/quantum-latin-design-frontier/issues>

### Scope

1. **Formal Proof Integrity:** Any hidden assumption, unintended `sorry`, non-standard axiom,
   or mismatch between `Challenge.lean` and the published mathematical definitions (`arXiv:2607.19969v2`,
   `arXiv:2609.24653v1`, `arXiv:2609.29070v1`).
2. **Native & Symbolic Oracles:** Memory safety issues in C11/C++20/NASM/Zig verifiers,
   DRAT verification bypasses in `native/rust`, or floating-point rounding defects.
3. **Supply-Chain & CI Integrity:** Pinned toolchain integrity (`lean-toolchain`), SHA-256
   manifest verification (`MANIFEST.sha256`), and RFC 3161 / OpenTimestamps receipts.

### Response Target

All reports are acknowledged within 72 hours. Confirmed mathematical or verification defects
are documented transparently in [`ERRATA.md`](ERRATA.md) and corrected directly on `main`.
