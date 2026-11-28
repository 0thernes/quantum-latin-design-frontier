<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Versioning, Deprecation & Upgrade Policy (`UPGRADING.md`)

This project follows **Semantic Versioning 2.0.0** (`MAJOR.MINOR.PATCH`), with [`VERSION`](VERSION) as the single authoritative version string mirrored by [`pyproject.toml`](pyproject.toml), [`native/rust/Cargo.toml`](native/rust/Cargo.toml), [`CITATION.cff`](CITATION.cff), and [`CHANGELOG.md`](CHANGELOG.md).

## 1. Compatibility & Contract Guarantees

1. **Formal Statement Contract (`lean/Challenge.lean`, `lean/PalomarChallenge.lean`):**
   - Existing theorem names and statement signatures are **immutable within a major version** (`1.x.y`).
   - New theorems may be added in minor releases (`1.1.0`, etc.) without weakening or renaming existing `v1.0.0` statements.
   - Any breaking change to an algebraic definition or theorem signature requires a major version bump (`2.0.0`) plus a formal entry in [`ERRATA.md`](ERRATA.md).
2. **Oracle Data Schema (`data/witnesses.json`):**
   - Carries an explicit `"schema_version": "1.1.0"` key (backward-compatible additive upgrade from `"1.0.0"`).
   - Additive fields preserve backward compatibility within `1.x.y`; removals or type changes increment the schema major version.
3. **Python Package (`qldf`):**
   - Public verification entry point `qldf.oracle.run_all_checks(write_json: bool = True)` remains stable across `1.x.y`.

## 2. Upgrading from Earlier Releases

- **`v1.0.0` → `v1.1.0`:** Strictly backward-compatible minor upgrade. All 15 `v1.0.0` Lean theorem names and statement signatures in `Challenge.lean` / `Solution.lean` remain unchanged; `v1.1.0` adds `theorem_mcisqls_11_flat`, `theorem_mcoqls_nonabelian_frontier`, `NonVacuity.nonvacuity_d5_card_11`, additive fields in `data/witnesses.json`, and `submission/` archival packets.
- **`v1.0.0`:** Initial frozen release; no prior version migrations required.
- When upgrading, verify clean-state hashes with `sha256sum -c MANIFEST.sha256` and re-run `just reproduce`.
