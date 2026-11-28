<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# External Archival & Platform Submission Checklist (`v1.1.0`)

All submission artifacts in `submission/` and `dist/` are **locally built, clean-room verified,
and SHA-256 indexed**, ready for manual human review, legal attestation, and upload.

> **Governance & Policy Notice:** External platform uploads, legal CLA signatures, human
> authorship/AI-assistance attestations, and anti-bot challenges are performed directly by the
> human author (**Alexander Stephen Donahue**, ORCID `0009-0006-8168-9648`) in a logged-in
> browser — never bypassed or forged.

---

## 1. Zenodo Deposit (DOI Minting)

- **URL:** `https://zenodo.org/uploads/new`
- **Files to upload:**
  1. `dist/Donahue_2026_quantum_latin_design_frontier.pdf` (frozen AMS-LaTeX preprint)
  2. `dist/arxiv_submission.tar.gz` (clean-room LaTeX source bundle)
  3. `submission/palomar_bundle.tar.gz` (minimal self-contained Lean 4.35.0 6-kernel verification archive)
- **Metadata reference:** Copy directly from [`submission/zenodo.json`](zenodo.json) (includes ORCID `0009-0006-8168-9648`, `Independent Researcher, Spokane, WA, USA`, CC-BY-4.0 paper / Apache-2.0 code, honest preprint & AI-assistance disclosure).
- **After publishing:** Record the minted Zenodo DOI in `CITATION.cff` and `0thernes-research-archive` (never fabricate a DOI beforehand).

## 2. ORCID Works Registration

- **URL:** `https://orcid.org/my-orcid` → **Works → Add → Add BibTeX**
- **File to import:** [`submission/orcid_work.bib`](orcid_work.bib) (API-shaped JSON also provided in [`submission/orcid_work.json`](orcid_work.json)).
- **After Zenodo DOI minting:** Update the external identifier on the ORCID work entry with the minted Zenodo DOI.

## 3. Palomar / Google DeepMind Formal Verification Submission

- **Minimal self-contained Lean 4.35.0 archive:** [`submission/palomar_bundle.tar.gz`](palomar_bundle.tar.gz)
  - Contains `QLDF.lean`, `Challenge.lean`, `Solution.lean`, `PalomarChallenge.lean`, `PalomarSolution.lean`, `QLDF/*.lean`, `NonVacuity.lean`, `AdversarialTests.lean`, `VerifyAxioms.lean`, `comparator.json`, `formalization.yaml`, `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`.
  - Clean-room verified: extracts into a fresh directory and passes `lake build --wfail`, `lake env lean VerifyAxioms.lean` (28/28 declarations in `[propext, Classical.choice, Quot.sound]`), and 6-kernel `lake comparator --config comparator.json --paranoid` (17/17 headline theorems).
- **Google CLA:** Complete/verify individual CLA attestation directly in the browser before opening any Google DeepMind repository PR (e.g., `google-deepmind/formal-conjectures` if contributing a standalone conjecture).

## 4. arXiv Preprint Submission

- **URL:** `https://arxiv.org/submit`
- **Category:** Primary `math.CO` (Combinatorics); Cross-list `quant-ph` (Quantum Physics)
- **Source archive:** `dist/arxiv_submission.tar.gz` (verified standalone compilation with 0.00 pt overfull hboxes).
- **Note:** Complete the arXiv endorsement / authorship attestation manually as human author.

## 5. Software Heritage Archival Snapshot

- **URL:** `https://archive.softwareheritage.org/save/`
- **Origin URL:** `https://github.com/0thernes/quantum-latin-design-frontier` (Type: `git`)
- **Note:** Automated API polling is gated by Anubis proof-of-work; trigger archival directly in the browser UI and record the resulting SWHID once indexed.
