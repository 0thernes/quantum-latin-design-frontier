<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Operations, Archival Mirrors & Backup Protocol (`docs/operations.md`)

Because **Quantum Latin Design Frontier** is a static verified mathematical research artifact (not a hosted database service), operations focus on **cryptographic integrity**, **multi-site archival mirrors**, and **offline git bundles**.

## 1. Offsite Mirrors & Archival Preservation

Every frozen release (`v1.0.0` and subsequent tags) is preserved across three independent archival surfaces:

1. **Primary GitHub Repository & Release Assets:** `https://github.com/0thernes/quantum-latin-design-frontier` (source tree, frozen PDF, standalone arXiv tarball, `MANIFEST.sha256`, RFC 3161 `.tsr`, OpenTimestamps `.ots`, and GitHub SLSA Build Provenance attestation).
2. **Software Heritage Public Archive Mirror (SWHID):** Triggered via the Software Heritage Save Code Now API (`https://archive.softwareheritage.org/api/1/origin/save/git/url/https://github.com/0thernes/quantum-latin-design-frontier/`) to provide an independent, immutable, vendor-neutral mirror of the full git history.
3. **Master Research Archive Mirror (`0thernes-research-archive`):** Pinned as a versioned git submodule with a mirrored frozen PDF, SHA-256 checksum, and verification metadata in `https://github.com/0thernes/0thernes-research-archive`.

## 2. Offline Git Bundle Backup

To create a self-contained, single-file offline mirror of the complete git repository history and tags:

```bash
git bundle create quantum-latin-design-frontier-v1.0.0.bundle --all
git bundle verify quantum-latin-design-frontier-v1.0.0.bundle
```

To restore from an offline bundle on an air-gapped machine:

```bash
git clone quantum-latin-design-frontier-v1.0.0.bundle quantum-latin-design-frontier
cd quantum-latin-design-frontier && sha256sum -c MANIFEST.sha256
```

## 3. Release Artifact Integrity & Timestamps

- **Repository-wide checksum manifest:** [`MANIFEST.sha256`](../MANIFEST.sha256)
- **Dataset & certificate manifest:** [`data/MANIFEST.sha256`](../data/MANIFEST.sha256)
- **Independent timestamps:** DigiCert RFC 3161 Trusted Timestamping Authority (`docs/evidence/timestamps/MANIFEST.sha256.tsr`) and OpenTimestamps Bitcoin-anchored calendar receipts (`MANIFEST.sha256.alice.ots`, `MANIFEST.sha256.bob.ots`).
- **Pages Blueprint rollback:** Executed via `just rollback <tag>` (re-deploys the interactive WCAG AA blueprint from a prior verified git tag).
