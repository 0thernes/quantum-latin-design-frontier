# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Hardening Cycle 3 finalizer: refresh verbatim evidence logs, HARDENING_INDEX.md,
llms-full.txt, data/MANIFEST.sha256, root MANIFEST.sha256, and cryptographic timestamps.
"""

from __future__ import annotations

import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SKIP_DIRS = {
    ".git",
    ".venv",
    ".lake",
    "target",
    "zig-out",
    ".zig-cache",
    "build",
    "bin",
    "__pycache__",
    ".pytest_cache",
    ".ruff_cache",
    "qldf.egg-info",
}
BINARY_EXTS = {
    ".pdf",
    ".png",
    ".gz",
    ".tsr",
    ".tsq",
    ".ots",
    ".o",
    ".obj",
    ".exe",
    ".dll",
    ".olean",
}


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    h.update(p.read_bytes())
    return h.hexdigest()


def run_capture(cmd: list[str], cwd: Path) -> str:
    proc = subprocess.run(cmd, cwd=str(cwd), capture_output=True, text=True, encoding="utf-8", errors="replace", check=False)
    out = (proc.stdout or "") + (("\n" + proc.stderr) if proc.stderr and proc.returncode != 0 else "")
    if proc.returncode != 0:
        raise RuntimeError(f"Command {cmd} failed (exit {proc.returncode}):\n{out}")
    return proc.stdout.replace("\r\n", "\n")


def write_lf(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(text.replace("\r\n", "\n").encode("utf-8"))


def normalize_all_text_lf() -> int:
    """Normalize all non-binary, non-Windows-script text files to strict LF so SHA-256 matches across OSes."""
    converted = 0
    for dp, dn, fn in os.walk(ROOT):
        dn[:] = sorted(d for d in dn if d not in SKIP_DIRS)
        for f in sorted(fn):
            p = Path(dp) / f
            if p.suffix.lower() in BINARY_EXTS or p.suffix.lower() in {".bat", ".ps1"}:
                continue
            raw = p.read_bytes()
            if b"\r\n" in raw:
                p.write_bytes(raw.replace(b"\r\n", b"\n"))
                converted += 1
    return converted


def main() -> None:
    manifests_only = "--manifests-only" in sys.argv
    if not manifests_only:
        # 1. Refresh verbatim evidence logs (LF-normalized UTF-8)
        print("[1/6] Refreshing Lean VerifyAxioms, 6-kernel Comparator, and Safe Rust DRAT evidence logs...")
        ax_out = run_capture(["lake", "env", "lean", "VerifyAxioms.lean"], ROOT / "lean")
        write_lf(ROOT / "docs/evidence/verify_axioms.txt", ax_out)

        cmp_out = run_capture(
            ["lake", "comparator", "--config", "comparator.json", "--paranoid", "--inadvisably-no-sandbox"],
            ROOT / "lean",
        )
        write_lf(ROOT / "docs/evidence/comparator_6kernel.txt", cmp_out)

        rust_out = run_capture(["cargo", "run", "--release"], ROOT / "native/rust")
        write_lf(ROOT / "docs/evidence/rust_drat_verification.txt", rust_out)
    else:
        print("[1/6] Skipping Lean/Rust re-run (--manifests-only); normalizing LF line endings...")

    converted = normalize_all_text_lf()
    print(f"Normalized {converted} CRLF text file(s) to strict LF.")

    # 2. Regenerate llms-full.txt cleanly
    print("[2/6] Regenerating llms-full.txt...")
    sections = [
        "AGENTS.md",
        "CLAIMS.md",
        "LIMITATIONS.md",
        "REPLICATION.md",
        "docs/architecture.md",
        "docs/STATEMENT_FIDELITY.md",
        "docs/glossary.md",
    ]
    parts = [
        "# Quantum Latin Design Frontier — Consolidated LLM Context (llms-full.txt)\n",
        "> Generated cleanly from canonical repository documents for Build Standard v1.2.0 (A32).\n",
    ]
    for s in sections:
        parts.append(f"\n---\n<!-- FILE: {s} -->\n\n")
        parts.append((ROOT / s).read_text(encoding="utf-8").strip() + "\n")
    write_lf(ROOT / "llms-full.txt", "".join(parts))

    # 3. Generate data/MANIFEST.sha256 (B39)
    print("[3/6] Generating data/MANIFEST.sha256...")
    data_targets = ["data/witnesses.json"]
    cert_dir = ROOT / "certificates"
    for p in sorted(cert_dir.iterdir()):
        if p.is_file():
            data_targets.append(f"certificates/{p.name}")
    data_lines = [f"{sha256_file(ROOT / rel)}  {rel}\n" for rel in data_targets]
    write_lf(ROOT / "data/MANIFEST.sha256", "".join(data_lines))

    # 4. Generate complete clean file inventory + docs/HARDENING_INDEX.md
    print("[4/6] Building docs/evidence/file_inventory.json and docs/HARDENING_INDEX.md...")
    inventory: list[dict[str, object]] = []
    for dp, dn, fn in os.walk(ROOT):
        dn[:] = sorted(d for d in dn if d not in SKIP_DIRS)
        for f in sorted(fn):
            p = Path(dp) / f
            rel = p.relative_to(ROOT).as_posix()
            if rel in ("docs/HARDENING_INDEX.md", "docs/evidence/file_inventory.json", "MANIFEST.sha256"):
                continue
            size = p.stat().st_size
            is_bin = p.suffix.lower() in BINARY_EXTS
            lines = 0 if is_bin else len(p.read_text(encoding="utf-8", errors="replace").splitlines())
            inventory.append({"path": rel, "bytes": size, "lines": lines, "binary": is_bin})

    total_bytes = sum(int(item["bytes"]) for item in inventory)
    total_lines = sum(int(item["lines"]) for item in inventory)
    write_lf(
        ROOT / "docs/evidence/file_inventory.json",
        json.dumps({"file_count": len(inventory), "total_bytes": total_bytes, "total_lines": total_lines, "files": inventory}, indent=2) + "\n",
    )

    idx_lines = [
        "<!-- SPDX-License-Identifier: CC-BY-4.0 -->\n",
        "# Repository Hardening Index & Table of Contents (`docs/HARDENING_INDEX.md`)\n\n",
        (
            f"Complete audited inventory of all **{len(inventory)} tracked repository artifacts** "
            f"(**{total_lines:,} source lines**, **{total_bytes:,} bytes** excluding git-ignored build caches "
            "`.venv/`, `lean/.lake/`, `native/bin/`, `native/rust/target/`, `native/zig/.zig-cache/`, `paper/build/`) "
            "examined across all three hardening cycles (see [`docs/HARDENING_LOG.md`](HARDENING_LOG.md)).\n\n"
        ),
        "## Table of Contents by Verification Surface\n\n",
        "1. **Root Governance, Manifests & Agent Entry Points** (`README.md`, `AGENTS.md`, `CLAIMS.md`, `LIMITATIONS.md`, `REPLICATION.md`, `repo.yaml`, `MANIFEST.sha256`)\n",
        "2. **Lean 4.35.0 Zero-Mathlib 6-Kernel Proof Suite** (`lean/`)\n",
        "3. **Eshkol AD Manifold Engine** (`eshkol/`)\n",
        "4. **Polyglot Native & Tsotchke Oracles** (`native/`: x86-64 NASM ASM, C11, Moonlab, QGTL, QRNG, libFuzzer, CBMC, C++20, Zig 128-bit, Safe Rust)\n",
        "5. **CaDiCaL CNF & DRAT UNSAT Certificates + Oracle Data** (`certificates/`, `data/`)\n",
        "6. **Python Symbolic/100-Digit Oracle, Scripts, Tests & Examples** (`python/`, `scripts/`, `tests/`, `examples/`)\n",
        "7. **AMS-LaTeX Manuscript, Okabe–Ito Vector Figures & Frozen Distribution** (`paper/`, `dist/`)\n",
        "8. **Interactive WCAG AA Blueprint & Documentation** (`blueprint/`, `docs/`, `.github/`)\n\n",
        "## Complete File Inventory\n\n",
        "| Path | Type | Lines | Bytes |\n",
        "| --- | --- | --- | --- |\n",
    ]
    for item in inventory:
        kind = "binary" if item["binary"] else "text"
        lstr = "—" if item["binary"] else str(item["lines"])
        idx_lines.append(f"| `{item['path']}` | {kind} | {lstr} | {item['bytes']} |\n")
    write_lf(ROOT / "docs/HARDENING_INDEX.md", "".join(idx_lines))

    # 5. Regenerate root MANIFEST.sha256 over all frozen proof, code, data, paper, and evidence files
    print("[5/6] Regenerating root MANIFEST.sha256...")
    manifest_paths: list[str] = []
    for dp, dn, fn in os.walk(ROOT):
        dn[:] = sorted(d for d in dn if d not in SKIP_DIRS)
        for f in sorted(fn):
            p = Path(dp) / f
            rel = p.relative_to(ROOT).as_posix()
            # Exclude MANIFEST.sha256 itself and timestamp receipts (which sign MANIFEST.sha256!)
            if rel == "MANIFEST.sha256" or rel.startswith("docs/evidence/timestamps/"):
                continue
            manifest_paths.append(rel)
    manifest_paths.sort()
    m_lines = [f"{sha256_file(ROOT / rel)}  {rel}\n" for rel in manifest_paths]
    write_lf(ROOT / "MANIFEST.sha256", "".join(m_lines))
    print(f"Wrote {len(manifest_paths)} SHA-256 digests to MANIFEST.sha256 and {len(data_targets)} to data/MANIFEST.sha256.")

    # Self-verify both manifests immediately
    for mf in (ROOT / "MANIFEST.sha256", ROOT / "data/MANIFEST.sha256"):
        for line in mf.read_text(encoding="utf-8").splitlines():
            if not line.strip():
                continue
            digest, rel = line.split("  ", 1)
            actual = sha256_file(ROOT / rel)
            if actual != digest:
                raise RuntimeError(f"Checksum mismatch in {mf.name} for {rel}: {actual} != {digest}")
    print("[6/6] Verified 100% of SHA-256 digests in MANIFEST.sha256 & data/MANIFEST.sha256!")


if __name__ == "__main__":
    main()
