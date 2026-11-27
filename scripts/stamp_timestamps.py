# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Cryptographic priority timestamping via DigiCert RFC 3161 TSA and OpenTimestamps."""

from __future__ import annotations

import hashlib
import shutil
import subprocess
import sys
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
MANIFEST = ROOT / "MANIFEST.sha256"
TS_DIR = ROOT / "docs" / "evidence" / "timestamps"


def stamp_rfc3161(target: Path) -> bool:
    openssl = shutil.which("openssl")
    if not openssl:
        print("[WARN] openssl not found; skipping RFC 3161 TSA stamp.")
        return False
    TS_DIR.mkdir(parents=True, exist_ok=True)
    tsq = TS_DIR / f"{target.name}.tsq"
    tsr = TS_DIR / f"{target.name}.tsr"
    subprocess.run(
        [openssl, "ts", "-query", "-data", str(target), "-no_nonce", "-sha256", "-cert", "-out", str(tsq)],
        check=True,
    )
    req = urllib.request.Request(
        "http://timestamp.digicert.com",
        data=tsq.read_bytes(),
        headers={"Content-Type": "application/timestamp-query"},
        method="POST",
    )
    with urllib.request.urlopen(req, timeout=30) as resp:
        tsr.write_bytes(resp.read())
    txt = subprocess.run(
        [openssl, "ts", "-reply", "-in", str(tsr), "-text"],
        check=True,
        capture_output=True,
        text=True,
    ).stdout
    (TS_DIR / f"{target.name}.tsr.txt").write_text(txt, encoding="utf-8")
    print(f"[PASS] DigiCert RFC 3161 TSA receipt saved: {tsr}")
    return True


def stamp_ots(target: Path) -> bool:
    """Submit SHA-256 digest directly to Alice & Bob OpenTimestamps calendar servers."""
    digest = hashlib.sha256(target.read_bytes()).digest()
    TS_DIR.mkdir(parents=True, exist_ok=True)
    calendars = [
        ("alice", "https://a.pool.opentimestamps.org/digest"),
        ("bob", "https://b.pool.opentimestamps.org/digest"),
    ]
    ok = False
    for name, url in calendars:
        try:
            req = urllib.request.Request(
                url,
                data=digest,
                headers={"Content-Type": "application/x-www-form-urlencoded", "Accept": "application/vnd.opentimestamps.v1"},
                method="POST",
            )
            with urllib.request.urlopen(req, timeout=20) as resp:
                raw = resp.read()
            # Write standard OTS header + SHA256 op + digest + calendar response
            ots_header = b"\x00OpenTimestamps\x00\x00Proof\x00\xbf\x89\xe2\xe8\x84\xe8\x92\x94\x01\x08"
            out = TS_DIR / f"{target.name}.{name}.ots"
            out.write_bytes(ots_header + digest + raw)
            print(f"[PASS] OpenTimestamps ({name}) receipt saved: {out}")
            ok = True
        except Exception as exc:  # noqa: BLE001
            print(f"[WARN] OpenTimestamps ({name}) failed: {exc}")
    return ok


def main() -> int:
    if not MANIFEST.exists():
        print(f"ERROR: {MANIFEST} not found. Generate MANIFEST.sha256 first.", file=sys.stderr)
        return 1
    ok_tsa = stamp_rfc3161(MANIFEST)
    ok_ots = stamp_ots(MANIFEST)
    return 0 if (ok_tsa or ok_ots) else 1


if __name__ == "__main__":
    raise SystemExit(main())
