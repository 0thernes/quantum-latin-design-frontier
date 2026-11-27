# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Live citation integrity & Crossref retraction checker for paper/references.bib."""

from __future__ import annotations

import json
import re
import sys
import urllib.error
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BIB_PATH = ROOT / "paper" / "references.bib"
OUT_PATH = ROOT / "docs" / "evidence" / "citation_audit.json"


def fetch_status(url: str, timeout: int = 20) -> tuple[int, str]:
    req = urllib.request.Request(
        url,
        headers={"User-Agent": "QLDF-CitationAuditor/1.0 (mailto:0_0@0thernes.art)"},
    )
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            return int(resp.status), resp.geturl()
    except urllib.error.HTTPError as exc:
        return int(exc.code), url
    except Exception as exc:  # noqa: BLE001
        return -1, str(exc)


def check_crossref(doi: str, timeout: int = 20) -> dict[str, object]:
    url = f"https://api.crossref.org/works/{doi}"
    req = urllib.request.Request(
        url,
        headers={"User-Agent": "QLDF-CitationAuditor/1.0 (mailto:0_0@0thernes.art)"},
    )
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            data = json.loads(resp.read().decode("utf-8"))
        msg = data.get("message", {})
        updates = msg.get("update-to", []) or []
        retracted = any(
            "retract" in str(u.get("type", "")).lower() or "retract" in str(u.get("label", "")).lower()
            for u in updates
        )
        return {
            "status": 200,
            "title": (msg.get("title") or [""])[0],
            "retracted": retracted,
            "updates": len(updates),
        }
    except Exception as exc:  # noqa: BLE001
        return {"status": -1, "error": str(exc), "retracted": False}


def parse_bib(text: str) -> list[dict[str, str]]:
    entries: list[dict[str, str]] = []
    chunks = re.split(r"\n(?=@)", text.strip())
    for chunk in chunks:
        m = re.match(r"@\w+\{([^,]+),", chunk)
        if not m:
            continue
        key = m.group(1).strip()
        eprint = re.search(r"eprint\s*=\s*\{([^}]+)\}", chunk)
        doi = re.search(r"doi\s*=\s*\{([^}]+)\}", chunk)
        url = re.search(r"url\s*=\s*\{([^}]+)\}", chunk)
        entries.append(
            {
                "key": key,
                "eprint": eprint.group(1).strip() if eprint else "",
                "doi": doi.group(1).strip() if doi else "",
                "url": url.group(1).strip() if url else "",
            }
        )
    return entries


def main() -> int:
    if not BIB_PATH.exists():
        print(f"ERROR: {BIB_PATH} not found", file=sys.stderr)
        return 1
    entries = parse_bib(BIB_PATH.read_text(encoding="utf-8"))
    results: list[dict[str, object]] = []
    failures = 0
    for ent in entries:
        rec: dict[str, object] = dict(ent)
        if ent["eprint"]:
            arxiv_url = f"https://arxiv.org/abs/{ent['eprint']}"
            code, final_url = fetch_status(arxiv_url)
            rec["arxiv_status"] = code
            rec["arxiv_final_url"] = final_url
            if code != 200:
                failures += 1
        if ent["doi"]:
            cr = check_crossref(ent["doi"])
            rec["crossref"] = cr
            if cr.get("status") != 200 or cr.get("retracted"):
                failures += 1
        elif ent["url"] and not ent["eprint"]:
            code, final_url = fetch_status(ent["url"])
            rec["url_status"] = code
            rec["url_final_url"] = final_url
            if code != 200:
                failures += 1
        results.append(rec)
        print(f"[{ent['key']}] checked: {json.dumps({k: v for k, v in rec.items() if k != 'crossref'})}")
    OUT_PATH.parent.mkdir(parents=True, exist_ok=True)
    OUT_PATH.write_text(json.dumps({"entries": results, "failures": failures}, indent=2) + "\n", encoding="utf-8")
    print(f"Citation audit complete: {len(results)} entries checked, {failures} failures.")
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
