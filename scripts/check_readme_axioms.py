# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Verify that README.md reproduces verbatim #print axioms and 6-kernel comparator evidence."""

from __future__ import annotations

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
README = ROOT / "README.md"
AXIOMS_LOG = ROOT / "docs" / "evidence" / "verify_axioms.txt"
COMP_LOG = ROOT / "docs" / "evidence" / "comparator_6kernel.txt"

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main() -> int:
    for path in (README, AXIOMS_LOG, COMP_LOG):
        if not path.exists():
            print(f"ERROR: Missing required file {path}", file=sys.stderr)
            return 1
    readme_txt = README.read_text(encoding="utf-8")
    axioms_txt = AXIOMS_LOG.read_text(encoding="utf-8").strip()
    comp_txt = COMP_LOG.read_text(encoding="utf-8")

    lines = [ln.strip() for ln in axioms_txt.splitlines() if "depends on axioms:" in ln]
    if len(lines) < 20:
        print(f"ERROR: Expected >=20 axiom audit lines, got {len(lines)}", file=sys.stderr)
        return 1

    for ln in lines:
        m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", ln)
        if not m:
            if "does not depend on any axioms" not in ln:
                print(f"ERROR: Could not parse axiom line: {ln}", file=sys.stderr)
                return 1
            continue
        ax_set = {a.strip() for a in m.group(1).split(",") if a.strip()}
        disallowed = ax_set - ALLOWED
        if disallowed:
            print(f"ERROR: Disallowed axioms {disallowed} in: {ln}", file=sys.stderr)
            return 1
        if ln not in readme_txt:
            print(f"ERROR: Verbatim axiom line missing from README.md:\n  {ln}", file=sys.stderr)
            return 1

    required_verdicts = (
        "Lean paranoid kernel accepts the solution",
        "lean4lean kernel accepts the solution",
        "nanoda kernel accepts the solution",
        "con-leche kernel accepts the solution",
        "con-ron kernel accepts the solution",
        "Lean default kernel accepts the solution",
        "Your solution is okay!",
    )
    for verdict in required_verdicts:
        if verdict not in comp_txt:
            print(f"ERROR: Required 6-kernel verdict '{verdict}' missing from {COMP_LOG}", file=sys.stderr)
            return 1
        if verdict not in readme_txt:
            print(f"ERROR: Required 6-kernel verdict '{verdict}' missing from README.md", file=sys.stderr)
            return 1

    print(f"[PASS] All {len(lines)} verbatim #print axioms lines match README.md & 6-kernel log cleanly.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
