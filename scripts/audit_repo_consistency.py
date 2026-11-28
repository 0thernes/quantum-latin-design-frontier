# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Deep Cycle 2/3 repository-wide syntax, case-sensitive link, stale-reference, and schema auditor."""

from __future__ import annotations

import json
import os
import re
from html.parser import HTMLParser
from pathlib import Path

import jsonschema
import yaml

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
    ".hypothesis",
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
VOID_HTML = {
    "area",
    "base",
    "br",
    "col",
    "embed",
    "hr",
    "img",
    "input",
    "link",
    "meta",
    "source",
    "track",
    "wbr",
}


class HtmlBalance(HTMLParser):
    def __init__(self) -> None:
        super().__init__()
        self.stack: list[str] = []
        self.errors: list[str] = []

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        if tag not in VOID_HTML:
            self.stack.append(tag)

    def handle_endtag(self, tag: str) -> None:
        if tag in VOID_HTML:
            return
        if self.stack and self.stack[-1] == tag:
            self.stack.pop()
        else:
            self.errors.append(tag)


def main() -> int:
    files: list[tuple[str, Path]] = []
    exact_paths: set[str] = set()
    exact_dirs: set[str] = set()

    for dp, dn, fn in os.walk(ROOT):
        dn[:] = sorted(d for d in dn if d not in SKIP_DIRS)
        rel_d = Path(dp).relative_to(ROOT).as_posix()
        if rel_d != ".":
            exact_dirs.add(rel_d)
        for f in sorted(fn):
            p = Path(dp) / f
            rel = p.relative_to(ROOT).as_posix()
            files.append((rel, p))
            exact_paths.add(rel)

    issues: list[tuple[str, str, str]] = []

    for rel, p in files:
        if p.suffix.lower() in BINARY_EXTS:
            continue
        try:
            txt = p.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError) as exc:
            issues.append(("error", rel, f"UTF-8 decode error: {exc}"))
            continue

        if rel.endswith(".json"):
            try:
                json.loads(txt)
            except json.JSONDecodeError as exc:
                issues.append(("error", rel, f"JSON syntax error: {exc}"))
        elif rel.endswith((".yaml", ".yml", ".cff")):
            try:
                yaml.safe_load(txt)
            except yaml.YAMLError as exc:
                issues.append(("error", rel, f"YAML syntax error: {exc}"))
        elif rel.endswith(".mdc"):
            try:
                yaml.safe_load(txt.split("---")[1])
            except (IndexError, yaml.YAMLError) as exc:
                issues.append(("error", rel, f"MDC frontmatter error: {exc}"))
        elif rel.endswith(".html"):
            bal = HtmlBalance()
            bal.feed(txt)
            bal.close()
            if bal.stack or bal.errors:
                issues.append(("error", rel, f"HTML unbalanced: open={bal.stack[-3:]} err={bal.errors[:3]}"))
        elif rel.endswith(".md"):
            if len(re.findall(r"^```", txt, re.MULTILINE)) % 2 != 0:
                issues.append(("error", rel, "Odd number of Markdown code fences"))
            tbl: list[tuple[int, int]] = []
            for idx, line in enumerate(txt.splitlines() + [""], 1):
                if line.startswith("|"):
                    stripped = re.sub(r"`[^`]*`", "", line)
                    cols = len(re.findall(r"(?<!\\)\|", stripped))
                    tbl.append((idx, cols))
                else:
                    if tbl and len({c for _, c in tbl}) != 1:
                        widths = sorted({c for _, c in tbl})
                        issues.append(("issue", rel, f"Table width mismatch near line {tbl[0][0]}: {widths}"))
                    tbl = []

            body = re.sub(r"```.*?```", "", txt, flags=re.DOTALL)
            body = re.sub(r"`[^`\n]*`", "", body)
            base = os.path.dirname(rel)
            for u in re.findall(r"\]\(([^)\s]+)\)", body):
                if re.match(r"[a-z]+:", u) or u.startswith("#") or "{{" in u:
                    continue
                path_part, _, _ = u.partition("#")
                tgt = os.path.normpath(os.path.join(base, path_part)).replace(os.sep, "/")
                tgt = tgt.removeprefix("./")
                tgt_clean = tgt.rstrip("/")
                if tgt_clean not in exact_paths and tgt_clean not in exact_dirs:
                    issues.append(("error", rel, f"Broken or wrong-case relative link: {u} -> {tgt_clean}"))

        if rel.endswith((".md", ".txt", ".yaml", ".yml", ".tex", ".html", ".lean")) and rel not in (
            "docs/HARDENING_LOG.md",
            "docs/reviews/0001-internal-red-team-audit.md",
            "CHANGELOG.md",
            "ROADMAP.md",
            "UPGRADING.md",
            "docs/run-log.md",
        ):
            for bad_ref in ("docs/ARCHITECTURE.md", "docs/THREAT_MODEL.md", "docs/FAQ.md", "docs/ADR/"):
                if bad_ref in txt:
                    issues.append(("error", rel, f"Stale uppercase doc reference: {bad_ref}"))
            if re.search(r"\b(?:14|15)\s+(headline|kernel-checked|Palomar)", txt, re.IGNORECASE):
                issues.append(("error", rel, "Stale theorem count (14 or 15 instead of 17)"))

        if (
            rel.endswith((".md", ".lean", ".tex", ".py", ".c", ".cpp", ".rs", ".zig"))
            and rel
            not in (
                "docs/HARDENING_LOG.md",
                "docs/reviews/0001-internal-red-team-audit.md",
                "scripts/audit_repo_consistency.py",
            )
            and ("Proposition 2.3 of `arXiv:2608.12607`" in txt or "Table 6 of `arXiv:2608.12607`" in txt)
        ):
            issues.append(("error", rel, "Misattributed 2608.12607 citation (should be 2607.19969v2)"))

    repo_doc = yaml.safe_load((ROOT / "repo.yaml").read_text(encoding="utf-8"))
    schema_doc = json.loads((ROOT / "repo-standard.schema.json").read_text(encoding="utf-8"))
    jsonschema.validate(repo_doc, schema_doc)

    ver = (ROOT / "VERSION").read_text(encoding="utf-8").strip()
    for fname, pattern in (
        ("pyproject.toml", rf'version\s*=\s*"{re.escape(ver)}"'),
        ("native/rust/Cargo.toml", rf'version\s*=\s*"{re.escape(ver)}"'),
        ("CITATION.cff", rf'version:\s*"?{re.escape(ver)}"?'),
        ("CHANGELOG.md", rf"^##\s+\[?v?{re.escape(ver)}\]?"),
    ):
        ftxt = (ROOT / fname).read_text(encoding="utf-8")
        if not re.search(pattern, ftxt, re.MULTILINE):
            issues.append(("error", fname, f"Version mismatch against VERSION={ver}"))

    print(f"Scanned {len(files)} repository files; issues found: {len(issues)}")
    for cls, rel, msg in issues:
        print(f"[{cls.upper()}] {rel}: {msg}")
    return 1 if issues else 0


if __name__ == "__main__":
    raise SystemExit(main())
