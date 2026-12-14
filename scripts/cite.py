#!/usr/bin/env python3
"""Generate a BibTeX entry for a specific credited solve in index.json."""

from __future__ import annotations

import json
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
INDEX = os.path.join(ROOT, "index.json")


def bibtex_escape(s: str) -> str:
    return (
        s.replace("\\", "\\\\")
        .replace("&", "\\&")
        .replace("%", "\\%")
        .replace("#", "\\#")
        .replace("_", "\\_")
    )


def infer_source_url(pid: str) -> str | None:
    if pid.startswith("arxiv-"):
        return "https://arxiv.org/abs/" + pid[len("arxiv-"):]
    if pid.startswith("mo-"):
        return "https://mathoverflow.net/questions/" + pid[len("mo-"):]
    if pid.startswith("mse-"):
        return "https://math.stackexchange.com/questions/" + pid[len("mse-"):]
    if pid.startswith("oeis-"):
        return "https://oeis.org/" + pid[len("oeis-"):].upper()
    m = re.match(r"^(?:erdos-|Erdos)(\d+)\b", pid)
    if m:
        return "https://www.erdosproblems.com/" + m.group(1)
    return None


def make_key(pid: str, year: str) -> str:
    slug = re.sub(r"[^A-Za-z0-9]+", "", pid).lower()[:32]
    return f"bigdegenenergy{year}{slug}"


def format_bibtex(rec: dict) -> str:
    pid = rec["problem_id"]
    merged = str(rec.get("merged_at") or "")
    year = merged[:4] if merged[:4].isdigit() else "2026"
    title = rec.get("title") or pid
    polarity = rec.get("polarity") or "solve"
    model = rec.get("model") or ""
    pr_url = rec.get("pr_url") or ""
    files = rec.get("files") or []
    f0 = files[0] if files else {}
    fpath = f0.get("path") or f"proofs/{pid}.lean"
    sha256 = f0.get("sha256") or ""

    notes = [f"Lean 4 {polarity} (`{pid}`) archived in bigdegenenergy/solves"]
    if model:
        notes.append(f"model: {model}")
    if pr_url:
        notes.append(f"upstream PR: {pr_url}")
    if sha256:
        notes.append(f"sha256: {sha256[:16]}...")
    src_url = infer_source_url(pid)
    if src_url:
        notes.append(f"original problem: {src_url}")
    notes.append("machine-checked against upstream statement, unrefereed")

    key = make_key(pid, year)
    file_url = f"https://github.com/bigdegenenergy/solves/blob/main/{fpath}"
    safe_title = bibtex_escape(f"{title} (Lean 4 {polarity})")
    safe_note = "; ".join(notes).replace("`", "")

    return "\n".join([
        f"@misc{{{key},",
        "  author       = {{bigdegenenergy}},",
        f"  title        = {{{safe_title}}},",
        f"  year         = {{{year}}},",
        "  howpublished = {GitHub repository (bigdegenenergy/solves)},",
        f"  url          = {{{file_url}}},",
        f"  note         = {{{safe_note}}}",
        "}",
    ])


def main() -> int:
    if len(sys.argv) != 2 or sys.argv[1] in ("-h", "--help"):
        print("Usage: python3 scripts/cite.py <problem_id>", file=sys.stderr)
        return 2 if len(sys.argv) != 2 else 0
    pid = sys.argv[1]
    with open(INDEX, encoding="utf-8") as f:
        data = json.load(f)
    for rec in data.get("problems") or []:
        if rec.get("problem_id") == pid:
            print(format_bibtex(rec))
            return 0
    print(f"Problem ID not found in index.json: {pid}", file=sys.stderr)
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
