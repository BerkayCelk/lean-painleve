#!/usr/bin/env python3
"""Search Mathlib lemmas via loogle.lean-lang.org.

Usage:
    python3 scripts/loogle.py "Real.sin_zero"
    python3 scripts/loogle.py "Real.sin _ = 0" --limit 5

Loogle syntax: `_` is a wildcard, `|-` separates hypotheses from the conclusion,
`?a` marks an implicit variable. See https://loogle.lean-lang.org .
"""
import json
import sys
import urllib.parse
import urllib.request


def main(argv: list[str]) -> int:
    if len(argv) < 2 or argv[1] in ("-h", "--help"):
        print(__doc__)
        return 0 if len(argv) >= 2 else 2
    query = argv[1]
    limit = 10
    if "--limit" in argv:
        limit = int(argv[argv.index("--limit") + 1])
    url = "https://loogle.lean-lang.org/json?q=" + urllib.parse.quote(query)
    req = urllib.request.Request(url, headers={"User-Agent": "lean-painleve-loogle"})
    try:
        with urllib.request.urlopen(req, timeout=40) as resp:
            data = json.load(resp)
    except Exception as exc:  # network / JSON error
        print(f"loogle error: {exc}", file=sys.stderr)
        return 1
    print((data.get("header") or "").strip())
    hits = data.get("hits") or []
    for h in hits[:limit]:
        print(f"- {h.get('name')}  [{h.get('module')}]")
        print(f"  {(h.get('type') or '').strip()}")
    extra = int(data.get("count") or 0) - limit
    if extra > 0:
        print(f"... {extra} more")
    return 0 if hits else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
