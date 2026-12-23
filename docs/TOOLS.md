# Tools

## Daily

| Tool | How |
|---|---|
| Lean 4.37.1 + Mathlib 4.37.1 | `lake build` (PATH: `~/.elan/bin`, also symlinked in `~/.local/bin`) |
| Full check | `make check` = build + sorry grep + Audit + leanchecker |
| Mathlib search (pattern) | `python3 scripts/loogle.py "Real.sin_zero"` → JSON API of loogle |
| Mathlib search (natural language) | https://leansearch.net (web) |
| Numerics | `make numerics` = pytest + `figures/regions.{pdf,png}` |
| Olean re-check | `make checker` → leanchecker per module, two at a time (~3.5 GB each) |
| CI | `.github/workflows/lean.yml`: elan → cache → build → leanchecker → sorry grep |
| Pre-commit hook | `scripts/install-hooks.sh` (installs `.git/hooks/pre-commit` → `make check`) |

## Later (installed, used at the paper stage)

- **leanblueprint** (`~/.venvs/painleve/bin/leanblueprint`) — theorem dependency graph + web
  page. `leanblueprint new` is interactive and requires a clean repo.
- **tectonic** (`~/.local/bin/tectonic`) — XeLaTeX for `paper/main.tex`; downloads packages on
  first run.
- **Python venv** `~/.venvs/painleve` — numpy, scipy, sympy, matplotlib, pytest.

## Deliberately not installed

- **doc-gen4** — own API docs for a 15–25 theorem library are overkill and add a build
  dependency; revisit if the library grows.
- No extra linters, no extra MCP servers: the dependency surface is Mathlib only.
