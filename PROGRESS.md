# PROGRESS — session log

Append-only handoff log for agents. **Newest entry on top, right under this block.**
Every agent session ends with one entry:

```
## YYYY-MM-DD — <agent> — <phase>
- **Did:**
- **Files:**
- **Result:** `make check` ok / failed at ...
- **Commit:**
- **Next:**
- **Open questions:**
```

Current task always lives in `docs/NEXT.md` — update it too when the task changes.

---

## 2026-12-23 — Claude Code — Phases 4–5
- **Did:** counted the solutions in all nine cases; numerical solver on the raw equations, compared with the Lean statements on 200,000 random states; figure of the regions. Phases renumbered with Berkay's permission (classification is new, write-up is now Phase 6).
- **Files:** `LeanPainleve/Classification.lean`, `Audit.lean`, `numerics/`, `tests/`, `figures/`, `Makefile`, `README.md`, `docs/`
- **Result:** `make check` ok, `make numerics` ok (4 tests)
- **Commit:** see `git log`; Phases 0–3 pushed, Phases 4–5 not yet
- **Next:** Phase 6 — preprint outline
- **Open questions:** generalise to a body with radius of gyration `r`?

## 2026-12-23 — Claude Code — Phases 0–3, audit
- **Did:** Phase 0–3 theorems and `Audit.lean`. Berkay signed off on the equations and chose the complementarity form (`N ≥ 0`, `aₙ ≥ 0`, `N * aₙ = 0`) for "consistent solution". GPT-6.3 Astra derived the equations blind (agrees) and reviewed the statements (no blocker, minor remarks applied).
- **Files:** `LeanPainleve/{Warmup,Defs,Threshold,Inconsistency}.lean`, `Audit.lean`, `docs/`, `README.md`; template `Basic.lean` removed
- **Result:** `make check` ok; axioms only `propext`, `Classical.choice`, `Quot.sound`
- **Commit:** one per phase, see `git log`; not pushed
- **Next:** Phase 4 — Python numerics and figure, then the preprint
- **Open questions:** none. Changed in docs: `μP` is defined by the README form, the `tan` form is the lemma `μP_eq_tan`; `B` at θ = 63° corrected from −0.324 to −0.3233.

## 2026-12-23 — Hermes — setup
- **Did:** elan + Lean v4.37.1 + Mathlib v4.37.1; repo skeleton; CI (build + leanchecker + sorry grep); MIT + CITATION.cff; agent context (AGENTS.md, CLAUDE.md, GEMINI.md); docs (PLAN, DERIVATION draft, REFS, TOOLS, NEXT); Makefile (`make check`); `scripts/loogle.py`; pre-commit hook; Python venv (`~/.venvs/painleve`), tectonic, leanblueprint installed.
- **Files:** repo root, `docs/`, `scripts/`, `.github/workflows/lean.yml`
- **Result:** `make check` ok; CI green (run 51414544392)
- **Commit:** 8db07ef
- **Next:** Phase 0 — `LeanPainleve/Warmup.lean` (see `docs/NEXT.md`)
- **Open questions:** `docs/DERIVATION.md` sign check by Berkay before Phase 1.
