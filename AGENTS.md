# AGENTS.md — lean-painleve

Context for AI coding agents (Claude Code, Codex, Antigravity). Read this before touching the repo.
The human owner is Berkay (`github.com/BerkayCelk`). Communication with him: Turkish.

## What this project is

Lean 4 + Mathlib formalization of the **Painlevé paradox**: a rigid rod sliding on a rough plane
with Coulomb friction can have **no consistent contact solution** when the friction coefficient is
large enough.

Target statements (uniform rod, length 2ℓ, mass m, lower end in contact, sliding regime):

1. With `μ_P(θ) = (1/3 + cos²θ) / (sin θ cos θ)`: for `θ ∈ (0, π/2)` and `μ > μ_P(θ)` there is
   **no** tuple `(a, α, N, F)` satisfying Newton–Euler + unilateral contact (`N ≥ 0`) + Coulomb
   sliding friction (`F = μN` in the sign convention of `docs/DERIVATION.md`).
2. `μ_P` is minimised at `tan θ = 2` with value `4/3` (i.e. `μ_P(θ) ≥ 4/3` for all `θ ∈ (0, π/2)`).
3. Optional numeric check: `tan θ = 2`, `μ = 1.6` → contradiction; literature value `N = −3.1 mg`.

General body: `μ_P(θ) = (r² + ℓ² cos²θ) / (ℓ² sin θ cos θ)` with `r² = I/m` (radius of gyration
squared); uniform rod `r² = ℓ²/3`.

## Where to look

- Current task: `docs/NEXT.md` (single source of truth, read it first).
- Phases and planned files: `docs/PLAN.md`. Equations and sign conventions: `docs/DERIVATION.md`.
- Literature: `docs/REFS.md`. Tools: `docs/TOOLS.md`.

## Toolchain / commands

- Lean `v4.37.1`, Mathlib `v4.37.1` (pinned in `lean-toolchain`, `lakefile.toml`,
  `lake-manifest.json`). Everything is prebuilt in `.lake`; do not touch it.
- `make check` = `lake build` + `make sorry` + `make audit` + `make checker` (leanchecker).
- `lake build` — must pass after every change.
- `lake env lean Audit.lean` — prints the axioms of the audited theorems (file is added in Phase 4;
  `make audit` skips it until then).
- `grep -rn --include='*.lean' -E '\bsorry\b' LeanPainleve LeanPainleve.lean` — must be empty.
- Do NOT run `lake update`, do NOT edit `lean-toolchain`, do NOT add dependencies without asking.
- Useful Mathlib search: https://loogle.lean-lang.org , https://leansearch.net
  or locally `python3 scripts/loogle.py "<pattern>"`.

## Hard rules

- No `sorry`, no `admit`, no `native_decide` (adds an axiom) in committed code.
- `#print axioms` must stay within `propext`, `Classical.choice`, `Quot.sound`.
- Never weaken or alter a theorem statement to make a proof pass. If a statement looks false or
  vacuous, stop and report instead.
- One file / one lemma at a time. `lake build` after each step.
- Definitions and hypotheses belong to the human: you may propose them, but flag every change.
- Comments and docs in English. Commit messages: `feat:`, `fix:`, `docs:`, `chore:`.

## Session protocol (every agent, every session)

1. Read `docs/NEXT.md` first; then this file's rules and the docs it points to.
2. At the end of the session: prepend an entry to `PROGRESS.md` (date — agent — phase;
   did / files / result / commit / next / open questions) and update `docs/NEXT.md` if the
   current task changed. This is how the next agent (a different one) picks up where you stopped.

## Libraries

- Mathlib v4.37.1: `ℝ`, `Real.sin/cos`, `nlinarith`, `field_simp`, `linarith`, `positivity`.
- `lean-mechanics` (raphos-com) is pinned at Lean v4.34.1 and cannot be `require`d at our v4.37.1
  without re-pinning Mathlib. If a definition from it is needed
  (`ClassicalMechanics/RigidBody.lean`, `Friction.lean`, Apache-2.0), copy it with attribution or
  ask first.
