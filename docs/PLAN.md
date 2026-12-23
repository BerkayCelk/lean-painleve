# Plan

Work window starts 2027-01-15. One step per commit; `lake build` green and `sorry` grep empty
after every commit.

## Phase 0 — warm-up (1 evening)

`LeanPainleve/Warmup.lean`: planar 2R arm Jacobian.
- `detJ l₁ l₂ θ := l₁ * l₂ * Real.sin θ`
- `detJ = 0 ↔ Real.sin θ = 0` (for `l₁, l₂ ≠ 0`)

## Phase 1 — definitions (`LeanPainleve/Defs.lean`)

- `rodContactSolution μ θ θdot : Prop` — exists `(a α N F : ℝ)` satisfying the three equations of
  `docs/DERIVATION.md` (1)–(3), with `N ≥ 0`, `F = μ * N` (sliding convention of the doc).
- Hypotheses: `0 < θ`, `θ < π/2`, `0 < m`, `0 < ℓ`, `0 < g`, `0 ≤ μ`.
- Freeze the statement first with `sorry`, check it against `docs/DERIVATION.md`, then prove.

## Phase 2 — threshold (`LeanPainleve/Threshold.lean`)

- `μP θ := (Real.tan θ ^ 2 + 4) / (3 * Real.tan θ)`
- `theorem μP_ge : 4/3 ≤ μP θ` for `0 < θ < π/2`
- `theorem μP_eq_at_two : μP (arctan 2) = 4/3`
- `theorem μP_iff : 0 < Real.cos θ → ...` link to `(1 + 3 cos²θ) / (3 sin θ cos θ)` form

## Phase 3 — main theorem (`LeanPainleve/Inconsistency.lean`)

- at rest (`θdot = 0`): `μ > μP θ → ¬ rodContactSolution μ θ 0`
- general instant: if `ℓ sin θ θdot² < g` and `μ > μP θ` → no solution
- corollary: `μ ≥ 4/3` gives some `θ` (e.g. `arctan 2`) with no solution.

## Phase 4 — audit + ship

- `Audit.lean` with `#print axioms` for every public theorem
- `README.md`: 3-sentence question + answer, file table; CI green
- Python numerics (`tests/`, `run_*.py`) + figure; arXiv preprint (`paper/main.tex`, tectonic)
- 2-minute explainer video; CV line.

## Acceptance

- `lake build` passes, `grep -rn sorry` = 0, axioms ⊆ {propext, Classical.choice, Quot.sound}
- CI (`.github/workflows/lean.yml`) green on every push
- 15–25 meaningful theorems; no vacuous statements (numeric cross-check in Python).
