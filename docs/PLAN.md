# Plan

Work window starts 2027-01-15. One step per commit; `lake build` green and `sorry` grep empty
after every commit.

## Phase 0 — warm-up (1 evening)

`LeanPainleve/Warmup.lean`: planar 2R arm Jacobian.
- `detJ l₁ l₂ θ := l₁ * l₂ * Real.sin θ`
- `detJ = 0 ↔ Real.sin θ = 0` (for `l₁, l₂ ≠ 0`)

## Phase 1 — definitions (`LeanPainleve/Defs.lean`) — done

- `SlidingDynamics`: Newton–Euler equations and `F = μ * N` of `docs/DERIVATION.md`
- `SlidingContact`: adds `N ≥ 0`, `aₙ ≥ 0`, `N * aₙ = 0`
- `HasConsistentSolution m l g μ θ ω`: some `(a, aₙ, α, N, F)` satisfies `SlidingContact`

## Phase 2 — threshold (`LeanPainleve/Threshold.lean`) — done

- `μP θ := (1/3 + cos²θ) / (sin θ cos θ)`; `μP_eq_tan`: equals `(tan²θ + 4) / (3 tan θ)`
- `four_thirds_le_μP`, `μP_eq_four_thirds_iff` (equality iff `tan θ = 2`), `μP_arctan_two`

## Phase 3 — main theorem (`LeanPainleve/Inconsistency.lean`) — done

- `painleve_paradox`: `ℓ sin θ ω² < g` and `μ > μP θ` → no consistent solution
- `hasConsistentSolution_iff`: under the same condition on `ω`, a solution exists iff `μ < μP θ`
- `exists_paradox_iff`: for `ω = 0` some acute angle has no solution iff `4/3 ≤ μ`
- `normal_force_arctan_two`: numeric check `N = −3.125 mg`

## Phase 4 — classification (`LeanPainleve/Classification.lean`) — done

Solutions are counted by `normalForces m l g μ θ ω : Set ℝ`; `SlidingDynamics.unique_of_normal` shows
that `N` determines the rest of the solution.

| | `μ < μP θ` | `μ = μP θ` | `μ > μP θ` |
|---|---|---|---|
| `ℓ sin θ ω² < g` | one (contact) | none | none |
| `ℓ sin θ ω² = g` | one (`N = 0`) | every `N ≥ 0` | one (`N = 0`) |
| `ℓ sin θ ω² > g` | one (lift-off) | one (lift-off) | two (contact, lift-off) |

`Audit.lean` prints the axioms of every public theorem.

## Phase 5 — numerics (`numerics/`, `tests/`) — done

- `numerics/painleve.py` solves the raw equations; `tests/` compares it with the Lean statements
- `numerics/run_regions.py` draws `figures/regions.{pdf,png}`; run both with `make numerics`

## Phase 6 — write-up

- arXiv preprint (`paper/main.tex`, tectonic)
- 2-minute explainer video; CV line.
- Optional: general body with radius of gyration `r` (needs a change in `Defs.lean`).

## Acceptance

- `lake build` passes, `grep -rn sorry` = 0, axioms ⊆ {propext, Classical.choice, Quot.sound}
- CI (`.github/workflows/lean.yml`) green on every push
- 15–25 meaningful theorems; no vacuous statements (numeric cross-check in Python).
