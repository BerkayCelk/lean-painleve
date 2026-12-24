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
- body with radius of gyration `r`, distance `ℓ` from the contact to the centre of mass
- `HasConsistentSolution m r l g μ θ ω`: some `(a, aₙ, α, N, F)` satisfies `SlidingContact`

## Phase 2 — threshold (`LeanPainleve/Threshold.lean`) — done

- `μP r l θ := (r² + ℓ² cos²θ) / (ℓ² sin θ cos θ)`; `μP_eq_tan`: form in `tan θ`
- `μMin r l := 2 r √(r² + ℓ²) / ℓ²`; `μMin_le_μP`, `μP_eq_μMin_iff` (iff `tan θ = √(r² + ℓ²) / r`)

## Phase 3 — main theorem (`LeanPainleve/Inconsistency.lean`) — done

- `painleve_paradox`: `ℓ sin θ ω² < g` and `μ > μP r l θ` → no consistent solution
- `hasConsistentSolution_iff`: under the same condition on `ω`, a solution exists iff `μ < μP r l θ`
- `exists_paradox_iff`: for `ω = 0` some acute angle has no solution iff `μMin r l ≤ μ`

`LeanPainleve/UniformRod.lean`: the case `r = ℓ/√3` — `four_thirds_le_μP`,
`μP_eq_four_thirds_iff` (iff `tan θ = 2`), `rod_paradox`, `exists_rod_paradox_iff`,
`normal_force_arctan_two` (numeric check `N = −3.125 mg`).

## Phase 4 — classification (`LeanPainleve/Classification.lean`) — done

Solutions are counted by `normalForces m r l g μ θ ω : Set ℝ`; `SlidingDynamics.unique_of_normal` shows
that `N` determines the rest of the solution.

| | `μ < μP θ` | `μ = μP θ` | `μ > μP θ` |
|---|---|---|---|
| `ℓ sin θ ω² < g` | one (contact) | none | none |
| `ℓ sin θ ω² = g` | one (`N = 0`) | every `N ≥ 0` | one (`N = 0`) |
| `ℓ sin θ ω² > g` | one (lift-off) | one (lift-off) | two (contact, lift-off) |

`Audit.lean` prints the axioms of every public theorem.

## Phase 5 — numerics (`numerics/`, `tests/`) — done

- `numerics/painleve.py` solves the raw equations; `tests/` compares it with the Lean statements
- `numerics/run_regions.py` draws `figures/regions`, `numerics/run_explain.py` draws `figures/solutions`
  and `figures/minimum`; run all with `make numerics`

## Phase 6 — write-up

- arXiv preprint (`paper/main.tex`, `make paper`) — draft complete
- 2-minute explainer video; CV line.

## Phase 7 — sliding motions in time (second paper) — Lean and draft done, branch `reachability`

- `Critical.lean`: `μCrit r l = 2/√3 · μMin r l`; `Motion.lean`: `SlidingMotion`, `ReachesThreshold`, `ForceDiverges`
- `Unreachable.lean`, `Analysis.lean`, `Reachable.lean`: `reachesThreshold_iff` (iff `μCrit r l < μ`)
- `Force.lean`, `Bounded.lean`: `forceDiverges_iff`, `SlidingMotion.force_bounded`
- `numerics/motion.py`, `numerics/run_orbits.py`, `tests/test_motion.py`: independent time integration
- `paper2/main.tex`: preprint draft

## Phase 8 — contact impulses (third paper) — Lean started, local branch `resolution`

- `ContactStep.lean`: one implicit time step always has a solution (`exists_contactStep`), unique if the contact
  point would enter the floor
- `Impulse.lean`: the same for the body (`exists_impulseStep`); in a paradoxical state the contact point stops and the
  impulse has a positive limit as `h → 0` (`tendsto_impulse_of_paradox`); otherwise the step reproduces the contact
  force (`impulse_eq_of_consistent`)
- `Jump.lean`: the jump at `h = 0` obeys the impulse laws and does not increase the kinetic energy; a contact point at
  rest always has consistent accelerations and forces (`exists_restContact`); together `paradox_continuation`
- `ContactMotion.lean`: motions in time with sliding, sticking and lift-off (structure `ContactMotion`), contact modes
- `OneSided.lean`: one-sided sign of an analytic function, comparison of Grönwall type
- `LocalMotion.lean`: **`exists_jump_and_motion`**: from every state with the contact point on the floor, at an acute angle, a jump (zero unless
  the point hits the floor or the state is paradoxical, or a limiting case with zero pressure) and then a motion for a positive time;
  `no_motion_of_paradox`: in a paradoxical state there is no motion without a jump
- Not proved: motion on a given time interval, accumulation of impacts, uniqueness, convergence of many steps.
- Known: Stewart (1998), Theorem 1 with Lemma 16, covers one planar contact completely, by Brouwer's and Helly's
  theorems and weak* convergence. Anitescu & Potra (1997) solve one step.

## Phase 9 — general mechanisms (fourth paper, only if there is a new result)

- one planar contact, configuration-dependent coefficients; local analysis at the singular point is in Champneys &
  Várkonyi (2016), Section 5.1
- conjecture, evidence and plan: `docs/GENERAL.md`

## Acceptance

- `lake build` passes, `grep -rn sorry` = 0, axioms ⊆ {propext, Classical.choice, Quot.sound}
- CI (`.github/workflows/lean.yml`) green on every push
- 15–25 meaningful theorems; no vacuous statements (numeric cross-check in Python).
