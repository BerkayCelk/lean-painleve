# lean-painleve

Lean 4 formalization of the **Painlevé paradox** — the inconsistency of rigid-body contact
with Coulomb friction.

A uniform rod slides on a rough floor. Do Newton's laws, Coulomb friction and a floor that can only
push always determine its motion? No: if the friction coefficient is large enough, no motion satisfies
all of them, and for a rotating rod there can also be two.

Status: theorems proved and checked numerically (Lean 4.37.1 + Mathlib v4.37.1); preprint to do.

## Results

`μ_P(θ) = (1/3 + cos²θ) / (sin θ cos θ)` is the critical friction coefficient at angle `θ`.

![Number of consistent solutions in parameter space](figures/regions.png)

| Theorem | Statement (acute `θ`) |
|---|---|
| `painleve_paradox` | no consistent solution if `μ > μ_P(θ)` and `ℓ sin θ ω² < g` |
| `hasConsistentSolution_iff` | if `ℓ sin θ ω² < g`, a solution exists iff `μ < μ_P(θ)` |
| `four_thirds_le_μP`, `μP_eq_four_thirds_iff` | `μ_P(θ) ≥ 4/3`, with equality iff `tan θ = 2` |
| `exists_paradox_iff` | a non-rotating rod has the paradox at some angle iff `μ ≥ 4/3` |
| `ncard_normalForces_of_fast_of_gt` | exactly two solutions if `μ > μ_P(θ)` and `ℓ sin θ ω² > g` |

| File | Content |
|---|---|
| `LeanPainleve/Defs.lean` | equations of motion, Coulomb friction, unilateral contact |
| `LeanPainleve/Threshold.lean` | `μ_P` and its minimum |
| `LeanPainleve/Inconsistency.lean` | the paradox and the sharp threshold |
| `LeanPainleve/Classification.lean` | number of solutions in every case |
| `LeanPainleve/Warmup.lean` | warm-up: singularities of the planar 2R arm |
| `Audit.lean` | axioms used by each theorem |
| `numerics/`, `tests/` | independent numerical check and the figure |

## Build

```sh
lake exe cache get   # prebuilt Mathlib
lake build
make check         # build, no sorry, axioms, leanchecker
make numerics      # Python checks and figure
```
