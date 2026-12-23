# lean-painleve

Lean 4 formalization of the **Painlevé paradox** — the inconsistency of rigid-body contact
with Coulomb friction.

A rigid body, such as a rod, slides on a rough floor with one point in contact. Do Newton's laws, Coulomb friction and a floor that can only
push always determine its motion? No: if the friction coefficient is large enough, no motion satisfies
all of them, and for a rotating body there can also be two.

Status: theorems proved and checked numerically (Lean 4.37.1 + Mathlib v4.37.1); preprint draft in `paper/`.

## Results

The body has mass `m`, radius of gyration `r`, and distance `ℓ` from the contact to the centre of mass,
seen at angle `θ` from the floor; `ω` is its angular velocity. The critical friction coefficient is
`μ_P(θ) = (r² + ℓ² cos²θ) / (ℓ² sin θ cos θ)`. For a uniform rod (`r = ℓ/√3`) it is
`(1/3 + cos²θ) / (sin θ cos θ)`; the figure shows this case.

![Number of consistent solutions in parameter space](figures/regions.png)

Why there can be no solution, one, or two: the equations of motion give the black line, the floor allows the
blue corner, and a solution is a point on both.

![The equations of motion against the contact condition](figures/solutions.png)

| Theorem | Statement (acute `θ`) |
|---|---|
| `painleve_paradox` | no consistent solution if `μ > μ_P(θ)` and `ℓ sin θ ω² < g` |
| `hasConsistentSolution_iff` | if `ℓ sin θ ω² < g`, a solution exists iff `μ < μ_P(θ)` |
| `μMin_le_μP`, `μP_eq_μMin_iff` | `μ_P(θ) ≥ 2r√(r² + ℓ²)/ℓ²`, with equality iff `tan θ = √(r² + ℓ²)/r` |
| `exists_paradox_iff` | a non-rotating body has the paradox at some angle iff `μ` is at least this minimum |
| `four_thirds_le_μP`, `μP_eq_four_thirds_iff` | uniform rod: `μ_P(θ) ≥ 4/3`, with equality iff `tan θ = 2` |
| `ncard_normalForces_of_fast_of_gt` | exactly two solutions if `μ > μ_P(θ)` and `ℓ sin θ ω² > g` |

| File | Content |
|---|---|
| `LeanPainleve/Defs.lean` | equations of motion, Coulomb friction, unilateral contact |
| `LeanPainleve/Threshold.lean` | `μ_P` and its minimum |
| `LeanPainleve/Inconsistency.lean` | the paradox and the sharp threshold |
| `LeanPainleve/Classification.lean` | number of solutions in every case |
| `LeanPainleve/UniformRod.lean` | the uniform rod as a special case |
| `LeanPainleve/Warmup.lean` | warm-up: singularities of the planar 2R arm |
| `Audit.lean` | axioms used by each theorem |
| `paper/` | preprint; Lean statements are copied from the sources by `make_snippets.py` |
| `numerics/`, `tests/` | independent numerical check and the figure |

## Build

```sh
lake exe cache get   # prebuilt Mathlib
lake build
make check         # build, no sorry, axioms, leanchecker
make numerics      # Python checks and figure (numpy, matplotlib, pytest)
make paper         # paper/main.pdf (tectonic)
```

## Use of AI

The author chose the problem, decided on the contact conditions and the generalization, approved the
definitions, and is responsible for the content. The Lean development, the numerical program and the draft of
the paper were written with an AI system (Claude Opus 5.6, Anthropic); GPT-6.3 Astra (OpenAI) was used to
cross-check the equations and the draft.
