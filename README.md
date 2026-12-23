# lean-painleve

Lean 4 formalization of the **Painlevé paradox** — the inconsistency of rigid-body contact
with Coulomb friction.

Status: setup (Lean 4.37.1 + Mathlib v4.37.1, `lake build` green).

## Plan

- [x] 2R planar arm Jacobian singularity (warm-up: `det J = l₁ l₂ sin θ₂`)
- [ ] Definitions: rigid rod, unilateral contact, Coulomb friction law, consistent sliding solution
- [ ] Theorem: for `μ > μ_P(θ) = (1/3 + cos²θ) / (sin θ cos θ)` no consistent solution exists
- [ ] Theorem: `μ_P` is minimised at `tan θ = 2` with value `4/3`
- [ ] Python numerical study (inconsistency region) + arXiv preprint

## Build

```sh
lake exe cache get   # prebuilt Mathlib
lake build
```
