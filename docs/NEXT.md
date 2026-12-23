# NEXT — current task

Single source of truth for "what do I do now". Update this file (and README checkboxes) when a
step is finished.

## Session protocol (every agent)

1. Read this file first.
2. At the end of the session: **prepend an entry to `PROGRESS.md`** (date — agent — phase;
   did / files / result / commit / next / open questions) and update this file when the current
   task changes. This is how the next agent (a different one) picks up where you stopped.

## Now (2027-01-15 onward)

**Phase 0 — warm-up.** Create `LeanPainleve/Warmup.lean`:

```lean
import Mathlib

namespace LeanPainleve

/-- Determinant of the planar 2R Jacobian. -/
def detJ (l₁ l₂ θ₂ : ℝ) : ℝ := l₁ * l₂ * Real.sin θ₂

theorem detJ_zero_iff (l₁ l₂ : ℝ) (h₁ : l₁ ≠ 0) (h₂ : l₂ ≠ 0) (θ₂ : ℝ) :
    detJ l₁ l₂ θ₂ = 0 ↔ Real.sin θ₂ = 0 := by
  sorry

end LeanPainleve
```

Acceptance: `lake build` passes, `make sorry` clean for every file except this one while the
`sorry` is being replaced; then replace it with a proof and add `import LeanPainleve.Warmup` to
`LeanPainleve.lean`.

## Next after that

Phase 1 `Defs.lean` — see `docs/PLAN.md` and `docs/DERIVATION.md`. Do not start Phase 1 before the
humans sign off on the equations in `docs/DERIVATION.md`.
