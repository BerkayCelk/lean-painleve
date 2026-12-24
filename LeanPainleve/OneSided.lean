import Mathlib

/-!
# One-sided behaviour near a point

Auxiliary facts for `LeanPainleve/LocalMotion.lean`: an analytic function that vanishes at a point
is, to the right of it, either nonnegative or strictly decreasing, and a comparison of Grönwall
type.
-/

namespace LeanPainleve

open Set Filter Topology

/-- An analytic function with `K 0 = 0` is either nonnegative or strictly decreasing to the right of
`0`. -/
theorem nonneg_or_strictAntiOn {K : ℝ → ℝ} (hK : AnalyticAt ℝ K 0) (h0 : K 0 = 0) :
    ∃ ε > 0, (∀ x ∈ Icc 0 ε, 0 ≤ K x) ∨ StrictAntiOn K (Icc 0 ε) := by
  obtain ⟨ρ, hρ, han⟩ := Metric.eventually_nhds_iff_ball.1 hK.eventually_analyticAt
  have han' (x) (hx : x ∈ Ioo (-ρ) ρ) : AnalyticAt ℝ K x :=
    han x (by simpa [Real.ball_eq_Ioo] using hx)
  have hd (x) (hx : x ∈ Ioo (-ρ) ρ) := (han' x hx).differentiableAt
  have hcont {ε : ℝ} (hε : ε < ρ) : ContinuousOn K (Icc 0 ε) := fun x hx ↦
    (hd x ⟨by linarith [hx.1], by linarith [hx.2]⟩).continuousAt.continuousWithinAt
  obtain h | h := hK.deriv.eventually_eq_zero_or_eventually_ne_zero
  · obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff_ball.1 h
    have hδρ : 0 < min δ ρ := lt_min hδ hρ
    have h1 : min δ ρ ≤ δ := min_le_left _ _
    have h2 : min δ ρ ≤ ρ := min_le_right _ _
    refine ⟨min δ ρ / 2, by positivity, Or.inl fun x hx ↦ ?_⟩
    have hmono : MonotoneOn K (Icc 0 (min δ ρ / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hcont (by linarith)) (fun y hy ↦ ?_)
        fun y hy ↦ ?_ <;> rw [interior_Icc] at hy
      · exact (hd y ⟨by linarith [hy.1], by linarith [hy.2]⟩).differentiableWithinAt
      · rw [H y (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)]
    have := hmono ⟨le_rfl, hx.1.trans hx.2⟩ hx hx.1
    rwa [h0] at this
  · obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 h)
    have hδρ : 0 < min δ ρ := lt_min hδ hρ
    have h1 : min δ ρ ≤ δ := min_le_left _ _
    have h2 : min δ ρ ≤ ρ := min_le_right _ _
    obtain ⟨ε, hε⟩ : ∃ ε, ε = min δ ρ / 2 := ⟨_, rfl⟩
    have hε₀ : 0 < ε := by rw [hε]; positivity
    have hne (y) (hy : y ∈ Ioc 0 ε) : deriv K y ≠ 0 :=
      H y (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩) hy.1.ne'
    have hdc : ContinuousOn (deriv K) (Ioc 0 ε) := fun y hy ↦
      (han' y ⟨by linarith [hy.1], by linarith [hy.2]⟩).deriv.continuousAt.continuousWithinAt
    have hε₁ : ε ∈ Ioc 0 ε := ⟨hε₀, le_rfl⟩
    refine ⟨ε, hε₀, ?_⟩
    obtain hs | hs := (hne ε hε₁).lt_or_gt
    · right
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (hcont (by linarith)) fun y hy ↦ ?_
      rw [interior_Icc] at hy
      by_contra! hcon
      obtain ⟨z, hz, hz0⟩ := isPreconnected_Ioc.intermediate_value hε₁ (Ioo_subset_Ioc_self hy)
        hdc ⟨hs.le, hcon⟩
      exact hne z hz hz0
    · left
      intro x hx
      have hmono : StrictMonoOn K (Icc 0 ε) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (hcont (by linarith)) fun y hy ↦ ?_
        rw [interior_Icc] at hy
        by_contra! hcon
        obtain ⟨z, hz, hz0⟩ := isPreconnected_Ioc.intermediate_value (Ioo_subset_Ioc_self hy) hε₁
          hdc ⟨hcon, hs.le⟩
        exact hne z hz hz0
      have := hmono.monotoneOn ⟨le_rfl, hx.1.trans hx.2⟩ hx hx.1
      rwa [h0] at this

/-- If `e` starts at `0` and its rate is controlled by a nondecreasing function `h` and by `e`
itself, then `e` stays small relative to `h` for a short time. -/
theorem abs_le_of_deriv_le {e e' h : ℝ → ℝ} {C W δ : ℝ} (hC : 0 < C) (hW : 0 < W) (hδ : 0 < δ)
    (he : ∀ t ∈ Ico 0 δ, HasDerivAt e (e' t) t) (h0 : e 0 = 0)
    (hle : ∀ t ∈ Ico 0 δ, |e' t| ≤ C * (h t + W * |e t|)) (hmono : MonotoneOn h (Ico 0 δ))
    (hh : ∀ t ∈ Ico 0 δ, 0 ≤ h t) : ∀ᶠ t in 𝓝[≥] 0, W * |e t| ≤ h t := by
  have hexp : ∀ᶠ t in 𝓝[≥] (0 : ℝ), Real.exp (C * W * t) < 2 := by
    have : ContinuousAt (fun t ↦ Real.exp (C * W * t)) 0 := by fun_prop
    exact (this.tendsto.eventually_lt_const (by norm_num)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hexp, Ico_mem_nhdsGE hδ] with t ht1 ht2
  have hsub {s : ℝ} (hs : s ∈ Icc 0 t) : s ∈ Ico 0 δ := ⟨hs.1, hs.2.trans_lt ht2.2⟩
  have key := norm_le_gronwallBound_of_norm_deriv_right_le (f := e) (f' := e') (δ := 0)
    (K := C * W) (ε := C * h t) (a := 0) (b := t)
    (fun s hs ↦ (he s (hsub hs)).continuousAt.continuousWithinAt)
    (fun s hs ↦ (he s (hsub (Ico_subset_Icc_self hs))).hasDerivWithinAt) (by simp [h0])
    (fun s hs ↦ by
      have hs' := hsub (Ico_subset_Icc_self hs)
      have h1 := hmono hs' ht2 hs.2.le
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      have h2 := mul_le_mul_of_nonneg_left h1 hC.le
      linarith [hle s hs']) t ⟨ht2.1, le_rfl⟩
  rw [gronwallBound_of_K_ne_0 (by positivity), Real.norm_eq_abs, sub_zero] at key
  simp only [zero_mul, zero_add] at key
  have h1 := hh t ht2
  calc W * |e t| ≤ W * (C * h t / (C * W) * (Real.exp (C * W * t) - 1)) := by gcongr
    _ = h t * (Real.exp (C * W * t) - 1) := by field_simp
    _ ≤ h t * 1 := by gcongr; linarith
    _ = h t := mul_one _

end LeanPainleve
