import LeanPainleve.Analysis
import LeanPainleve.Unreachable

/-!
# Sliding motions that reach the threshold for `μCrit < μ`

For `μCrit < μ` we construct a sliding motion that reaches the Painlevé threshold. The square `u` of
the angular velocity satisfies a linear differential equation in the angle. A comparison argument
keeps the normal force positive, and an inverse function turns the angle into a function of time.
-/

namespace LeanPainleve

open Real Set Filter Topology

variable {m r l g μ : ℝ}

/-- Above `μCrit` the threshold equals `μ` at an angle where the bracket of the force equation is
negative. -/
theorem exists_angle (hr : 0 < r) (hl : 0 < l) (hμ : μCrit r l < μ) :
    ∃ θs, 0 < θs ∧ θs < π / 2 ∧ μP r l θs = μ ∧ 3 * tan θs ^ 2 < 1 + l ^ 2 / r ^ 2 := by
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h3' : 0 < √3 := by positivity
  have hq : √(r ^ 2 + l ^ 2) ^ 2 = r ^ 2 + l ^ 2 := sq_sqrt (by positivity)
  have hq' : 0 < √(r ^ 2 + l ^ 2) := by positivity
  obtain ⟨c, hc⟩ : ∃ c, c = √(r ^ 2 + l ^ 2) / (√3 * r) := ⟨_, rfl⟩
  have hc₀ : 0 < c := by rw [hc]; positivity
  have hc₁ : 3 * c ^ 2 = 1 + l ^ 2 / r ^ 2 := by
    rw [hc, div_pow, mul_pow, h3, hq]
    field_simp
  have hcμ : r ^ 2 * c ^ 2 + (r ^ 2 + l ^ 2) < μ * l ^ 2 * c := by
    have e : r ^ 2 * c ^ 2 + (r ^ 2 + l ^ 2) = μCrit r l * l ^ 2 * c := by
      rw [μCrit, μMin, hc, div_pow, mul_pow, h3, hq]
      field_simp
      rw [h3, hq]
      ring
    rw [e]
    gcongr
  have hcont : ContinuousOn (fun t : ℝ ↦ μ * l ^ 2 * t - (r ^ 2 * t ^ 2 + (r ^ 2 + l ^ 2)))
      (Icc 0 c) := by fun_prop
  have hf₀ : μ * l ^ 2 * 0 - (r ^ 2 * 0 ^ 2 + (r ^ 2 + l ^ 2)) < 0 := by
    nlinarith [pow_pos hr 2, sq_nonneg l]
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Ioo hc₀.le hcont ⟨hf₀, sub_pos.2 hcμ⟩
  have h₀ : 0 < arctan t := arctan_pos.2 ht.1
  refine ⟨arctan t, h₀, arctan_lt_pi_div_two t, ?_, ?_⟩
  · rw [μP_eq_iff hl h₀ (arctan_lt_pi_div_two t), tan_arctan]
    simp only at ht0
    linarith
  · rw [tan_arctan, ← hc₁]
    have := ht.1
    have := ht.2
    gcongr

/-- An interval to the left of the threshold angle with the bounds used in the construction. -/
theorem exists_interval (hr : 0 < r) (hl : 0 < l) {θs : ℝ} (h₀ : 0 < θs) (h₁ : θs < π / 2)
    (hμ : μP r l θs = μ) (ht : 3 * tan θs ^ 2 < 1 + l ^ 2 / r ^ 2) :
    ∃ a k, a < θs ∧ 0 < k ∧ ∀ x ∈ Ioo a θs, (0 < x ∧ x < π / 2) ∧ 0 < contactCoeff r l μ x ∧
      k ≤ sin x * cos x ∧ k ≤ spin r l μ x ∧ 2 * l * spin r l μ x * sin x +
        l ^ 2 / r ^ 2 * (-sin x * (cos x - μ * sin x) + cos x * (-sin x - μ * cos x)) ≤ -k := by
  have hs := sin_pos_of_acute h₀ h₁
  have hc := cos_pos_of_acute h₀ h₁
  have hts : 0 < tan θs := tan_pos_of_pos_of_lt_pi_div_two h₀ h₁
  obtain ⟨k, K, hk, -, hnear⟩ := eventually_near hr hl h₀ h₁ hμ
  have hb : contactCoeff r l μ θs = 0 := by
    rw [contactCoeff_eq hr hl h₀ h₁, hμ, sub_self, mul_zero]
  obtain ⟨H, hH⟩ : ∃ H : ℝ → ℝ, H = fun x ↦ 2 * l * spin r l μ x * sin x +
      l ^ 2 / r ^ 2 * (-sin x * (cos x - μ * sin x) + cos x * (-sin x - μ * cos x)) := ⟨_, rfl⟩
  have hHs : H θs < 0 := by
    have h1 := bracket_div_eq (l := l) (μ := μ) hr hs hc
    rw [hb, zero_mul, add_zero, bracket_eq r l hc.ne'] at h1
    rw [hH]
    simp only
    rw [← h1]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (by linarith))
      (by positivity)
  have hHc : ContinuousAt H θs := by rw [hH]; unfold spin; fun_prop
  have hev : ∀ᶠ x in 𝓝[<] θs, Near r l μ θs k K x ∧ H x < H θs / 2 ∧ 0 < x :=
    ((hnear.and ((hHc.eventually_lt_const (by linarith)).and (lt_mem_nhds h₀)))).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨a, ha, hsub⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset h₀).1 hev
  refine ⟨a, min k (-H θs / 2), ha.2, lt_min hk (by linarith), fun x hx ↦ ?_⟩
  obtain ⟨hn, hHx, hx₀⟩ := hsub hx
  have hx₁ : x < π / 2 := hx.2.trans h₁
  have hcx := cos_pos_of_acute hx₀ hx₁
  refine ⟨⟨hx₀, hx₁⟩, ?_, (min_le_left _ _).trans hn.sin_mul_cos,
    (min_le_left _ _).trans hn.spin, ?_⟩
  · have htx : tan x < tan θs := tan_lt_tan_of_nonneg_of_lt_pi_div_two hx₀.le h₁ hx.2
    rw [contactCoeff_eq_mul hr hl h₀ h₁ hμ hcx.ne']
    have h2 : tan θs < (r ^ 2 + l ^ 2) / (r ^ 2 * tan θs) := by
      rw [lt_div_iff₀ (by positivity)]
      have h3 : 3 * (r ^ 2 * tan θs ^ 2) < r ^ 2 + l ^ 2 := by
        calc 3 * (r ^ 2 * tan θs ^ 2) = r ^ 2 * (3 * tan θs ^ 2) := by ring
          _ < r ^ 2 * (1 + l ^ 2 / r ^ 2) := by gcongr
          _ = r ^ 2 + l ^ 2 := by field_simp
      nlinarith [mul_pos (pow_pos hr 2) (pow_pos hts 2)]
    exact mul_pos (pow_pos hcx 2) (mul_pos_of_neg_of_neg (by linarith) (by linarith))
  · have h1 := min_le_right k (-H θs / 2)
    have h2 : H x ≤ -min k (-H θs / 2) := by linarith
    calc _ = H x := by rw [hH]
      _ ≤ _ := h2

/-- The square `u` of the angular velocity as a function of the angle, with positive normal force
`(g - l * sin x * u x) / contactCoeff r l μ x` up to the threshold. -/
theorem exists_orbit (hl : 0 < l) (hg : 0 < g) {a θs k : ℝ} (ha : a < θs) (hk : 0 < k)
    (hb₀ : contactCoeff r l μ θs = 0)
    (H : ∀ x ∈ Ioo a θs, (0 < x ∧ x < π / 2) ∧ 0 < contactCoeff r l μ x ∧
      k ≤ sin x * cos x ∧ k ≤ spin r l μ x ∧ 2 * l * spin r l μ x * sin x +
        l ^ 2 / r ^ 2 * (-sin x * (cos x - μ * sin x) + cos x * (-sin x - μ * cos x)) ≤ -k) :
    ∃ (u n : ℝ → ℝ) (x₀ u₀ : ℝ), x₀ ∈ Ioo a θs ∧ 0 < u₀ ∧ ∀ x ∈ Ioo x₀ θs, u₀ ≤ u x ∧ 0 < n x ∧
      n x * contactCoeff r l μ x = g - l * sin x * u x ∧
      HasDerivAt u (2 * (spin r l μ x * n x)) x ∧
      ∃ n', HasDerivAt n n' x ∧ g / k ≤ n' * contactCoeff r l μ x := by
  have hbc : Continuous (contactCoeff r l μ) := by unfold contactCoeff; fun_prop
  have hsc : Continuous (spin r l μ) := by unfold spin; fun_prop
  have hc₁ : Continuous fun x ↦ 2 * spin r l μ x * (l * sin x) :=
    (continuous_const.mul hsc).mul (continuous_const.mul continuous_sin)
  have hc₂ : Continuous fun x ↦ 2 * spin r l μ x * g :=
    (continuous_const.mul hsc).mul continuous_const
  have hsin (x) (hx : x ∈ Ioo a θs) := sin_pos_of_acute (H x hx).1.1 (H x hx).1.2
  have hcos (x) (hx : x ∈ Ioo a θs) := cos_pos_of_acute (H x hx).1.1 (H x hx).1.2
  have hcot (x) (hx : x ∈ Ioo a θs) : cos x / sin x * g ≤ g / k := by
    have hs := hsin x hx
    have hc := hcos x hx
    have hk1 := (H x hx).2.2.1
    have h1 : cos x / sin x ≤ 1 / k := by
      rw [div_le_div_iff₀ hs hk]
      nlinarith [mul_le_of_le_one_right (mul_pos hs hc).le (cos_le_one x), cos_le_one x]
    calc cos x / sin x * g ≤ 1 / k * g := by gcongr
      _ = g / k := by ring
  -- `K` is a lower bound for the normal force
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * g / k ^ 2 := ⟨_, rfl⟩
  have hK₀ : 0 < K := by rw [hK]; positivity
  obtain ⟨x₀, hx₀, hKb⟩ : ∃ x₀ ∈ Ioo a θs, K * contactCoeff r l μ x₀ < g := by
    have h1 : Tendsto (fun x ↦ K * contactCoeff r l μ x) (𝓝[<] θs) (𝓝 0) := by
      have := ((hbc.tendsto θs).const_mul K).mono_left (nhdsWithin_le_nhds (s := Iio θs))
      rwa [hb₀, mul_zero] at this
    obtain ⟨x, hx, hx'⟩ := ((h1.eventually_lt_const hg).and (Ioo_mem_nhdsLT ha)).exists
    exact ⟨x, hx', hx⟩
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, u₀ = (g - K * contactCoeff r l μ x₀) / (l * sin x₀) := ⟨_, rfl⟩
  have hsx₀ := hsin x₀ hx₀
  have hu₀' : 0 < u₀ := by rw [hu₀]; exact div_pos (by linarith) (by positivity)
  obtain ⟨u, hux₀, hu⟩ := exists_linear_ode (a := a) (b := θs)
    (p := fun x ↦ -(2 * spin r l μ x * (l * sin x)) / contactCoeff r l μ x)
    (f := fun x ↦ 2 * spin r l μ x * g / contactCoeff r l μ x)
    (hc₁.neg.continuousOn.div hbc.continuousOn fun x hx ↦ (H x hx).2.1.ne')
    (hc₂.continuousOn.div hbc.continuousOn fun x hx ↦ (H x hx).2.1.ne') hx₀ u₀
  have hu' (x) (hx : x ∈ Ioo a θs) : HasDerivAt u
      (2 * (spin r l μ x * ((g - l * sin x * u x) / contactCoeff r l μ x))) x :=
    (hu x hx).congr_deriv (by ring)
  -- comparison with the constant force `K`
  have hw := nonneg_of_linear_ineq (a := a) (b := θs)
    (p := fun x ↦ cos x / sin x - 2 * spin r l μ x * (l * sin x) / contactCoeff r l μ x)
    (w := fun x ↦ g - l * sin x * u x - K * contactCoeff r l μ x)
    ((continuous_cos.continuousOn.div continuous_sin.continuousOn fun x hx ↦ (hsin x hx).ne').sub
      (hc₁.continuousOn.div hbc.continuousOn fun x hx ↦ (H x hx).2.1.ne')) hx₀
    (fun x hx ↦ ((((hasDerivAt_sin x).const_mul l).mul (hu' x hx)).const_sub g).sub
      ((hasDerivAt_contactCoeff r l μ x).const_mul K)) (fun x hx ↦ ?_)
    (by rw [hux₀, hu₀]; field_simp; simp)
  · refine ⟨u, fun x ↦ (g - l * sin x * u x) / contactCoeff r l μ x, x₀, u₀, hx₀, hu₀', ?_⟩
    have hsub : Ioo x₀ θs ⊆ Ioo a θs := Ioo_subset_Ioo_left hx₀.1.le
    have hn (x) (hx : x ∈ Ico x₀ θs) : K ≤ (g - l * sin x * u x) / contactCoeff r l μ x := by
      have h1 := (H x ⟨hx₀.1.trans_le hx.1, hx.2⟩).2.1
      have h2 := hw x hx
      exact (le_div_iff₀ h1).2 (by linarith)
    have hmono : MonotoneOn u (Ico x₀ θs) := by
      have hsub' : Ico x₀ θs ⊆ Ioo a θs := fun x hx ↦ ⟨hx₀.1.trans_le hx.1, hx.2⟩
      refine monotoneOn_of_deriv_nonneg (convex_Ico x₀ θs)
        (fun x hx ↦ (hu' x (hsub' hx)).continuousAt.continuousWithinAt)
        (fun x hx ↦ ?_) fun x hx ↦ ?_ <;> rw [interior_Ico] at hx
      · exact (hu' x (hsub hx)).differentiableAt.differentiableWithinAt
      · rw [(hu' x (hsub hx)).deriv]
        have h1 := hK₀.trans_le (hn x (Ioo_subset_Ico_self hx))
        have h2 := hk.le.trans (H x (hsub hx)).2.2.2.1
        positivity
    refine fun x hx ↦ ⟨hux₀ ▸ hmono ⟨le_rfl, hx₀.2⟩ (Ioo_subset_Ico_self hx) hx.1.le,
      hK₀.trans_le (hn x (Ioo_subset_Ico_self hx)), div_mul_cancel₀ _ (H x (hsub hx)).2.1.ne',
      hu' x (hsub hx), ?_⟩
    have hb := (H x (hsub hx)).2.1
    refine ⟨_, ((((hasDerivAt_sin x).const_mul l).mul (hu' x (hsub hx))).const_sub g).div
      (hasDerivAt_contactCoeff r l μ x) hb.ne', ?_⟩
    have h1 := hn x (Ioo_subset_Ico_self hx)
    have h2 := (H x (hsub hx)).2.2.2.2
    have h3 := hcot x (hsub hx)
    have h4 : l * cos x * u x ≤ cos x / sin x * g := by
      have h5 : l * sin x * u x ≤ g := by
        have := (hK₀.trans_le h1).le
        rw [le_div_iff₀ hb, zero_mul] at this
        linarith
      have h6 := hsin x (hsub hx)
      have h7 := hcos x (hsub hx)
      calc l * cos x * u x = cos x / sin x * (l * sin x * u x) := by field_simp
        _ ≤ cos x / sin x * g := by gcongr
    have h5 : K * k ≤ (g - l * sin x * u x) / contactCoeff r l μ x *
        -(2 * l * spin r l μ x * sin x + l ^ 2 / r ^ 2 *
          (-sin x * (cos x - μ * sin x) + cos x * (-sin x - μ * cos x))) :=
      mul_le_mul h1 (by linarith) hk.le (hK₀.le.trans h1)
    have h6 : K * k = g / k + g / k := by rw [hK]; field_simp; ring
    have h7 : g / k ≤ -(l * cos x * u x) + (g - l * sin x * u x) / contactCoeff r l μ x *
        -(2 * l * spin r l μ x * sin x + l ^ 2 / r ^ 2 *
          (-sin x * (cos x - μ * sin x) + cos x * (-sin x - μ * cos x))) := by linarith
    refine h7.trans_eq ?_
    simp only [Pi.mul_apply]
    field_simp
    ring
  · obtain ⟨-, hb, hk1, hk2, hk3⟩ := H x hx
    have hs := hsin x hx
    have hc := hcos x hx
    have hcot : cos x / sin x * g ≤ K * k := by
      have h1 : K * k = g / k + g / k := by rw [hK]; field_simp; ring
      have h2 : 0 < g / k := by positivity
      linarith [hcot x hx]
    have h2 : 0 ≤ cos x / sin x * (K * contactCoeff r l μ x) := by positivity
    have h3 := mul_le_mul_of_nonneg_left hk3 hK₀.le
    have e : l * cos x * u x = cos x / sin x * (l * sin x * u x) := by field_simp
    have e2 : l * sin x * (2 * (spin r l μ x * ((g - l * sin x * u x) / contactCoeff r l μ x))) =
        2 * spin r l μ x * (l * sin x) / contactCoeff r l μ x *
          (g - l * sin x * u x - K * contactCoeff r l μ x) +
        K * (2 * l * spin r l μ x * sin x) := by field_simp; ring
    rw [e, e2]
    linarith

/-- **For `μCrit < μ` some sliding motion reaches the Painlevé threshold**, and its normal force
tends to infinity. -/
theorem exists_motion (hm : 0 < m) (hr : 0 < r) (hl : 0 < l) (hg : 0 < g) (hμ : μCrit r l < μ) :
    ∃ θ ω v N t₀ T θs, t₀ < T ∧ SlidingMotion m r l g μ θ ω v N t₀ T ∧ 0 < θs ∧ θs < π / 2 ∧
      μP r l θs = μ ∧ Tendsto θ (𝓝[<] T) (𝓝 θs) ∧ Tendsto N (𝓝[<] T) atTop := by
  obtain ⟨θs, h₀, h₁, hμs, htan⟩ := exists_angle hr hl hμ
  obtain ⟨a, k, ha, hk, H⟩ := exists_interval hr hl h₀ h₁ hμs htan
  have hb₀ : contactCoeff r l μ θs = 0 := by
    rw [contactCoeff_eq hr hl h₀ h₁, hμs, sub_self, mul_zero]
  obtain ⟨u, n, x₀, u₀, hx₀, hu₀, hu⟩ := exists_orbit hl hg ha hk hb₀ H
  have hsub : Ioo x₀ θs ⊆ Ioo a θs := Ioo_subset_Ioo_left hx₀.1.le
  have hμ₀ : 0 < μ := by
    have h1 := μMin_lt_μCrit hr hl
    have h2 : 0 < μMin r l := by unfold μMin; positivity
    linarith
  have hu_pos (x) (hx : x ∈ Ioo x₀ θs) : 0 < u x := hu₀.trans_le (hu x hx).1
  have hω (x) (hx : x ∈ Ioo x₀ θs) : HasDerivAt (fun x ↦ √(u x))
      (spin r l μ x * n x / √(u x)) x :=
    ((hu x hx).2.2.2.1.sqrt (hu_pos x hx).ne').congr_deriv (by field_simp)
  have hωc := continuousOn_of_hasDerivAt hω
  have hω_pos (x) (hx : x ∈ Ioo x₀ θs) : 0 < √(u x) := sqrt_pos.2 (hu_pos x hx)
  have hω_le (x) (hx : x ∈ Ioo x₀ θs) : √(u x) ≤ √(g / (l * k)) := by
    refine sqrt_le_sqrt ?_
    obtain ⟨⟨hx0, hx1⟩, hb, hk1, -, -⟩ := H x (hsub hx)
    have h1 := mul_pos (hu x hx).2.1 hb
    rw [(hu x hx).2.2.1] at h1
    have h2 : k ≤ sin x :=
      hk1.trans (mul_le_of_le_one_right (sin_pos_of_acute hx0 hx1).le (cos_le_one x))
    have h3 := hu_pos x hx
    rw [le_div_iff₀ (by positivity)]
    calc u x * (l * k) ≤ u x * (l * sin x) := by gcongr
      _ ≤ g := by linarith
  -- the force tends to infinity at the threshold angle
  have hn_top : Tendsto n (𝓝[<] θs) atTop := by
    obtain ⟨k', K, -, hK, hnear⟩ := eventually_near hr hl h₀ h₁ hμs
    obtain ⟨y, hy, hnear⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset hx₀.2).1
      (hnear.filter_mono nhdsWithin_le_nhds)
    have hsub' : Ioo y θs ⊆ Ioo x₀ θs := Ioo_subset_Ioo_left hy.1
    refine tendsto_atTop_of_le_deriv (f' := deriv n) (c := g / k / K) hy.2 (by positivity)
      (fun x hx ↦ ?_) fun x hx ↦ ?_ <;> obtain ⟨n', hn', hle⟩ := (hu x (hsub' hx)).2.2.2.2 <;>
      rw [hn'.deriv]
    · exact hn'
    · have hb := (H x (hsub (hsub' hx))).2.1
      have h1 := (hnear hx).coeff
      rw [abs_of_pos hb, abs_sub_comm, abs_of_pos (sub_pos.2 hx.2)] at h1
      have h2 := sub_pos.2 hx.2
      have h3 : 0 < n' := (mul_pos_iff_of_pos_right hb).1
        ((by positivity : 0 < g / k).trans_le hle)
      rw [div_div, div_le_iff₀ (by positivity)]
      exact hle.trans (by gcongr)
  -- time as a function of the angle
  obtain ⟨τ, hτ⟩ := exists_primitive hx₀.2 (hωc.inv₀ fun x hx ↦ (hω_pos x hx).ne')
  -- impulse of the normal force as a function of the angle
  obtain ⟨J, hJ⟩ := exists_primitive (f := fun x ↦ n x / √(u x)) hx₀.2
    (ContinuousOn.div (fun x hx ↦ by
      obtain ⟨n', hn', -⟩ := (hu x hx).2.2.2.2
      exact hn'.continuousAt.continuousWithinAt) hωc
      fun x hx ↦ (hω_pos x hx).ne')
  obtain ⟨c, hc⟩ := nonempty_Ioo.2 hx₀.2
  have hJ_le (x) (hx : x ∈ Ioo c θs) : J x ≤ J c + √(g / (l * k)) / k := by
    have hd (x) (hx : x ∈ Ioo x₀ θs) := (hω x hx).sub ((hJ x hx).const_mul k)
    have hmono : MonotoneOn (fun x ↦ √(u x) - k * J x) (Ioo x₀ θs) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioo x₀ θs) (continuousOn_of_hasDerivAt hd)
        (fun x hx ↦ ?_) fun x hx ↦ ?_ <;> rw [interior_Ioo] at hx
      · exact (hd x hx).differentiableAt.differentiableWithinAt
      · refine (hd x hx).deriv.symm ▸ ?_
        have h1 := (H x (hsub hx)).2.2.2.1
        have h2 := (hu x hx).2.1
        have h3 := hω_pos x hx
        have h4 : k * (n x / √(u x)) ≤ spin r l μ x * n x / √(u x) := by
          rw [mul_div_assoc]
          gcongr
        exact sub_nonneg.2 h4
    have hx' : x ∈ Ioo x₀ θs := ⟨hc.1.trans hx.1, hx.2⟩
    have h1 := hmono hc hx' hx.1.le
    have h2 := hω_le x hx'
    have h3 := hω_pos c hc
    simp only at h1
    rw [← sub_le_iff_le_add', le_div_iff₀ hk]
    linarith
  have hτ_le (x) (hx : x ∈ Ioo x₀ θs) : τ x ≤ τ c + (θs - c) / √u₀ := by
    have hsq : 0 < √u₀ := sqrt_pos.2 hu₀
    have hτmono : MonotoneOn τ (Ioo x₀ θs) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioo x₀ θs) (continuousOn_of_hasDerivAt hτ)
        (fun x hx ↦ ?_) fun x hx ↦ ?_ <;> rw [interior_Ioo] at hx
      · exact (hτ x hx).differentiableAt.differentiableWithinAt
      · rw [(hτ x hx).deriv]
        exact (inv_pos.2 (hω_pos x hx)).le
    have hd (x) (hx : x ∈ Ioo x₀ θs) := ((hasDerivAt_id' x).div_const (√u₀)).sub (hτ x hx)
    have hmono : MonotoneOn (fun x ↦ x / √u₀ - τ x) (Ioo x₀ θs) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioo x₀ θs) (continuousOn_of_hasDerivAt hd)
        (fun x hx ↦ ?_) fun x hx ↦ ?_ <;> rw [interior_Ioo] at hx
      · exact (hd x hx).differentiableAt.differentiableWithinAt
      · refine (hd x hx).deriv.symm ▸ ?_
        rw [one_div, sub_nonneg]
        exact inv_anti₀ hsq (sqrt_le_sqrt (hu x hx).1)
    obtain hxc | hxc := le_total x c
    · have h1 : 0 < (θs - c) / √u₀ := div_pos (sub_pos.2 hc.2) hsq
      linarith [hτmono hx hc hxc]
    · have h1 := hmono hc hx hxc
      have h2 : x / √u₀ ≤ θs / √u₀ := by
        have := hx.2
        gcongr
      simp only at h1
      rw [sub_div]
      linarith
  obtain ⟨T, φ, hcT, hφ, hφd, hφT⟩ :=
    exists_inverse hτ (fun x hx ↦ inv_pos.2 (hω_pos x hx)) hτ_le hc
  have hφ' (t) (ht : t ∈ Ioo (τ c) T) : φ t ∈ Ioo x₀ θs := ⟨hc.1.trans (hφ t ht).1, (hφ t ht).2⟩
  have hφd' (t) (ht : t ∈ Ioo (τ c) T) : HasDerivAt φ (√(u (φ t))) t := by
    simpa only [Pi.inv_apply, inv_inv] using hφd t ht
  obtain ⟨V, hV⟩ : ∃ V, V = l * √(g / (l * k)) + μ * (J c + √(g / (l * k)) / k) := ⟨_, rfl⟩
  refine ⟨φ, fun t ↦ √(u (φ t)), fun t ↦ l * sin (φ t) * √(u (φ t)) + μ * J (φ t) - (V + 1),
    fun t ↦ m * n (φ t), τ c, T, θs, hcT, ⟨fun t ht ↦ (H _ (hsub (hφ' t ht))).1, hφd',
      fun t ht ↦ ?_, fun t ht ↦ ?_⟩, h₀, h₁, hμs, hφT, ?_⟩
  · have h1 := hω_le _ (hφ' t ht)
    have h2 := hJ_le _ (hφ t ht)
    have h3 := hω_pos _ (hφ' t ht)
    have h4 : l * sin (φ t) * √(u (φ t)) ≤ l * √(g / (l * k)) := by
      calc l * sin (φ t) * √(u (φ t)) ≤ l * 1 * √(u (φ t)) := by
            gcongr
            exact sin_le_one _
        _ ≤ l * √(g / (l * k)) := by rw [mul_one]; gcongr
    have h5 : μ * J (φ t) ≤ μ * (J c + √(g / (l * k)) / k) := by gcongr
    linarith
  · have hx := hφ' t ht
    have hω₀ := hω_pos _ hx
    obtain ⟨-, hn₀, hnb, -, -⟩ := hu _ hx
    have hφt := hφd' t ht
    have hωt : HasDerivAt (fun t ↦ √(u (φ t))) (spin r l μ (φ t) * n (φ t)) t :=
      ((hω _ hx).comp t hφt).congr_deriv (by field_simp)
    have hJt : HasDerivAt (fun t ↦ J (φ t)) (n (φ t)) t :=
      ((hJ _ hx).comp t hφt).congr_deriv (by field_simp)
    refine ⟨_, _, μ * (m * n (φ t)),
      (((hφt.sin.const_mul l).mul hωt).add (hJt.const_mul μ)).sub_const _, hωt,
      ⟨⟨?_, ?_, ?_, rfl⟩, by positivity, le_rfl, mul_zero _⟩⟩
    · ring
    · have hsq : √(u (φ t)) ^ 2 = u (φ t) := sq_sqrt (hu_pos _ hx).le
      rw [hsq]
      rw [contactCoeff] at hnb
      rw [spin]
      linear_combination -m * hnb
    · rw [spin]
      field_simp
  · refine (hn_top.comp (tendsto_nhdsWithin_iff.2 ⟨hφT, ?_⟩)).const_mul_atTop hm
    filter_upwards [Ioo_mem_nhdsLT hcT] with t ht using (hφ t ht).2

theorem reachesThreshold_of_μCrit_lt (hm : 0 < m) (hr : 0 < r) (hl : 0 < l) (hg : 0 < g)
    (hμ : μCrit r l < μ) : ReachesThreshold m r l g μ := by
  obtain ⟨θ, ω, v, N, t₀, T, θs, ht, h, h₀, h₁, hμs, hT, -⟩ := exists_motion hm hr hl hg hμ
  exact ⟨θ, ω, v, N, t₀, T, θs, ht, h, h₀, h₁, hμs, hT⟩

theorem forceDiverges_of_μCrit_lt (hm : 0 < m) (hr : 0 < r) (hl : 0 < l) (hg : 0 < g)
    (hμ : μCrit r l < μ) : ForceDiverges m r l g μ := by
  obtain ⟨θ, ω, v, N, t₀, T, θs, ht, h, -, -, -, -, hN⟩ := exists_motion hm hr hl hg hμ
  exact ⟨θ, ω, v, N, t₀, T, ht, h, hN⟩

/-- **Reaching the threshold.** A sliding motion can reach the Painlevé threshold exactly when the
friction coefficient is larger than `μCrit r l`. -/
theorem reachesThreshold_iff (hm : 0 < m) (hr : 0 < r) (hl : 0 < l) (hg : 0 < g) :
    ReachesThreshold m r l g μ ↔ μCrit r l < μ :=
  ⟨μCrit_lt_of_reachesThreshold hm hr hl hg, reachesThreshold_of_μCrit_lt hm hr hl hg⟩

/-- The result of Génot and Brogliato for the uniform rod, with the critical value
`8 / (3 * √3)`. -/
theorem rod_reachesThreshold_iff (hm : 0 < m) (hl : 0 < l) (hg : 0 < g) :
    ReachesThreshold m (rodRadius l) l g μ ↔ 8 / (3 * √3) < μ := by
  rw [reachesThreshold_iff hm (by unfold rodRadius; positivity) hl hg, μCrit_rod hl]

end LeanPainleve
