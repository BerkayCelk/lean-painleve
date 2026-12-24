import LeanPainleve.Mechanism

/-!
# Mechanisms with one shape variable

Explicit coefficients for `E = ℝ`, the rigid body as an example, and the gap statement: close to a
configuration where the paradox first appears, no state satisfies the condition for a diverging
force.
-/

namespace LeanPainleve

open Real Filter Topology

namespace Mechanism

section Jam

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The local condition for a slip motion to approach a singular state with a force that tends to
infinity: both coefficients of the force equation vanish at `(φ, w)`, and `slipCoeff` falls faster
than the force can lower `slipLoad`. -/
structure JamState (M : Mechanism E) (g μ : ℝ) (φ w : E) : Prop where
  coeff_eq : M.slipCoeff μ φ = 0
  load_eq : M.slipLoad g φ w = 0
  rate_lt : fderiv ℝ (M.slipCoeff μ) φ w < fderiv ℝ (M.slipLoad g φ) w (M.response μ φ)
  rate_neg : fderiv ℝ (M.slipLoad g φ) w (M.response μ φ) < 0

end Jam

variable (M : Mechanism ℝ) {g μ μ₀ φ φ₀ w : ℝ}

/-- Inertia of the shape variable. -/
noncomputable def k (φ : ℝ) : ℝ := M.K φ 1 1

/-- Coefficient of `w ^ 2` in `slipLoad`. -/
noncomputable def β (φ : ℝ) : ℝ :=
  fderiv ℝ M.K φ 1 1 1 * fderiv ℝ M.Y φ 1 / (2 * M.k φ) - fderiv ℝ (fderiv ℝ M.Y) φ 1 1

theorem k_pos (φ : ℝ) : 0 < M.k φ := M.K_pos φ 1 one_ne_zero

theorem apply_real (f : ℝ →L[ℝ] ℝ) (x : ℝ) : f x = x * f 1 := by
  have := f.map_smul x 1
  simpa using this

theorem apply_real₂ (f : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) (x y : ℝ) : f x y = x * y * f 1 1 := by
  have h : f x = x • f 1 := by simpa using f.map_smul x 1
  rw [h, smul_apply, apply_real, smul_eq_mul]
  ring

theorem solve_real (φ : ℝ) (f : ℝ →L[ℝ] ℝ) : M.solve φ f = f 1 / M.k φ := by
  have h := DFunLike.congr_fun (M.K_solve φ f) 1
  rw [apply_real₂, mul_one] at h
  rw [eq_div_iff (M.k_pos φ).ne']
  exact h

theorem response_real (μ φ : ℝ) :
    M.response μ φ = (fderiv ℝ M.Y φ 1 + μ * fderiv ℝ M.X φ 1) / M.k φ := by
  rw [response, solve_real]
  simp

theorem slipCoeff_real (μ φ : ℝ) : M.slipCoeff μ φ =
    1 / M.mass + fderiv ℝ M.Y φ 1 * (fderiv ℝ M.Y φ 1 + μ * fderiv ℝ M.X φ 1) / M.k φ := by
  rw [slipCoeff, apply_real, response_real]
  ring

theorem slipLoad_real (g φ w : ℝ) : M.slipLoad g φ w = -g + M.β φ * w ^ 2 := by
  have hk := (M.k_pos φ).ne'
  have h : fderiv ℝ M.K φ w w 1 = w ^ 2 * fderiv ℝ M.K φ 1 1 1 := by
    have : fderiv ℝ M.K φ w = w • fderiv ℝ M.K φ 1 := by simp
    rw [this, smul_apply, smul_apply, apply_real₂, smul_eq_mul]
    ring
  rw [slipLoad, solve_real, inertial_apply, apply_real (fderiv ℝ M.Y φ),
    apply_real₂ (fderiv ℝ (fderiv ℝ M.Y) φ), apply_real₂ (fderiv ℝ M.K φ 1), h, β]
  field_simp
  ring

theorem fderiv_slipLoad_real (g φ w v : ℝ) :
    fderiv ℝ (M.slipLoad g φ) w v = 2 * M.β φ * w * v := by
  have h : HasDerivAt (M.slipLoad g φ) (M.β φ * (2 * w)) w := by
    have := (((hasDerivAt_pow 2 w).const_mul (M.β φ)).const_add (-g))
    refine (this.congr_deriv (by simp)).congr_of_eventuallyEq (.of_forall fun x ↦ ?_)
    exact M.slipLoad_real g φ x
  rw [apply_real, fderiv_apply_one_eq_deriv, h.deriv]
  ring

/-! ### The gap -/

theorem contDiff_dX : ContDiff ℝ 1 fun φ ↦ fderiv ℝ M.X φ 1 :=
  (M.smooth_X.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem contDiff_dY : ContDiff ℝ 1 fun φ ↦ fderiv ℝ M.Y φ 1 :=
  (M.smooth_Y.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem contDiff_k : ContDiff ℝ 1 M.k :=
  (M.smooth_K.clm_apply contDiff_const).clm_apply contDiff_const

theorem continuous_β : Continuous M.β := by
  have h1 : Continuous fun φ ↦ fderiv ℝ M.K φ 1 1 1 :=
    (((M.smooth_K.continuous_fderiv (by norm_num)).clm_apply continuous_const).clm_apply
      continuous_const).clm_apply continuous_const
  have h2 : Continuous fun φ ↦ fderiv ℝ (fderiv ℝ M.Y) φ 1 1 :=
    (((M.smooth_Y.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)).clm_apply
      continuous_const).clm_apply continuous_const
  exact ((h1.mul M.contDiff_dY.continuous).div (continuous_const.mul M.contDiff_k.continuous)
    fun φ ↦ (mul_pos two_pos (M.k_pos φ)).ne').sub h2

theorem contDiff_slipCoeff : ContDiff ℝ 1 fun q : ℝ × ℝ ↦ M.slipCoeff q.1 q.2 := by
  simp only [slipCoeff_real]
  exact contDiff_const.add (((M.contDiff_dY.comp contDiff_snd).mul
    ((M.contDiff_dY.comp contDiff_snd).add
      (contDiff_fst.mul (M.contDiff_dX.comp contDiff_snd)))).div
    (M.contDiff_k.comp contDiff_snd) fun q ↦ (M.k_pos q.2).ne')

theorem continuous_deriv_slipCoeff :
    Continuous fun q : ℝ × ℝ ↦ fderiv ℝ (M.slipCoeff q.1) q.2 1 := by
  have h : ∀ q : ℝ × ℝ, fderiv ℝ (M.slipCoeff q.1) q.2 1 =
      fderiv ℝ (fun q : ℝ × ℝ ↦ M.slipCoeff q.1 q.2) q (0, 1) := fun q ↦ by
    have h1 := (M.contDiff_slipCoeff.differentiable (by norm_num) q).hasFDerivAt
    have h2 : HasFDerivAt (fun x : ℝ ↦ (q.1, x)) (ContinuousLinearMap.inr ℝ ℝ ℝ) q.2 :=
      hasFDerivAt_prodMk_right q.1 q.2
    have h3 := h1.comp q.2 h2
    have h4 := h3.fderiv
    change fderiv ℝ (M.slipCoeff q.1) q.2 = _ at h4
    rw [h4]
    simp
  simp only [h]
  exact (M.contDiff_slipCoeff.continuous_fderiv (by norm_num)).clm_apply continuous_const

/-- **Gap.** Let the paradox first appear at `(μ₀, φ₀)`: `slipCoeff μ₀` vanishes at `φ₀` and is
nonnegative nearby. If `β φ₀ ≠ 0`, then no state with friction coefficient close to `μ₀` and shape
close to `φ₀` satisfies the condition for a diverging force. -/
theorem eventually_not_jamState (h₀ : M.slipCoeff μ₀ φ₀ = 0)
    (hmin : ∀ᶠ φ in 𝓝 φ₀, 0 ≤ M.slipCoeff μ₀ φ) (hβ : M.β φ₀ ≠ 0) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (μ₀, φ₀), ∀ g w, 0 < g → ¬ M.JamState g q.1 q.2 w := by
  have hcβ : Continuous fun q : ℝ × ℝ ↦ M.β q.2 := M.continuous_β.comp continuous_snd
  rcases hβ.lt_or_gt with hβ | hβ
  · filter_upwards [hcβ.continuousAt.eventually_lt (continuousAt_const (y := 0)) hβ]
      with q hq g w hg h
    have := h.load_eq
    rw [slipLoad_real] at this
    nlinarith [sq_nonneg w]
  · have hd : fderiv ℝ (M.slipCoeff μ₀) φ₀ = 0 :=
      IsLocalMin.fderiv_eq_zero (by filter_upwards [hmin] with φ h; rwa [h₀])
    have hG : M.response μ₀ φ₀ ≠ 0 := by
      intro h
      rw [slipCoeff, h, map_zero, add_zero] at h₀
      exact (one_div_pos.2 M.mass_pos).ne' h₀
    have hcG : Continuous fun q : ℝ × ℝ ↦ M.response q.1 q.2 := by
      simp only [response_real]
      exact ((M.contDiff_dY.continuous.comp continuous_snd).add (continuous_fst.mul
        (M.contDiff_dX.continuous.comp continuous_snd))).div
        (M.contDiff_k.continuous.comp continuous_snd) fun q ↦ (M.k_pos q.2).ne'
    have key : |fderiv ℝ (M.slipCoeff μ₀) φ₀ 1| < |2 * M.β φ₀ * M.response μ₀ φ₀| := by
      rw [hd, zero_apply, abs_zero]
      exact abs_pos.2 (mul_ne_zero (mul_ne_zero two_ne_zero hβ.ne') hG)
    filter_upwards [(M.continuous_deriv_slipCoeff.abs.continuousAt (x := (μ₀, φ₀))).eventually_lt
      (((continuous_const.mul hcβ).mul hcG).abs.continuousAt) key] with q hq g w hg h
    have h1 := h.rate_lt
    have h2 := h.rate_neg
    rw [fderiv_slipLoad_real] at h1 h2
    rw [apply_real] at h1
    have h3 : |2 * M.β q.2 * M.response q.1 q.2| * |w| <
        |fderiv ℝ (M.slipCoeff q.1) q.2 1| * |w| := by
      rw [← abs_mul, ← abs_mul, abs_of_neg (by linarith), abs_of_neg (by linarith)]
      linarith
    exact absurd (lt_of_mul_lt_mul_right h3 (abs_nonneg w)) hq.not_gt

/-- Close to a configuration where the paradox first appears, the rate of `slipLoad` exceeds the
rate of `slipCoeff` wherever `slipLoad` vanishes. -/
theorem eventually_rate_lt (h₀ : M.slipCoeff μ₀ φ₀ = 0)
    (hmin : ∀ᶠ φ in 𝓝 φ₀, 0 ≤ M.slipCoeff μ₀ φ) (hβ : M.β φ₀ ≠ 0) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (μ₀, φ₀), ∀ g w, 0 < g → M.slipLoad g q.2 w = 0 →
      fderiv ℝ (M.slipCoeff q.1) q.2 w * fderiv ℝ (M.slipLoad g q.2) w (M.response q.1 q.2) <
        fderiv ℝ (M.slipLoad g q.2) w (M.response q.1 q.2) ^ 2 := by
  have hcβ : Continuous fun q : ℝ × ℝ ↦ M.β q.2 := M.continuous_β.comp continuous_snd
  have hd : fderiv ℝ (M.slipCoeff μ₀) φ₀ = 0 :=
    IsLocalMin.fderiv_eq_zero (by filter_upwards [hmin] with φ h; rwa [h₀])
  have hG : M.response μ₀ φ₀ ≠ 0 := by
    intro h
    rw [slipCoeff, h, map_zero, add_zero] at h₀
    exact (one_div_pos.2 M.mass_pos).ne' h₀
  have hcG : Continuous fun q : ℝ × ℝ ↦ M.response q.1 q.2 := by
    simp only [response_real]
    exact ((M.contDiff_dY.continuous.comp continuous_snd).add (continuous_fst.mul
      (M.contDiff_dX.continuous.comp continuous_snd))).div
      (M.contDiff_k.continuous.comp continuous_snd) fun q ↦ (M.k_pos q.2).ne'
  have key : |fderiv ℝ (M.slipCoeff μ₀) φ₀ 1| < |2 * M.β φ₀ * M.response μ₀ φ₀| := by
    rw [hd, zero_apply, abs_zero]
    exact abs_pos.2 (mul_ne_zero (mul_ne_zero two_ne_zero hβ) hG)
  filter_upwards [(M.continuous_deriv_slipCoeff.abs.continuousAt (x := (μ₀, φ₀))).eventually_lt
    (((continuous_const.mul hcβ).mul hcG).abs.continuousAt) key] with q hq g w hg h
  have hw : w ≠ 0 := by
    rintro rfl
    rw [slipLoad_real] at h
    simp [hg.ne'] at h
  rw [fderiv_slipLoad_real, apply_real (fderiv ℝ (M.slipCoeff q.1) q.2)]
  have h1 : |w * fderiv ℝ (M.slipCoeff q.1) q.2 1| < |2 * M.β q.2 * w * M.response q.1 q.2| := by
    have h2 : 2 * M.β q.2 * w * M.response q.1 q.2 = w * (2 * M.β q.2 * M.response q.1 q.2) := by
      ring
    rw [h2, abs_mul, abs_mul w]
    exact mul_lt_mul_of_pos_left hq (abs_pos.2 hw)
  generalize w * fderiv ℝ (M.slipCoeff q.1) q.2 1 = x at h1
  generalize 2 * M.β q.2 * w * M.response q.1 q.2 = y at h1
  calc x * y ≤ |x| * |y| := (le_abs_self _).trans (abs_mul x y).le
    _ < |y| * |y| := mul_lt_mul_of_pos_right h1 ((abs_nonneg x).trans_lt h1)
    _ = y ^ 2 := by rw [abs_mul_abs_self, pow_two]

end Mechanism

/-! ### The rigid body as a mechanism -/

/-- The rigid body of `LeanPainleve/Defs.lean`; the shape variable is the angle. -/
noncomputable def rigidBody (m r l : ℝ) (hm : 0 < m) (hr : 0 < r) : Mechanism ℝ where
  mass := m
  X θ := l * cos θ
  Y θ := l * sin θ
  K _ := (m * r ^ 2) • ContinuousLinearMap.mul ℝ ℝ
  mass_pos := hm
  smooth_X := contDiff_const.mul contDiff_cos
  smooth_Y := contDiff_const.mul contDiff_sin
  smooth_K := contDiff_const
  K_symm _ w e := by simp [mul_comm]
  K_pos _ w hw := by
    have := mul_self_pos.2 hw
    simp only [smul_apply, ContinuousLinearMap.mul_apply', smul_eq_mul]
    positivity

variable {m r l g μ θ ω a aₙ α N F : ℝ}

/-- For the rigid body the general definition is the one used in the rest of the library. -/
theorem rigidBody_slipContact_iff (hm : 0 < m) (hr : 0 < r) :
    (rigidBody m r l hm hr).SlipContact g μ θ ω α a aₙ N F ↔
      SlidingContact m r l g μ θ ω a aₙ α N F := by
  have hX : fderiv ℝ (rigidBody m r l hm hr).X = fun θ ↦ (-(l * sin θ)) • (1 : ℝ →L[ℝ] ℝ) := by
    ext θ
    have : HasDerivAt (rigidBody m r l hm hr).X (l * -sin θ) θ := (hasDerivAt_cos θ).const_mul l
    simp [this.deriv]
  have hY : fderiv ℝ (rigidBody m r l hm hr).Y = fun θ ↦ (l * cos θ) • (1 : ℝ →L[ℝ] ℝ) := by
    ext θ
    have : HasDerivAt (rigidBody m r l hm hr).Y (l * cos θ) θ := (hasDerivAt_sin θ).const_mul l
    simp [this.deriv]
  have hX2 : fderiv ℝ (fderiv ℝ (rigidBody m r l hm hr).X) θ ω ω = -(l * cos θ) * ω ^ 2 := by
    have h : HasDerivAt (fun θ ↦ (-(l * sin θ)) • (1 : ℝ →L[ℝ] ℝ)) ((-(l * cos θ)) • 1) θ :=
      ((hasDerivAt_sin θ).const_mul l).neg.smul_const (1 : ℝ →L[ℝ] ℝ)
    rw [hX, h.hasFDerivAt.fderiv]
    simp; ring
  have hY2 : fderiv ℝ (fderiv ℝ (rigidBody m r l hm hr).Y) θ ω ω = -(l * sin θ) * ω ^ 2 := by
    have h : HasDerivAt (fun θ ↦ (l * cos θ) • (1 : ℝ →L[ℝ] ℝ)) ((l * -sin θ) • 1) θ :=
      ((hasDerivAt_cos θ).const_mul l).smul_const (1 : ℝ →L[ℝ] ℝ)
    rw [hY, h.hasFDerivAt.fderiv]
    simp; ring
  have hK : fderiv ℝ (rigidBody m r l hm hr).K = 0 := by
    ext1 θ
    exact fderiv_const_apply _
  have hK0 : ∀ x y, (rigidBody m r l hm hr).K θ x y = m * r ^ 2 * (x * y) := fun x y ↦ by
    simp [rigidBody]
  have hM : (rigidBody m r l hm hr).mass = m := rfl
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7⟩
    have h3 := h3 1
    rw [hX2, hX, hM] at h1
    rw [hY2, hY, hM] at h2
    rw [hK, hK0, hX, hY] at h3
    simp at h1 h2 h3
    exact ⟨⟨by linarith, by linarith, by linarith, h4⟩, h5, h6, h7⟩
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7⟩
    refine ⟨⟨?_, ?_, fun e ↦ ?_⟩, h4, h5, h6, h7⟩
    · rw [hX2, hX, hM]; simp; linarith
    · rw [hY2, hY, hM]; simp; linarith
    · rw [hK, hK0, hX, hY]; simp; linear_combination e * h3

end LeanPainleve
