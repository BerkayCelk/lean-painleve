import LeanPainleve.Inconsistency

/-!
# How many consistent solutions are there?

A solution is determined by its normal force `N`, so solutions are counted by the set
`normalForces` of admissible normal forces. The threshold `μP r l θ` and the sign of
`g - l * sin θ * ω ^ 2` decide between a unique solution, none, two, and infinitely many.
-/

namespace LeanPainleve

open Real

variable {m r l g μ θ ω : ℝ}

/-- Normal forces of the consistent solutions. -/
def normalForces (m r l g μ θ ω : ℝ) : Set ℝ :=
  {N | ∃ a aₙ α F, SlidingContact m r l g μ θ ω a aₙ α N F}

theorem hasConsistentSolution_iff_nonempty :
    HasConsistentSolution m r l g μ θ ω ↔ (normalForces m r l g μ θ ω).Nonempty :=
  ⟨fun ⟨a, aₙ, α, N, F, h⟩ ↦ ⟨N, a, aₙ, α, F, h⟩, fun ⟨N, a, aₙ, α, F, h⟩ ↦ ⟨a, aₙ, α, N, F, h⟩⟩

/-- The normal force determines the friction force and all accelerations. -/
theorem SlidingDynamics.unique_of_normal {a aₙ α N F a' aₙ' α' F' : ℝ} (hm : 0 < m) (hr : 0 < r)
    (h : SlidingDynamics m r l g μ θ ω a aₙ α N F)
    (h' : SlidingDynamics m r l g μ θ ω a' aₙ' α' N F') :
    a = a' ∧ aₙ = aₙ' ∧ α = α' ∧ F = F' := by
  have hF : F = F' := h.coulomb.trans h'.coulomb.symm
  subst hF
  have hα : α = α' := by
    apply mul_left_cancel₀ (by positivity : m * r ^ 2 ≠ 0)
    rw [h.euler, h'.euler]
  subst hα
  refine ⟨?_, ?_, rfl, rfl⟩ <;> apply mul_left_cancel₀ hm.ne'
  · linear_combination h.newton_x - h'.newton_x
  · linear_combination h.newton_y - h'.newton_y

/-- The equations of motion can be solved for any prescribed normal force. -/
theorem exists_slidingDynamics (hm : 0 < m) (hr : 0 < r) (N : ℝ) :
    ∃ a aₙ α F, SlidingDynamics m r l g μ θ ω a aₙ α N F := by
  obtain ⟨α, hα⟩ : ∃ α, m * r ^ 2 * α = l * N * (μ * sin θ - cos θ) :=
    ⟨l * N * (μ * sin θ - cos θ) / (m * r ^ 2), mul_div_cancel₀ _ (by positivity)⟩
  refine ⟨μ * N / m + l * cos θ * ω ^ 2 + l * sin θ * α,
    (N - m * g) / m - l * cos θ * α + l * sin θ * ω ^ 2, α, μ * N, ?_, ?_, ?_, rfl⟩
  · field_simp
    ring
  · field_simp
    ring
  · linear_combination hα

/-- The contact problem is a scalar linear complementarity problem for `N`. -/
theorem mem_normalForces_iff (hm : 0 < m) (hr : 0 < r) {N : ℝ} :
    N ∈ normalForces m r l g μ θ ω ↔
      0 ≤ N ∧ 0 ≤ N * contactCoeff r l μ θ - m * (g - l * sin θ * ω ^ 2) ∧
        N * (N * contactCoeff r l μ θ - m * (g - l * sin θ * ω ^ 2)) = 0 := by
  constructor
  · rintro ⟨a, aₙ, α, F, h⟩
    rw [← h.normal_accel_eq hr]
    exact ⟨h.normal_nonneg, mul_nonneg hm.le h.accel_nonneg,
      by linear_combination m * h.complementarity⟩
  · rintro ⟨hN, ha, hc⟩
    obtain ⟨a, aₙ, α, F, h⟩ := exists_slidingDynamics (g := g) (μ := μ) (θ := θ) (ω := ω) hm hr N
    rw [← h.normal_accel_eq hr] at ha hc
    exact ⟨a, aₙ, α, F, h, hN, nonneg_of_mul_nonneg_right ha hm,
      mul_left_cancel₀ hm.ne' (by linear_combination hc)⟩

theorem contactCoeff_neg_iff (hr : 0 < r) (hl : 0 < l) (h₀ : 0 < θ) (h₁ : θ < π / 2) :
    contactCoeff r l μ θ < 0 ↔ μP r l θ < μ := by
  rw [← not_le, contactCoeff_eq hr hl h₀ h₁,
    mul_nonneg_iff_of_pos_left (contactCoeff_factor_pos hr hl h₀ h₁), not_le, sub_neg]

theorem contactCoeff_eq_zero_iff (hr : 0 < r) (hl : 0 < l) (h₀ : 0 < θ) (h₁ : θ < π / 2) :
    contactCoeff r l μ θ = 0 ↔ μ = μP r l θ := by
  rw [le_antisymm_iff, contactCoeff_nonpos_iff hr hl h₀ h₁, ← not_lt (b := (0 : ℝ)),
    contactCoeff_neg_iff hr hl h₀ h₁, not_lt, and_comm, ← le_antisymm_iff]

/-- The normal force of maintained contact (`aₙ = 0`), for `contactCoeff r l μ θ ≠ 0`. -/
noncomputable def contactForce (m r l g μ θ ω : ℝ) : ℝ :=
  m * (g - l * sin θ * ω ^ 2) / contactCoeff r l μ θ

/-- Slow rotation, `μ < μP r l θ`: exactly one solution, with maintained contact. -/
theorem normalForces_of_slow_of_lt (hm : 0 < m) (hr : 0 < r) (hl : 0 < l) (h₀ : 0 < θ)
    (h₁ : θ < π / 2) (hg : l * sin θ * ω ^ 2 < g) (hμ : μ < μP r l θ) :
    normalForces m r l g μ θ ω = {contactForce m r l g μ θ ω} := by
  have hB := (contactCoeff_pos_iff hr hl h₀ h₁).2 hμ
  have hd := mul_pos hm (sub_pos.2 hg)
  ext N
  rw [mem_normalForces_iff hm hr, Set.mem_singleton_iff, contactForce, eq_div_iff hB.ne']
  constructor
  · rintro ⟨-, ha, hc⟩
    rcases mul_eq_zero.1 hc with rfl | h
    · linarith
    · linarith
  · intro h
    have hN : 0 < N := pos_of_mul_pos_left (h ▸ hd) hB.le
    exact ⟨hN.le, by linarith, by rw [h]; ring⟩

/-- Slow rotation, `μP r l θ ≤ μ`: no solution (the Painlevé paradox). -/
theorem normalForces_of_slow_of_ge (hm : 0 < m) (hr : 0 < r) (hl : 0 < l) (h₀ : 0 < θ)
    (h₁ : θ < π / 2)
    (hg : l * sin θ * ω ^ 2 < g) (hμ : μP r l θ ≤ μ) : normalForces m r l g μ θ ω = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty, ← hasConsistentSolution_iff_nonempty]
  exact no_solution_of_μP_le hm hr hl h₀ h₁ hg hμ

/-- Fast rotation, `μ ≤ μP r l θ`: exactly one solution, lift-off. -/
theorem normalForces_of_fast_of_le (hm : 0 < m) (hr : 0 < r) (hl : 0 < l) (h₀ : 0 < θ)
    (h₁ : θ < π / 2)
    (hg : g < l * sin θ * ω ^ 2) (hμ : μ ≤ μP r l θ) : normalForces m r l g μ θ ω = {0} := by
  have hB := not_lt.1 (mt (contactCoeff_neg_iff hr hl h₀ h₁).1 (not_lt.2 hμ))
  have hd := mul_pos hm (sub_pos.2 hg)
  ext N
  rw [mem_normalForces_iff hm hr, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hN, -, hc⟩
    rcases mul_eq_zero.1 hc with h | h
    · exact h
    · linarith [mul_nonneg hN hB]
  · rintro rfl
    exact ⟨le_rfl, by linarith, zero_mul _⟩

/-- Fast rotation, `μP r l θ < μ`: lift-off and maintained contact are both consistent. -/
theorem normalForces_of_fast_of_gt (hm : 0 < m) (hr : 0 < r) (hl : 0 < l) (h₀ : 0 < θ)
    (h₁ : θ < π / 2) (hg : g < l * sin θ * ω ^ 2) (hμ : μP r l θ < μ) :
    normalForces m r l g μ θ ω = {0, contactForce m r l g μ θ ω} ∧
      0 < contactForce m r l g μ θ ω := by
  have hB := (contactCoeff_neg_iff hr hl h₀ h₁).2 hμ
  have hd := mul_pos hm (sub_pos.2 hg)
  have hpos : 0 < contactForce m r l g μ θ ω := div_pos_of_neg_of_neg (by linarith) hB
  refine ⟨?_, hpos⟩
  ext N
  rw [mem_normalForces_iff hm hr, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hNB : contactForce m r l g μ θ ω * contactCoeff r l μ θ = m * (g - l * sin θ * ω ^ 2) :=
    div_mul_cancel₀ _ hB.ne
  constructor
  · rintro ⟨-, -, hc⟩
    refine (mul_eq_zero.1 hc).imp_right fun h ↦ ?_
    rw [contactForce, eq_div_iff hB.ne]
    linarith
  · rintro (rfl | rfl)
    · exact ⟨le_rfl, by linarith, zero_mul _⟩
    · exact ⟨hpos.le, by rw [hNB, sub_self], by rw [hNB, sub_self, mul_zero]⟩

/-- Fast rotation, `μP r l θ < μ`: exactly two solutions. -/
theorem ncard_normalForces_of_fast_of_gt (hm : 0 < m) (hr : 0 < r) (hl : 0 < l) (h₀ : 0 < θ)
    (h₁ : θ < π / 2)
    (hg : g < l * sin θ * ω ^ 2) (hμ : μP r l θ < μ) : (normalForces m r l g μ θ ω).ncard = 2 := by
  obtain ⟨h, hpos⟩ := normalForces_of_fast_of_gt hm hr hl h₀ h₁ hg hμ
  rw [h, Set.ncard_pair hpos.ne]

/-- Borderline rotation, `μ ≠ μP r l θ`: only the zero normal force. -/
theorem normalForces_of_eq_of_ne (hm : 0 < m) (hr : 0 < r) (hl : 0 < l) (h₀ : 0 < θ)
    (h₁ : θ < π / 2)
    (hg : l * sin θ * ω ^ 2 = g) (hμ : μ ≠ μP r l θ) : normalForces m r l g μ θ ω = {0} := by
  have hB := mt (contactCoeff_eq_zero_iff hr hl h₀ h₁).1 hμ
  ext N
  rw [mem_normalForces_iff hm hr, hg, Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, -, hc⟩
    simpa [hB] using hc
  · rintro rfl
    simp

/-- Borderline rotation at the threshold: every nonnegative normal force is consistent. -/
theorem normalForces_of_eq_of_eq (hm : 0 < m) (hr : 0 < r) (hl : 0 < l) (h₀ : 0 < θ)
    (h₁ : θ < π / 2)
    (hg : l * sin θ * ω ^ 2 = g) (hμ : μ = μP r l θ) : normalForces m r l g μ θ ω = Set.Ici 0 := by
  have hB := (contactCoeff_eq_zero_iff hr hl h₀ h₁).2 hμ
  ext N
  rw [mem_normalForces_iff hm hr, hg, hB, Set.mem_Ici]
  simp

end LeanPainleve
