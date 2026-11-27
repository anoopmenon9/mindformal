import MindFormal.Chapters.Ch12.Judgment
set_option linter.style.header false

namespace MindFormal.Judgment
noncomputable section
open scoped BigOperators
variable {A : Type*} [Fintype A]

/-- J5's necessary-and-sufficient support requirement for any finite positive
distribution. L is the complete positive unreported load; this is explicitly a
settled target comparison, not a claim about arbitrary noisy activities. -/
theorem positive_support_iff {χ g L : ℝ} (hχ : 0 < χ) (hL : 0 < L)
    (π Z : A → ℝ) (hπ : ∑ i, π i = 1) (hπpos : ∀ i, 0 < π i)
    (hZ : ∀ i, 0 ≤ Z i) :
    (∀ i, normalizedTarget L g Z i / χ = π i) ↔
      χ + (Fintype.card A : ℝ) * g < 1 ∧
      ∀ i, Z i = L / (1 - (Fintype.card A : ℝ) * g - χ) * (g + χ * π i) := by
  have hp := pool_pos L Z hL hZ
  constructor
  · intro h
    have hs : ∀ i, Z i = pool L Z * (g + χ * π i) := by
      intro i
      have he := (SupportRead.settled_calibration_iff hχ (hπpos i).le Z i).mp (h i)
      rw [ite_eq_right (hπpos i).ne', div_eq_iff hp.ne'] at he
      simpa only [mul_comm] using he
    have hb := SupportRead.positive_calibration_pool hL hp π Z hπ hs rfl
    exact ⟨hb.1, fun i ↦ by rw [hs i, hb.2]⟩
  · rintro ⟨hcap, hs⟩
    have hd : 0 < 1 - (Fintype.card A : ℝ) * g - χ := by linarith
    have hsum : (∑ i, Z i) =
        L / (1 - (Fintype.card A : ℝ) * g - χ) * ((Fintype.card A : ℝ) * g + χ) := by
      simp_rw [hs]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hπ]
      simp
    have hpool : pool L Z = L / (1 - (Fintype.card A : ℝ) * g - χ) := by
      unfold pool
      rw [hsum]
      field_simp
      ring
    intro i
    apply (SupportRead.settled_calibration_iff hχ (hπpos i).le Z i).mpr
    rw [ite_eq_right (hπpos i).ne', hs i, ← hpool, mul_div_cancel_left₀ _ hp.ne']

/-- J5: simultaneous coordinate errors pay their sum for exhaustive mass. -/
theorem exhaustive_error (x π e : A → ℝ) (hπ : ∑ i, π i = 1)
    (he : ∀ i, |x i - π i| ≤ e i) : |(∑ i, x i) - 1| ≤ ∑ i, e i := by
  have h := finite_contrast_error (fun _ ↦ 1) x π e he
  simpa [hπ] using h

/-- The coordinate-box price is sharp: same-sign errors attain its sum.
This asserts no stochastic lower bound and no acquisition of this state. -/
theorem exhaustive_error_attained (π e : A → ℝ) (hπ : ∑ i, π i = 1)
    (he : ∀ i, 0 ≤ e i) :
    (∀ i, |(π i + e i) - π i| = e i) ∧
      |(∑ i, (π i + e i)) - 1| = ∑ i, e i := by
  constructor
  · intro i
    simp [abs_of_nonneg (he i)]
  · rw [Finset.sum_add_distrib, hπ, add_sub_cancel_left,
      abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ he i)]

/-- J9's numerical specificity corner: two errors below 1/8 around the
declared 3/4 and 1/4 reads leave a strict contrast above 1/4. Acquisition of
those reference reads remains NC3's explicitly restricted construction. -/
theorem specificity_corner {x y : ℝ} (hx : |x - 3 / 4| < 1 / 8)
    (hy : |y - 1 / 4| < 1 / 8) : 1 / 4 < x - y := by
  have h1 := (abs_lt.mp hx).1
  have h2 := (abs_lt.mp hy).2
  linarith

end
end MindFormal.Judgment
