import MindFormal.Tools.A699Shared.CalibratedPassage
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory BrownianAbsorption
open scoped NNReal

theorem calibrated_zero_target_length {ν χ : ℝ} (hν : 0 < ν) (hχ : 0 < χ) (α : ℝ) :
    calibratedLength ν χ 0 α =
      Real.arcsin (Real.sqrt (2 * ν) * α / χ) / Real.sqrt (2 * ν) := by
  have hs : 0 < Real.sqrt (2 * ν) := Real.sqrt_pos.2 (by positivity)
  have hR : calibratedRadius ν χ 0 = χ / Real.sqrt (2 * ν) := by
    apply (sq_eq_sq₀ (calibrated_radius_pos hν hχ 0).le (by positivity)).1
    rw [calibrated_radius_sq hν, div_pow, Real.sq_sqrt (by positivity)]
    ring
  unfold calibratedLength calibratedTransform
  rw [hR]
  simp only [sub_zero, zero_div, Real.arcsin_zero, add_zero]
  congr 2
  field_simp

/-- Absolute convergence of every positive-horizon calibrated cosine
series, including a nonzero entering state and the absorbing endpoint. -/
theorem calibrated_passage_summable {ν χ α T H : ℝ}
    (hν : 0 < ν) (hα : 0 < α) (hχ : Real.sqrt (2 * ν) * α < χ)
    (hT : 0 ≤ T) (hH : 0 < H) (x₀ : ℝ) :
    Summable (fun j ↦ |mixedCosineTerm (ell H (calibratedLength ν χ T α))
      (Real.pi / (2 * calibratedLength ν χ T α) * calibratedTransform ν χ T x₀) j|) := by
  simpa only [Real.norm_eq_abs] using
    (summable_mixedCosine (ell_pos hH (calibrated_length_pos hν hα hχ hT)) _).norm

/-- The sharper zero-start alternating error is the first omitted term. -/
theorem calibrated_zero_start_truncation {ν χ α T H : ℝ}
    (hν : 0 < ν) (hα : 0 < α) (hχ : Real.sqrt (2 * ν) * α < χ)
    (hT : 0 ≤ T) (hH : 0 < H) (J : ℕ) :
    |calibratedPassage ν χ T α 0 H -
      (1 - (4 / Real.pi) * ∑ j ∈ Finset.range J,
        mixedCosineTerm (ell H (calibratedLength ν χ T α)) 0 j)| ≤
      (4 / Real.pi) * magnitude (ell H (calibratedLength ν χ T α)) J := by
  unfold calibratedPassage
  rw [calibrated_transform_zero, mul_zero]
  have he : (1 - mixedCosineSeries (ell H (calibratedLength ν χ T α)) 0) -
      (1 - (4 / Real.pi) * ∑ j ∈ Finset.range J,
        mixedCosineTerm (ell H (calibratedLength ν χ T α)) 0 j) =
      -(mixedCosineSeries (ell H (calibratedLength ν χ T α)) 0 -
        (4 / Real.pi) * ∑ j ∈ Finset.range J,
          mixedCosineTerm (ell H (calibratedLength ν χ T α)) 0 j) := by ring
  rw [he, abs_neg]
  exact mixedCosine_zero_truncation (ell_pos hH (calibrated_length_pos hν hα hχ hT)) J

theorem calibratedStopped_initial_hit {Ω : Type*} {ν χ α T : ℝ}
    (hν : 0 < ν) (hα : 0 ≤ α) (hχ : Real.sqrt (2 * ν) * α < χ) (hT : 0 ≤ T)
    (H : ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (hc : ∀ ω, Continuous fun s ↦ W s ω) :
    {ω | ∃ t ≤ H, α ≤ calibratedStopped ν χ α T α H W hc t ω} = univ := by
  apply eq_univ_of_forall
  intro ω
  exact ⟨0, bot_le, (calibratedStopped_zero hν hα hχ hT ⟨hα, le_rfl⟩ H W hc ω).ge⟩

/-- Zero threshold is immediate awareness, including at zero horizon. -/
theorem calibratedStopped_zero_threshold {Ω : Type*} {ν χ T : ℝ}
    (hν : 0 < ν) (hχ : 0 < χ) (hT : 0 ≤ T)
    (H : ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (hc : ∀ ω, Continuous fun s ↦ W s ω) :
    {ω | ∃ t ≤ H, 0 ≤ calibratedStopped ν χ 0 T 0 H W hc t ω} = univ :=
  calibratedStopped_initial_hit hν le_rfl (by simpa only [mul_zero] using hχ) hT H W hc

/-- At zero horizon the original initial-state awareness indicator is
retained; the positive-time series is not substituted at a discontinuity. -/
theorem calibratedStopped_zero_horizon {Ω : Type*} {ν χ α T x₀ : ℝ}
    (hν : 0 < ν) (hα : 0 ≤ α) (hχ : Real.sqrt (2 * ν) * α < χ)
    (hT : 0 ≤ T) (hx : x₀ ∈ Icc 0 α)
    (W : ℝ≥0 → Ω → ℝ) (hc : ∀ ω, Continuous fun s ↦ W s ω) (ω : Ω) :
    (∃ t ≤ (0 : ℝ≥0), α ≤ calibratedStopped ν χ α T x₀ 0 W hc t ω) ↔ α ≤ x₀ := by
  constructor
  · rintro ⟨t, ht, hh⟩
    have he : t = 0 := le_antisymm ht bot_le
    simpa only [he, calibratedStopped_zero hν hα hχ hT hx] using hh
  · intro hh
    exact ⟨0, le_rfl, (calibratedStopped_zero hν hα hχ hT hx 0 W hc ω).symm ▸ hh⟩

end
end MindFormal.A699Shared
