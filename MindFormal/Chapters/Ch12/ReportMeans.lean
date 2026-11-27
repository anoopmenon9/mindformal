import MindFormal.Chapters.Ch12.ReachableReportTransfer
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal
noncomputable section
open Set MeasureTheory

/-- Integrate the lower indicator, retaining bounded recordings on failure.
The upper bound uses the complementary recording 1-Q on the same event. -/
theorem report_mean_bounds {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Q : Ω → ℝ) (hQi : Integrable Q μ)
    (hQ : ∀ ω, Q ω ∈ Icc (0 : ℝ) 1) (good : Set Ω) (hm : MeasurableSet good)
    {ε low high : ℝ} (hmass : 1-ε ≤ μ.real good)
    (hL : 0 ≤ low) (hU : high ≤ 1)
    (hgood : ∀ ω ∈ good, Q ω ∈ Icc low high) :
    (1-ε)*low ≤ ∫ ω,Q ω ∂μ ∧ (∫ ω,Q ω ∂μ) ≤ (1-ε)*high+ε := by
  have lower (f : Ω → ℝ) (hi : Integrable f μ) (hn : ∀ ω, 0 ≤ f ω)
      (b : ℝ) (hb : 0 ≤ b) (bound : ∀ ω ∈ good, b ≤ f ω) :
      (1-ε)*b ≤ ∫ ω,f ω ∂μ := by
    have point : ∀ ω, good.indicator (fun _ ↦ b) ω ≤ f ω := by
      intro ω
      by_cases hω : ω ∈ good
      · simpa only [indicator_of_mem hω] using bound ω hω
      · simpa only [indicator_of_notMem hω] using hn ω
    have h := integral_mono ((integrable_const b).indicator hm) hi point
    rw [integral_indicator hm,setIntegral_const,smul_eq_mul] at h
    exact (mul_le_mul_of_nonneg_right hmass hb).trans h
  have hl := lower Q hQi (fun ω ↦ (hQ ω).1) low hL (fun ω hω ↦ (hgood ω hω).1)
  have hu := lower (fun ω ↦ 1-Q ω) ((integrable_const 1).sub hQi)
    (fun ω ↦ sub_nonneg.mpr (hQ ω).2) (1-high) (sub_nonneg.mpr hU)
    (fun ω hω ↦ sub_le_sub_left (hgood ω hω).2 1)
  rw [integral_sub (integrable_const 1) hQi] at hu
  simp only [integral_const,smul_eq_mul] at hu
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,mul_one] at hu
  exact ⟨hl,by nlinarith⟩

end
end MindFormal
