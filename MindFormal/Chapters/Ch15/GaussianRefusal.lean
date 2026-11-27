import MindFormal.Chapters.Ch15.CostlyRefusal
import MindFormal.Chapters.Ch15.GaussianAllocation
set_option linter.style.header false
namespace MindFormal.Transactions
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal
open ItoFiltration

/-- IX3.4 in its expressly Gaussian, common-spread comparison. The law and
refusal chance are derived from the comparison's deterministic Brownian
loading; neither a chance nor a Gaussian law is supplied. -/
theorem gaussian_refusal_comparison {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    {mu : Measure Ω} [IsProbabilityMeasure mu]
    {filtration : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    {B : J → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration mu filtration B) (H : ℝ≥0)
    (f : J → Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) H)))
    {pot pay cost : ℝ} (hp : 0 < pay) (hc : 0 ≤ cost)
    (energy : 0 < ∑ j, ‖f j‖ ^ 2) :
    let spread := Real.sqrt (∑ j, ‖f j‖ ^ 2)
    let chance := fun share ↦ mu.real {z | 0 < shareContrast pot pay cost share +
      itoVec hB H (fun j ↦ deterministicLp H (f j)) z}
    (∀ share, chance share = normalCDF (shareContrast pot pay cost share / spread)) ∧
    StrictAnti chance := by
  intro spread chance
  have identified (share : ℝ) := gaussianReal_const_add
    (itoVec_deterministic_hasLaw hB H f) (shareContrast pot pay cost share)
  have probabilities (share : ℝ) :
      chance share = normalCDF (shareContrast pot pay cost share / spread) := by
    have h := gaussian_positive_chance (identified share)
      (ne_of_gt (Real.toNNReal_pos.mpr energy))
    simpa only [chance, spread, Real.coe_toNNReal _ energy.le, zero_add] using h
  refine ⟨probabilities, ?_⟩
  intro x y hxy
  rw [probabilities y, probabilities x]
  exact refusal_probability_decreases hp hc (Real.sqrt_pos.mpr energy) hxy

end
end MindFormal.Transactions
