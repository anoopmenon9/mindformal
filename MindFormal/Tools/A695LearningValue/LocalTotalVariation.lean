import MindFormal.Tools.A695LearningValue.ProbabilityStability
import Mathlib.Analysis.SpecialFunctions.Exp

set_option linter.style.header false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory Filter Topology

/-- A vanishing support price and finite random-path localization imply
local total-variation continuity, uniformly over all measurable events. -/
theorem local_total_variation_of_support_price
    {Ω E G : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [TopologicalSpace G] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : G → Ω → E) (tail : G → ℕ → ℝ) (K : G → ℕ → ℝ)
    (mass : G → G → ℝ)
    (htail : ∀ g, Tendsto (tail g) atTop (𝓝 0))
    (hmass : ∀ g, Tendsto (mass g) (𝓝 g) (𝓝 0))
    (hprice : ∀ g n g' δ, 0 < δ → ∀ A : Set E, MeasurableSet A →
      μ.real ((X g') ⁻¹' A) ≤ μ.real ((X g) ⁻¹' A)+tail g n+
        (δ+(Real.exp (K g n*mass g g')-1)/δ)) :
    ∀ g ε, 0 < ε → ∀ᶠ g' in 𝓝 g, ∀ A : Set E, MeasurableSet A →
      μ.real ((X g') ⁻¹' A) ≤ μ.real ((X g) ⁻¹' A)+ε := by
  intro g ε hε
  have hδ : 0 < ε/3 := by linarith
  obtain ⟨n,hn⟩ := ((htail g).eventually (gt_mem_nhds hδ)).exists
  have ht : Tendsto (fun g' ↦ (Real.exp (K g n*mass g g')-1)/(ε/3))
      (𝓝 g) (𝓝 0) := by
    simpa only [mul_zero,Real.exp_zero,sub_self,zero_div,Function.comp_def] using
      ((((Real.continuous_exp.tendsto _).comp
        ((hmass g).const_mul (K g n))).sub_const 1).div_const (ε/3))
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with g' hg' A hA
  have hp := hprice g n g' (ε/3) hδ A hA
  linarith

end
end MindFormal.A695LearningValue
