import MindFormal.Tools.MinorizedInvariant
import MindFormal.Tools.FiniteDecisionTests

set_option linter.style.header false

namespace MindFormal.A640Standards
noncomputable section
open Set MeasureTheory ProbabilityTheory FiniteDecision
open scoped BigOperators
attribute [local instance] Classical.decEq

variable {Ω C : Type*} [MeasurableSpace Ω] [Fintype C] [Nonempty C]
  [MeasurableSpace C] [MeasurableSingletonClass C]

def choiceMass (μ : Measure Ω) (chosen : Ω → C) (c : C) := μ.real {ω | chosen ω=c}

omit [Nonempty C] in
theorem choice_integral (μ : Measure Ω) [IsProbabilityMeasure μ]
    (chosen : Ω → C) (hm : Measurable chosen) (u : C → ℝ) :
    (∫ ω, u (chosen ω) ∂μ)=mean (choiceMass μ chosen) u := by
  have hu : Measurable u := measurable_of_countable u
  rw [← integral_map hm.aemeasurable hu.aestronglyMeasurable,
    integral_fintype (Integrable.of_finite : Integrable u (μ.map chosen))]
  apply Finset.sum_congr rfl
  intro c _
  rw [smul_eq_mul,map_measureReal_apply hm (measurableSet_singleton c)]
  rfl

omit [Nonempty C] [Fintype C] in
theorem chosen_integrable [Finite C] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (chosen : Ω → C) (hm : Measurable chosen) (u : C → ℝ) :
    Integrable (fun ω ↦ u (chosen ω)) μ := by
  let : Fintype C := Fintype.ofFinite C
  exact (Integrable.of_finite : Integrable u (μ.map chosen)).comp_measurable hm

omit [Nonempty C] in
theorem choice_probability (μ : Measure Ω) [IsProbabilityMeasure μ]
    (chosen : Ω → C) (hm : Measurable chosen) : Probability (choiceMass μ chosen) := by
  refine ⟨fun _ ↦ ENNReal.toReal_nonneg,?_⟩
  have he := choice_integral μ chosen hm (fun _ ↦ (1 : ℝ))
  simpa only [mean,mul_one,integral_const,probReal_univ,one_smul] using he.symm

/-- The comparator can depend arbitrarily on the complete past. Its
contrasts must approximate the same fixed true payoff vector on every
successful history. No law or success event is asserted by this lemma. -/
theorem history_regret (μ : Measure Ω) [IsProbabilityMeasure μ]
    (chosen : Ω → C) (hm : Measurable chosen) (u : C → ℝ)
    (comparator : Ω → C → ℝ) (good : Set Ω) (hg : MeasurableSet good)
    {ε γ R δ : ℝ} (hε : 0 ≤ ε) (hγ : 0 ≤ γ) (hR : 0 ≤ R)
    (failure : μ.real goodᶜ ≤ δ)
    (range : ∀ a b, u a - u b ≤ R)
    (optimal : ∀ ω ∈ good, ∀ d, comparator ω d - comparator ω (chosen ω) ≤ ε)
    (contrasts : ∀ ω ∈ good, ∀ a b,
      |(comparator ω a - comparator ω b) - (u a - u b)| ≤ γ) :
    Finset.univ.sup' Finset.univ_nonempty u-mean (choiceMass μ chosen) u ≤ ε+γ+R*δ := by
  have hi := chosen_integrable μ chosen hm u
  have hbad : Integrable (goodᶜ.indicator (fun _ : Ω ↦ R)) μ :=
    (integrable_const R).indicator hg.compl
  have bound (d : C) : u d-mean (choiceMass μ chosen) u ≤ ε+γ+R*δ := by
    have hpoint (ω : Ω) : u d-u (chosen ω) ≤ ε+γ+goodᶜ.indicator (fun _ ↦ R) ω := by
      by_cases hω : ω ∈ good
      · rw [indicator_of_notMem (show ω ∉ goodᶜ from not_not.mpr hω),add_zero]
        have hc := (abs_le.mp (contrasts ω hω d (chosen ω))).1
        linarith [optimal ω hω d]
      · rw [indicator_of_mem hω]
        linarith [range d (chosen ω)]
    have he := integral_mono ((integrable_const (u d)).sub hi)
      ((integrable_const (ε+γ)).add hbad) hpoint
    change (∫ ω, u d-u (chosen ω) ∂μ) ≤
      ∫ ω, (ε+γ)+goodᶜ.indicator (fun _ ↦ R) ω ∂μ at he
    rw [integral_sub (integrable_const _) hi,integral_add (integrable_const _) hbad,
      integral_const,integral_const,probReal_univ,one_smul,one_smul,
      integral_indicator_const R hg.compl,smul_eq_mul,choice_integral μ chosen hm u] at he
    nlinarith [mul_le_mul_of_nonneg_left failure hR]
  have hmax : Finset.univ.sup' Finset.univ_nonempty u ≤
      ε+γ+R*δ+mean (choiceMass μ chosen) u :=
    (Finset.sup'_le_iff _ _).mpr (fun d _ ↦ by linarith [bound d])
  linarith

/-- Before completion conditioning, the bad mass must be divided by the
complete mass. No independence is used. -/
theorem conditional_failure (μ : Measure Ω) [IsProbabilityMeasure μ]
    (free bad : Set Ω) (hf : MeasurableSet free)
    {δ : ℝ} (positive : 0 < μ.real free) (failure : μ.real bad ≤ δ) :
    (ProbabilityTheory.cond μ free).real bad ≤ δ/μ.real free := by
  rw [measureReal_def,ProbabilityTheory.cond_apply hf,
    ENNReal.toReal_mul,ENNReal.toReal_inv]
  rw [div_eq_mul_inv]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((measureReal_mono inter_subset_right).trans failure) (inv_nonneg.mpr positive.le)

end
end MindFormal.A640Standards
