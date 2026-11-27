import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

set_option linter.style.header false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Every finite measurable random norm has vanishing tail probability.
This localization fact needs no moment bound on the physical state. -/
theorem norm_tail_tendsto [NormedAddCommGroup E] [BorelSpace E]
    {X : Ω → E} (hX : Measurable X) :
    Tendsto (fun n : ℕ ↦ μ.real {ω | (n : ℝ)<‖X ω‖}) atTop (𝓝 0) := by
  let A : ℕ → Set Ω := fun n ↦ {ω | (n : ℝ)<‖X ω‖}
  have hm n : MeasurableSet (A n) := measurableSet_lt measurable_const hX.norm
  have ha : Antitone A := by
    intro i j hij ω hω
    change (i : ℝ)<‖X ω‖
    change (j : ℝ)<‖X ω‖ at hω
    exact lt_of_le_of_lt (by exact_mod_cast hij) hω
  have hi : (⋂ n, A n)=∅ := by
    ext ω
    simp only [mem_iInter,mem_empty_iff_false,iff_false,A,mem_ofPred_eq]
    intro hω
    obtain ⟨n,hn⟩ := exists_nat_gt ‖X ω‖
    exact lt_asymm hn (hω n)
  have ht := tendsto_measure_iInter_atTop (μ := μ)
    (fun n ↦ (hm n).nullMeasurableSet) ha ⟨0,measure_ne_top _ _⟩
  rw [hi,measure_empty] at ht
  simpa only [Function.comp_def,measureReal_def,ENNReal.toReal_zero,A] using
    (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp ht

omit [MeasurableSpace E] in
/-- A coupled change of measure pays both its event price and its actual
coupling failure. This bound applies to arbitrary measurable native events. -/
theorem event_transfer_upper {Q : Measure Ω} [IsProbabilityMeasure Q]
    {X Y : Ω → E} {A : Set E}
    (bad : Set Ω) (hxy : ∀ᵐ ω ∂μ, ω ∉ bad → X ω = Y ω)
    {ε : ℝ} (hprice : |Q.real (Y ⁻¹' A) - μ.real (Y ⁻¹' A)| ≤ ε) :
    Q.real (Y ⁻¹' A) ≤ μ.real (X ⁻¹' A)+μ.real bad+ε := by
  have hsub : Y ⁻¹' A ≤ᵐ[μ] (X ⁻¹' A) ∪ bad := by
    filter_upwards [hxy] with ω hω hy
    by_cases hb : ω ∈ bad
    · exact Or.inr hb
    · exact Or.inl (by simpa only [mem_preimage,hω hb] using hy)
  have hb := (ENNReal.toReal_mono (measure_ne_top μ _)
    (measure_mono_ae hsub)).trans (measureReal_union_le _ _)
  change μ.real (Y ⁻¹' A) ≤ μ.real (X ⁻¹' A)+μ.real bad at hb
  have hp := (le_abs_self (Q.real (Y ⁻¹' A)-μ.real (Y ⁻¹' A))).trans hprice
  linarith

/-- Transfer a native event using the law of the corrected sources.
The price and the coupling error refer to the same change of measure. -/
theorem identDistrib_transfer_upper {Q : Measure Ω} [IsProbabilityMeasure Q]
    {X Y Z : Ω → E} (hl : IdentDistrib Y Z Q μ)
    {A : Set E} (hA : MeasurableSet A)
    (bad : Set Ω) (hxy : ∀ᵐ ω ∂μ, ω ∉ bad → X ω = Y ω)
    {ε : ℝ} (hprice : |Q.real (Y ⁻¹' A) - μ.real (Y ⁻¹' A)| ≤ ε) :
    μ.real (Z ⁻¹' A) ≤ μ.real (X ⁻¹' A)+μ.real bad+ε := by
  have he : Q.real (Y ⁻¹' A) = μ.real (Z ⁻¹' A) :=
    congrArg ENNReal.toReal (hl.measure_mem_eq hA)
  rw [← he]
  exact event_transfer_upper bad hxy hprice

end
end MindFormal.A695LearningValue
