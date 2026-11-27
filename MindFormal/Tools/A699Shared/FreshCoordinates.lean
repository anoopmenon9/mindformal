import MindFormal.Tools.A699Shared.FreshBounded
import MindFormal.Tools.A699Shared.ReferenceCorridor
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
open ItoFiltration

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
  [Fintype I] [Fintype J] [IsProbabilityMeasure μ]

/-- A union over actual activity rows prices a fresh stopping window.
Rows may be correlated and may depend on all coordinates of the state. -/
theorem fresh_coordinates_bound (hB : BrownianFiltration μ ℱ B)
    {T : ℝ≥0} (f : I → J → Lp ℝ 2 (predMeasure ℱ μ T))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (h : ℝ≥0) (hh : 0 < h)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    {ν G d : ℝ} (hν : 0 < ν) (hG : 0 < G) (hd : 0 < d)
    (hf : ∀ i, ∀ᵐ z ∂predMeasure ℱ μ T, ∑ j, (f i j z) ^ 2 ≤ G ^ 2) :
    μ.real {ω | ω ∈ A ∧ ∃ i, ∃ t ≤ T,
      d / 2 ≤ |stoppedProcess (itoVecCont B T (f i)) (fun ω ↦ τ ω + h) t ω -
        stoppedProcess (itoVecCont B T (f i)) τ t ω|} ≤
      2 * Fintype.card I * Real.exp (-d ^ 2 / (8 * ReflectedOU.clock ν G h)) := by
  let E := fun i ↦ {ω | ω ∈ A ∧ ∃ t ≤ T,
    d / 2 ≤ |stoppedProcess (itoVecCont B T (f i)) (fun ω ↦ τ ω + h) t ω -
      stoppedProcess (itoVecCont B T (f i)) τ t ω|}
  have he : {ω | ω ∈ A ∧ ∃ i, ∃ t ≤ T,
      d / 2 ≤ |stoppedProcess (itoVecCont B T (f i)) (fun ω ↦ τ ω + h) t ω -
        stoppedProcess (itoVecCont B T (f i)) τ t ω|} = ⋃ i, E i := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, E]
    aesop
  rw [he]
  apply (measureReal_iUnion_fintype_le E).trans
  have hb (i : I) : μ.real (E i) ≤ 2 * Real.exp (-d ^ 2 / (8 * ReflectedOU.clock ν G h)) := by
    have hm := fresh_bounded_duration hB (f i) hτ h hh hA hG (by positivity : 0 < d / 2) (hf i)
    have hp := mul_le_mul_of_nonneg_right (deviation_price_le_clock (d := d) hν hG hh)
      (show 0 ≤ μ.real A from ENNReal.toReal_nonneg)
    exact (hm.trans hp).trans (mul_le_of_le_one_right (by positivity) measureReal_le_one)
  calc
    _ ≤ ∑ _i : I, 2 * Real.exp (-d ^ 2 / (8 * ReflectedOU.clock ν G h)) :=
      Finset.sum_le_sum fun i _ ↦ hb i
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end
end MindFormal.A699Shared
