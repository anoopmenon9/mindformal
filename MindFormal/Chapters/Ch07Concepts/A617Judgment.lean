import MindFormal.Chapters.Ch07Concepts.A617Judgment.Sequential
import MindFormal.Example.A617Judgment.LabelOnly
import MindTag
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Judgment
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {B : LabelOnly.Noise → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- 10.27.11; L620. P: the usual original forty-source Brownian ground.
H: the two physical preparations and their common primitive causal world are
constructed, with no label-response bridge or desired record as a premise.
C: the actual first IV records have labels 2 and 3 almost surely, while the
later binary V response at its common .01 release has exactly the same law
and DIFFERENT probability one in both arms. Thus the native measured contrast
is zero despite distinct first-awareness concepts. Both answer contents are
eligible. This is the admitted uncalibrated response countercase to a
label-only implication; it asserts no preserved calibrated fine route.
All original noises, II/III writers, gain, D4, focus and strict-past returns
remain in the native constructor, with activity floor only and signed W/v. -/
@[clause "10.27" 11]
theorem result_10_27_11_L620
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    ∃ r₀ : LabelOnly.Native false hB, ∃ L₀ : r₀.Regulator,
    ∃ r₁ : LabelOnly.Native true hB, ∃ L₁ : r₁.Regulator,
      (∀ᵐ ω ∂μ,
        ((L₀.observed.records 1 ω () true).val.val 0 = (0,Sum.inl 2)) ∧
        ((L₁.observed.records 1 ω () true).val.val 0 = (0,Sum.inl 3))) ∧
      (∀ ω,
        (L₀.observed.records 1 ω () false).val.val 0 = (1/100,Sum.inl 0) ∧
        (L₁.observed.records 1 ω () false).val.val 0 = (1/100,Sum.inl 0)) ∧
      μ.map (fun ω ↦ ((L₀.observed.records 1 ω () false).val.val 0).2) =
        μ.map (fun ω ↦ ((L₁.observed.records 1 ω () false).val.val 0).2) ∧
      μ.real {ω | ((L₀.observed.records 1 ω () false).val.val 0).2 = Sum.inl (0:Fin 5)} -
        μ.real {ω | ((L₁.observed.records 1 ω () false).val.val 0).2 = Sum.inl (0:Fin 5)} = 0 ∧
      LabelOnly.mind.reads.outputs 0 = true ∧ LabelOnly.mind.reads.outputs 1 = true ∧
      CountableContinuationRepair.OrdinaryFloor (LabelOnly.complete L₀) () ∧
      CountableContinuationRepair.OrdinaryFloor (LabelOnly.complete L₁) () := by
  obtain ⟨r₀⟩ := PrimitiveGroup.exists_native_continuation (LabelOnly.primitive false) hB hnull
  obtain ⟨L₀⟩ := r₀.exists_regulator hnull
  obtain ⟨r₁⟩ := PrimitiveGroup.exists_native_continuation (LabelOnly.primitive true) hB hnull
  obtain ⟨L₁⟩ := r₁.exists_regulator hnull
  refine ⟨r₀,L₀,r₁,L₁,?_,?_,?_,?_,by decide,by decide,
    LabelOnly.complete_floor L₀,LabelOnly.complete_floor L₁⟩
  · filter_upwards [LabelOnly.awareness_start L₀,LabelOnly.awareness_start L₁]
      with ω h₀ h₁
    exact ⟨h₀,h₁⟩
  · exact fun ω ↦ ⟨LabelOnly.response L₀ ω,LabelOnly.response L₁ ω⟩
  · rw [LabelOnly.response_law L₀,LabelOnly.response_law L₁]
  · rw [LabelOnly.response_probability L₀,LabelOnly.response_probability L₁,sub_self]

end
end MindFormal.A617Judgment
