import MindFormal.Tools.A699Shared.GuardProbability
import MindFormal.Tools.A699Shared.GlobalScalar
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
open ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
  [Fintype J] [IsProbabilityMeasure μ]

omit [Fintype J] [IsProbabilityMeasure μ] in
theorem capped_hit_event_measurable {X : ℝ≥0 → Ω → ℝ}
    (hX : StronglyAdapted ℱ X) (hc : ∀ ω, Continuous (fun t ↦ X t ω))
    (a : ℝ) (H : ℝ≥0) :
    MeasurableSet[(isStoppingTime_cappedLevelHit hX hc a H).measurableSpace]
      {ω | levelHit X a ω ≤ H} := by
  have hh := (isStoppingTime_levelHit hX hc a).measurableSet_stopping_time_le_min
    (isStoppingTime_const ℱ H)
  rw [IsStoppingTime.measurableSet] at hh ⊢
  simpa only [coe_cappedLevelHit] using hh

/-- A guard first passage yields a guarded endpoint probability for the
actual bounded original row. Nonnegative targets may depend on the full
state; no Brownian norm substitution is used for adapted loadings. -/
theorem guarded_passage_lower (hB : BrownianFiltration μ ℱ B)
    {H : ℝ≥0} (hH : 0 < H) {ν G d guard need : ℝ}
    (hν : 0 < ν) (hG : 0 < G) (hd : 0 < d) (hg : 0 ≤ guard)
    (X : ℝ≥0 → Ω → ℝ) (hX : StronglyAdapted ℱ X)
    (hc : ∀ ω, Continuous (fun t ↦ X t ω))
    (w : Ω → C(HorizonTime (H : ℝ), ℝ)) (T : Ω → ℝ → ℝ)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ H))
    (hf : ∀ᵐ z ∂predMeasure ℱ μ H, ∑ j, (f j z) ^ 2 ≤ G ^ 2)
    (hx : ∀ᵐ ω ∂μ, ScalarDynamics H.coe_nonneg
      (restrictScalar H (fun t ↦ X t ω) (hc ω)) (w ω)
      (fun s ↦ ν * (T ω s - (restrictScalar H (fun t ↦ X t ω) (hc ω)).IccExtend
        H.coe_nonneg s)))
    (hw : ∀ᵐ ω ∂μ, ∀ t : HorizonTime (H : ℝ),
      w ω t - w ω ⟨0, le_rfl, H.coe_nonneg⟩ = itoVecCont B H f ⟨t, t.property.1⟩ ω)
    (hT : ∀ᵐ ω ∂μ, ∀ t : HorizonTime (H : ℝ), 0 ≤ T ω t)
    (h0 : ∀ᵐ ω ∂μ, X 0 ω ≤ guard)
    (hmargin : need + d ≤ guard * Real.exp (-ν * H)) :
    (1 - keepPrice ν G H d) * μ.real {ω | levelHit X guard ω ≤ H} ≤
      μ.real {ω | need ≤ X H ω} := by
  let τ := cappedLevelHit X guard H
  have hτ := isStoppingTime_cappedLevelHit hX hc guard H
  let A := {ω | levelHit X guard ω ≤ H}
  have hA : MeasurableSet[hτ.measurableSpace] A := capped_hit_event_measurable hX hc guard H
  have hent : ∀ᵐ ω ∂μ, ω ∈ A → guard ≤
      restrictScalar H (fun t ↦ X t ω) (hc ω)
        ⟨τ ω, (τ ω).coe_nonneg, cappedLevelHit_le X guard H ω⟩ := by
    filter_upwards [h0] with ω h0 hω
    have hh := cappedLevelHit_contact (hc ω) h0 ((levelHit_le_iff (hc ω) guard H).mp hω)
    simpa only [restrictScalar, ContinuousMap.coe_mk, Real.toNNReal_coe] using hh.ge
  have hb := guard_failure_bound hB hH hν hG hd hg
    (fun ω ↦ restrictScalar H (fun t ↦ X t ω) (hc ω)) w T f hf hx hw hT hτ
    (cappedLevelHit_le X guard H) hA hent hmargin
  simp only [restrictScalar, ContinuousMap.coe_mk, Real.toNNReal_coe] at hb
  have hi : A ⊆ {ω | need ≤ X H ω} ∪ {ω | ω ∈ A ∧ X H ω < need} := by
    intro ω hω
    by_cases hh : need ≤ X H ω
    · exact Or.inl hh
    · exact Or.inr ⟨hω, lt_of_not_ge hh⟩
  have hm := (measureReal_mono (μ := μ) hi).trans (measureReal_union_le _ _)
  change μ.real A ≤ _ at hm
  change (1 - keepPrice ν G H d) * μ.real A ≤ _
  linarith

end
end MindFormal.A699Shared
