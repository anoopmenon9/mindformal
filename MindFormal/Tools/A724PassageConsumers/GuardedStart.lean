import MindFormal.Tools.A699Shared.DependentQuorum
import MindFormal.Tools.A699Shared.CappedActivity
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A724PassageConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter ItoFiltration A699Shared
open scoped NNReal ENNReal

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] [Fintype J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

omit [Fintype I] in
/-- The guarded endpoint price for a bounded adapted row at every
entering activity. A start at or above the guard is a hit at time zero,
where the path is already at least the guard; the same fresh stopped
martingale estimate prices keeping it above the required level. -/
theorem guarded_passage_lower_any_start (hB : BrownianFiltration μ ℱ B)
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
    refine Eventually.of_forall fun ω hω ↦ ?_
    have hh := cappedLevelHit_contact_ge (hc ω) ((levelHit_le_iff (hc ω) guard H).mp hω)
    simpa only [restrictScalar, ContinuousMap.coe_mk, Real.toNNReal_coe] using hh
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

/-- SF11's dependence-free quorum enclosure for bounded adapted rows at
every entering activity: guarded lower and individual-passage upper
bounds, with no joint Gaussianity or independence of the innovations. -/
theorem bounded_quorum_guard_bounds_any_start (hB : BrownianFiltration μ ℱ B)
    {H : ℝ≥0} (hH : 0 < H) {ν : ℝ} (hν : 0 < ν)
    (G d guard need : I → ℝ) (hG : ∀ i, 0 < G i) (hd : ∀ i, 0 < d i)
    (hg : ∀ i, 0 ≤ guard i) (X : ℝ≥0 → Ω → I → ℝ)
    (hX : ∀ i, StronglyAdapted ℱ (fun t ω ↦ X t ω i))
    (hc : ∀ ω, Continuous (fun t ↦ X t ω))
    (w : Ω → I → C(HorizonTime (H : ℝ), ℝ)) (T : Ω → I → ℝ → ℝ)
    (f : I → J → Lp ℝ 2 (predMeasure ℱ μ H))
    (hf : ∀ i, ∀ᵐ z ∂predMeasure ℱ μ H, ∑ j, (f i j z) ^ 2 ≤ (G i) ^ 2)
    (hx : ∀ᵐ ω ∂μ, ∀ i, ScalarDynamics H.coe_nonneg
      (restrictScalar H (fun t ↦ X t ω i) ((continuous_apply i).comp (hc ω))) (w ω i)
      (fun s ↦ ν * (T ω i s - (restrictScalar H (fun t ↦ X t ω i)
        ((continuous_apply i).comp (hc ω))).IccExtend H.coe_nonneg s)))
    (hw : ∀ᵐ ω ∂μ, ∀ i, ∀ t : HorizonTime (H : ℝ),
      w ω i t - w ω i ⟨0, le_rfl, H.coe_nonneg⟩ = itoVecCont B H (f i) ⟨t, t.property.1⟩ ω)
    (hT : ∀ᵐ ω ∂μ, ∀ i, ∀ t : HorizonTime (H : ℝ), 0 ≤ T ω i t)
    (hmargin : ∀ i, need i + d i ≤ guard i * Real.exp (-ν * H))
    {m : ℕ} (hm : 0 < m) (hN : m ≤ Fintype.card I) :
    max 0 ((∑ i, (1 - keepPrice ν (G i) H (d i)) *
      μ.real {ω | levelHit (fun t ω ↦ X t ω i) (guard i) ω ≤ H}) - ((m : ℝ) - 1)) /
        (Fintype.card I - m + 1 : ℝ) ≤ μ.real {ω | quorumHit X need m ω ≤ H} ∧
    μ.real {ω | quorumHit X need m ω ≤ H} ≤
      min 1 ((∑ i, μ.real {ω | levelHit (fun t ω ↦ X t ω i) (need i) ω ≤ H}) / m) := by
  have hE (i : I) : MeasurableSet {ω | need i ≤ X H ω i} :=
    measurableSet_le measurable_const (((hX i H).mono (ℱ.le H)).measurable)
  have hF (i : I) : MeasurableSet {ω | levelHit (fun t ω ↦ X t ω i) (need i) ω ≤ H} :=
    (ℱ.le H) _ ((isStoppingTime_levelHit (hX i)
      (fun ω ↦ (continuous_apply i).comp (hc ω)) (need i)).measurableSet_le H)
  have hp (i : I) := guarded_passage_lower_any_start hB hH hν (hG i) (hd i) (hg i)
    (fun t ω ↦ X t ω i) (hX i) (fun ω ↦ (continuous_apply i).comp (hc ω))
    (fun ω ↦ w ω i) (fun ω ↦ T ω i) (f i) (hf i)
    (hx.mono fun _ h ↦ h i) (hw.mono fun _ h ↦ h i)
    (hT.mono fun _ h ↦ h i) (hmargin i)
  have hs := global_quorum_count_sandwich X hc need m H
  constructor
  · apply le_trans _ ((count_probability_lower μ _ hE hN).trans (measureReal_mono hs.1))
    apply div_le_div_of_nonneg_right
    · exact max_le_max le_rfl (sub_le_sub_right (Finset.sum_le_sum fun i _ ↦ hp i) _)
    · have hn : (m : ℝ) ≤ Fintype.card I := by exact_mod_cast hN
      linarith
  · exact (measureReal_mono hs.2).trans (count_probability_upper μ _ hF hm)

end
end MindFormal.A724PassageConsumers
