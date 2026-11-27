import MindFormal.Tools.A699Shared.GuardedPassage
import MindFormal.Tools.A699Shared.GlobalMoving
import MindFormal.Tools.ConstantIntegral
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
open ItoFiltration

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

/-- The guarded scalar passage estimate for the constructed moving-target
comparison. Its constant row is integrated on the supplied original
Brownian ground. The guard crossing and endpoint law are outputs. -/
theorem moving_guard_endpoint (hW : BrownianFiltration μ ℱ (fun _ : Unit ↦ W))
    (hc : ∀ ω, Continuous (fun t ↦ W t ω))
    {H ν : ℝ≥0} (hH : 0 < H) (hν : 0 < ν)
    (T : ℝ → ℝ) (hT : IntervalIntegrable T volume 0 H)
    (hT0 : ∀ s ∈ Icc (0 : ℝ) H, 0 ≤ T s)
    {start χ guard need d : ℝ} (hs : 0 ≤ start) (hχ : 0 < χ) (hd : 0 < d)
    (hsg : start ≤ guard) (hmargin : need + d ≤ guard * Real.exp (-(ν : ℝ) * H)) :
    (1 - keepPrice ν χ H d) * μ.real {ω | compactFirstHit H.coe_nonneg guard
      (movingScalar H.coe_nonneg ν T hT start
        (restrictScalar H (fun t ↦ χ * W t ω) ((hc ω).const_mul χ))) ≤ H} ≤
    μ.real {ω | need ≤ movingScalar H.coe_nonneg ν T hT start
      (restrictScalar H (fun t ↦ χ * W t ω) ((hc ω).const_mul χ))
        ⟨H, H.coe_nonneg, le_rfl⟩} := by
  let w := fun ω ↦ restrictScalar H (fun t ↦ χ * W t ω) ((hc ω).const_mul χ)
  let X := fun t ω ↦ globalMoving H ν T hT start
    (fun s ↦ χ * W s ω) ((hc ω).const_mul χ) t
  have hXc : ∀ ω, Continuous (fun t ↦ X t ω) := fun ω ↦
    globalMoving_continuous H ν T hT hs _ _
  have hXa : StronglyAdapted ℱ X := globalMoving_adapted ℱ H ν T hT start
    (fun t ω ↦ χ * W t ω) (fun ω ↦ (hc ω).const_mul χ)
    (fun t ↦ stronglyMeasurable_const.mul (hW.adapted () t))
  have he (ω : Ω) : restrictScalar H (fun t ↦ X t ω) (hXc ω) =
      movingScalar H.coe_nonneg ν T hT start (w ω) := restrict_globalMoving H ν T hT hs _ _
  let f : Unit → Lp ℝ 2 (predMeasure ℱ μ H) := fun _ ↦ constRow H χ
  have hf : ∀ᵐ z ∂predMeasure ℱ μ H, ∑ j, (f j z) ^ 2 ≤ χ ^ 2 := by
    filter_upwards [coeFn_constRow (ℱ := ℱ) (μ := μ) H χ] with z hz
    simp only [Fintype.sum_unique, f, hz, le_refl]
  have hx : ∀ᵐ ω ∂μ, ScalarDynamics H.coe_nonneg
      (restrictScalar H (fun t ↦ X t ω) (hXc ω)) (w ω)
      (fun s ↦ (ν : ℝ) * (T s - (restrictScalar H (fun t ↦ X t ω) (hXc ω)).IccExtend
        H.coe_nonneg s)) := by
    apply Eventually.of_forall
    intro ω
    rw [he]
    exact movingScalar_dynamics H.coe_nonneg ν T hT hs _
  have hw : ∀ᵐ ω ∂μ, ∀ t : HorizonTime (H : ℝ),
      w ω t - w ω ⟨0, le_rfl, H.coe_nonneg⟩ =
        itoVecCont (fun _ : Unit ↦ W) H f ⟨t, t.property.1⟩ ω := by
    filter_upwards [itoVecCont_constRow hW H (fun _ ↦ χ)] with ω hi t
    rw [hi, Fintype.sum_unique, min_eq_left (show (⟨t, t.property.1⟩ : ℝ≥0) ≤ H
      from t.property.2)]
    simp only [w, restrictScalar, ContinuousMap.coe_mk, Real.toNNReal_zero,
      Real.toNNReal_of_nonneg t.property.1, NNReal.mk]
    ring
  have hzero (ω : Ω) : X 0 ω = start := globalScalar_zero ν 0 hs _ _
  have hp := guarded_passage_lower hW hH hν hχ hd (hs.trans hsg) X hXa hXc w
    (fun _ ↦ T) f hf hx hw (Eventually.of_forall fun _ t ↦ hT0 t t.property)
    (Eventually.of_forall fun ω ↦ (hzero ω).trans_le hsg) hmargin
  have hep (ω : Ω) : X H ω = movingScalar H.coe_nonneg ν T hT start (w ω)
      ⟨H, H.coe_nonneg, le_rfl⟩ := by
    have hh := congrArg (fun z : C(HorizonTime (H : ℝ), ℝ) ↦ z ⟨H, H.coe_nonneg, le_rfl⟩) (he ω)
    simpa only [restrictScalar, ContinuousMap.coe_mk, Real.toNNReal_coe] using hh
  have heh (ω : Ω) : levelHit X guard ω ≤ H ↔ compactFirstHit H.coe_nonneg guard
      (movingScalar H.coe_nonneg ν T hT start (w ω)) ≤ H := by
    rw [levelHit_le_iff (hXc ω), compactFirstHit_horizon_iff, ← he]
    constructor
    · rintro ⟨t, ht, hh⟩
      exact ⟨⟨t, t.coe_nonneg, ht⟩, by
        simpa only [restrictScalar, ContinuousMap.coe_mk, Real.toNNReal_coe] using hh⟩
    · rintro ⟨t, ht⟩
      exact ⟨(t : ℝ).toNNReal, Real.toNNReal_le_iff_le_coe.mpr t.property.2, ht⟩
  simp only [hep, heh] at hp
  convert hp using 1
  rfl

end
end MindFormal.A699Shared
