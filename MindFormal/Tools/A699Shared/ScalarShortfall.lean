import MindFormal.Tools.A699Shared.ReferenceCorridor
import MindFormal.Tools.BrownianMaximal
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal

/-- A moving-target reflected equation cannot cross a deterministic
reference shortfall without a large original Brownian increment. The
result uses the printed integrating-factor clock and no hit-law input. -/
theorem scalar_shortfall_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B μ) (H : ℝ≥0) (hH : 0 < H)
    {ν G d start need : ℝ} (hν : 0 < ν) (hG : 0 < G) (hd : 0 < d)
    (x w : Ω → C(HorizonTime (H : ℝ), ℝ)) (T : ℝ → ℝ)
    (hT : IntervalIntegrable T volume 0 H) (hT0 : ∀ s ∈ Icc 0 (H : ℝ), 0 ≤ T s)
    (hx : ∀ᵐ ω ∂μ, ScalarDynamics H.coe_nonneg (x ω) (w ω)
      (fun s ↦ ν * (T s - (x ω).IccExtend H.coe_nonneg s)))
    (h0 : ∀ᵐ ω ∂μ, x ω ⟨0, le_rfl, H.coe_nonneg⟩ = start)
    (hw : ∀ᵐ ω ∂μ, ∀ t : HorizonTime (H : ℝ),
      w ω t - w ω ⟨0, le_rfl, H.coe_nonneg⟩ = G * B ⟨t, t.property.1⟩ ω)
    (hshort : ∀ t : HorizonTime (H : ℝ), expConv ν start T t + d ≤ need) :
    μ.real {ω | ∃ t, need ≤ x ω t} ≤
      min 1 (2 * Real.exp (-d ^ 2 / (8 * ReflectedOU.clock ν G H))) := by
  apply le_min measureReal_le_one
  have hsub : {ω | ∃ t, need ≤ x ω t} ≤ᵐ[μ]
      {ω | d / 2 ≤ pathSupAbs B H G ω} := by
    filter_upwards [hx, h0, hw, hB.cont] with ω hx h0 hw hc
    rintro ⟨t, ht⟩
    let b := pathSupAbs B H G ω
    have hb (s : ℝ≥0) (hs : s ≤ H) : |G * B s ω| ≤ b :=
      le_csSup (isCompact_Icc.image (hc.const_mul G).abs).bddAbove
        ⟨s, ⟨zero_le, hs⟩, rfl⟩
    have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb 0 zero_le)
    have he := scalar_reference_corridor H.coe_nonneg hν (x ω) (w ω) T hT hT0
      hx hb0 t (by
        intro s _
        rw [hw]
        exact hb ⟨s, s.property.1⟩ s.property.2)
    rw [h0] at he
    have hu := (abs_le.mp he).2
    have hs := hshort t
    change d / 2 ≤ b
    linarith
  have hp := brownian_maximal_bound hB H hH G (d / 2) hG (by positivity)
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans
    (hp.trans (deviation_price_le_clock hν hG hH))

end
end MindFormal.A699Shared
