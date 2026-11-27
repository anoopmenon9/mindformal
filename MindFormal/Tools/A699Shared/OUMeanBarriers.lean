import MindFormal.Tools.A699Shared.OUMean
import MindFormal.Tools.A699Shared.LevelHitComparison
import MindFormal.Tools.BrownianReflectionPrinciple
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

set_option maxHeartbeats 1000000 in
-- The scalar barriers use their own natural filtration on the same path.
/-- The mean part of SI6 for a continuing full scalar equation. The
target envelope is needed almost surely only before its actual hit, on all
future horizons. Both barriers use its same Brownian innovation. Neither
independence from the target nor Markovianity of the actual path is required.
Finiteness, integrability and the two explicit mean bounds are derived. -/
theorem ou_mean_barriers (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W μ)
    (hm : ∀ t, Measurable (W t)) (hc : ∀ ω, Continuous fun t ↦ W t ω)
    (ν : ℝ≥0) (χ lo hi α x₀ : ℝ) (hχ : χ ≠ 0) (hx₀ : 0 ≤ x₀) (hxα : x₀ ≤ α)
    (X target : ℝ≥0 → Ω → ℝ) (hXc : ∀ ω, Continuous fun t ↦ X t ω)
    (hXm : ∀ t, Measurable (X t)) (hX0 : ∀ᵐ ω ∂μ, X 0 ω = x₀)
    (hx : ∀ᵐ ω ∂μ, ∀ H : ℝ≥0, ScalarDynamics H.coe_nonneg
      (restrictScalar H (fun t ↦ X t ω) (hXc ω))
      (restrictScalar H (fun t ↦ χ * W t ω) ((hc ω).const_mul χ))
      (fun s ↦ ν * (target s.toNNReal ω - X s.toNNReal ω)))
    (hT : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < levelHit X α ω →
      lo ≤ target t ω ∧ target t ω ≤ hi) :
    ENNReal.ofReal (ouMeanPotential ν χ hi α x₀) ≤ (∫⁻ ω, levelHit X α ω ∂μ) ∧
      (∫⁻ ω, levelHit X α ω ∂μ) ≤ ENNReal.ofReal (ouMeanPotential ν χ lo α x₀) ∧
      (∀ᵐ ω ∂μ, levelHit X α ω < ∞) ∧
      Integrable (fun ω ↦ ENNReal.toReal (levelHit X α ω)) μ ∧
      ouMeanPotential ν χ hi α x₀ ≤ (∫ ω, ENNReal.toReal (levelHit X α ω) ∂μ) ∧
      (∫ ω, ENNReal.toReal (levelHit X α ω) ∂μ) ≤ ouMeanPotential ν χ lo α x₀ := by
  have hB := BrownianFiltration.singleton_natural hW hm
  let L := fun t ω ↦ globalScalar ν lo x₀ (fun s ↦ χ * W s ω) ((hc ω).const_mul χ) t
  let U := fun t ω ↦ globalScalar ν hi x₀ (fun s ↦ χ * W s ω) ((hc ω).const_mul χ) t
  have hL := global_ou_mean hB hc ν χ lo α x₀ hχ hx₀ hxα
  have hU := global_ou_mean hB hc ν χ hi α x₀ hχ hx₀ hxα
  have hb : ∀ᵐ ω ∂μ, levelHit U α ω ≤ levelHit X α ω ∧
      levelHit X α ω ≤ levelHit L α ω := by
    filter_upwards [hx, hT, hX0] with ω he ht h0
    exact global_scalar_target_bracket ν lo hi α x₀ hx₀ hxα
      (fun s ↦ χ * W s ω) ((hc ω).const_mul χ)
      (fun s ↦ X s ω) (fun s ↦ target s ω) (hXc ω) h0 he ht
  have hlo : ENNReal.ofReal (ouMeanPotential ν χ hi α x₀) ≤
      (∫⁻ ω, levelHit X α ω ∂μ) := by
    rw [← hU.1]
    exact lintegral_mono_ae (hb.mono fun _ h ↦ h.1)
  have hhi : (∫⁻ ω, levelHit X α ω ∂μ) ≤
      ENNReal.ofReal (ouMeanPotential ν χ lo α x₀) := by
    rw [← hL.1]
    exact lintegral_mono_ae (hb.mono fun _ h ↦ h.2)
  have htm : Measurable (levelHit X α) :=
    (isStoppingTime_levelHit
      (ℱ := Filtration.const ℝ≥0 mΩ le_rfl) (fun t ↦ (hXm t).stronglyMeasurable)
      hXc α).measurable'
  have hfinite : (∫⁻ ω, levelHit X α ω ∂μ) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hhi
  have htf : ∀ᵐ ω ∂μ, levelHit X α ω < ∞ := ae_lt_top htm hfinite
  have hti := integrable_toReal_of_lintegral_ne_top htm.aemeasurable hfinite
  refine ⟨hlo, hhi, htf, hti, ?_, ?_⟩
  · rw [integral_toReal htm.aemeasurable htf]
    have h := ENNReal.toReal_mono hfinite hlo
    simpa only [ENNReal.toReal_ofReal (ouMeanPotential_nonneg ν χ hi α x₀ hx₀ hxα)] using h
  · rw [integral_toReal htm.aemeasurable htf]
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hhi
    simpa only [ENNReal.toReal_ofReal (ouMeanPotential_nonneg ν χ lo α x₀ hx₀ hxα)] using h

end
end MindFormal.A699Shared
