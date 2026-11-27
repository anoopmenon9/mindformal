import MindFormal.Run.WritingVariation
import MindFormal.Tools.CompanionExchange.PresenceCode

set_option linter.style.header false

namespace MindFormal.CompanionExchange
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- Exact variation of constants for the complete one-content TD
coefficient. Its sole dynamics premise is the original integral equation;
no Gaussian law, support or solution formula is supplied. -/
theorem value_formula (η τ : ℝ) (H : ℝ≥0) (p p' : ℝ → ℝ)
    (hp : Continuous p) (hp' : Continuous p')
    (hd : ∀ s, HasDerivAt p (p' s) s)
    (w : C(ℝ≥0, ℝ)) (v : ℝ → ℝ) (hv : Continuous v)
    (he : ∀ s ∈ Icc 0 (H : ℝ), v s =
      (∫ u in (0 : ℝ)..s, (η * p u * (p' u - p u / τ)) * v u) +
        (w s.toNNReal - w 0)) :
    v H = pathValue η τ p p' H w := by
  let α : ℝ → ℝ := fun s ↦ η * p s * (p' s - p s/τ)
  have hc : Continuous α := (hp.const_mul η).mul (hp'.sub (hp.div_const τ))
  have hl (s : ℝ) : (∫ u in (0 : ℝ)..s, -α u) = -learningLog η τ p s := by
    rw [intervalIntegral.integral_neg, learningLog_integral η τ p p' hp hp' hd]
  have hex (s : ℝ) : Real.exp (∫ u in (0 : ℝ)..s, -α u) =
      (learningFactor η τ p s)⁻¹ := by
    rw [hl, Real.exp_neg]
    rfl
  have hh := linear_variation (W0 := 0) H.coe_nonneg v
    (fun s ↦ w s.toNNReal - w 0) (fun s ↦ -α s) (fun _ ↦ 0)
    (hc.neg.intervalIntegrable 0 H) intervalIntegrable_const hv
    ((w.continuous.comp continuous_real_toNNReal).sub continuous_const) (by
      intro s hs
      simpa only [zero_sub, neg_mul, sub_neg_eq_add, zero_add] using he s hs)
  simp only [mul_zero, intervalIntegral.integral_zero, zero_add] at hh
  rw [hl, neg_neg] at hh
  simp_rw [hex] at hh
  rw [Real.exp_neg, Real.toNNReal_coe] at hh
  change v H = learningFactor η τ p H *
    ((learningFactor η τ p H)⁻¹ * (w H - w 0) -
      ∫ s in (0 : ℝ)..(H : ℝ),
        (learningFactor η τ p s)⁻¹ * -α s * (w s.toNNReal - w 0)) at hh
  rw [hh]
  unfold pathValue weightedBrownian
  congr 2
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only [α, inverseFactorRate]
  ring

end
end MindFormal.CompanionExchange
