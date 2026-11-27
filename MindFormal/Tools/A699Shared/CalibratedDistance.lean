import MindFormal.Tools.A699Shared.CalibratedLoadingPrice
import MindFormal.Tools.A699Shared.CalibratedRegularity
import MindFormal.Tools.A699Shared.ReflectedPerturbation
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory
open scoped NNReal
open MathFin.ItoIntegralL2 (timeMeasure)

/-- RC7.9's exact deterministic error charge after the fixed-chart Itô
identity. It compares only the actual pre-awareness prefix, retains the
minimal physical push, and charges the entering activity, complete-target
drift mismatch and original loading-error martingale separately. The
equation premise is supplied by `calibrated_chart_ito`, not by a consumer's
desired proximity or awareness conclusion. -/
theorem calibrated_distance (H S : ℝ≥0) (hSH : S ≤ H)
    (X K W E : ℝ≥0 → ℝ) (U : ℝ≥0 → ℝ)
    (hXc : Continuous X) (hKc : Continuous K) (hWc : Continuous W)
    {ν χ α T δ₀ δ b : ℝ} (hν : 0 < ν) (hα : 0 ≤ α)
    (hχ : Real.sqrt (2 * ν) * α < χ) (hT : 0 ≤ T)
    (hδ₀ : 0 ≤ δ₀) (hδ : 0 ≤ δ) (hb : 0 ≤ b)
    (hx : ∀ s ≤ S, X s ∈ Icc 0 α) (hx0 : X 0 ≤ δ₀)
    (hU : ∀ s ≤ S, |U s - T| ≤ δ)
    (hKm : MonotoneOn K (Icc 0 S))
    (hKf : ∀ a d, a ≤ d → d ≤ S → (∀ s ∈ Icc a d, 0 < X s) → K a = K d)
    (he : ∀ s ≤ S,
      calibratedTransform ν χ T (X s) - calibratedTransform ν χ T (X 0) =
        (∫ t in Ioc 0 s, if t ≤ S then calibratedResidual ν χ α T (U t) (X t)
          else 0 ∂timeMeasure) + (K s - K 0) / χ + (W s - W 0) + E s)
    (hE : ∀ s ≤ S, |E s| ≤ b) (s : ℝ≥0) (hs : s ≤ S) :
    |calibratedTransform ν χ T (X s) - reflectedBrownianPath 0 W hWc s| ≤
      2 * (δ₀ / calibratedMarginRoot ν χ α + calibratedDriftConstant ν χ α * δ * H + b) := by
  have hχp := (calibrated_margin hν.le hα hχ).1
  have hm : 0 < calibratedMarginRoot ν χ α :=
    Real.sqrt_pos.2 (calibrated_margin hν.le hα hχ).2
  have hD : 0 ≤ calibratedDriftConstant ν χ α := by
    unfold calibratedDriftConstant
    positivity
  have hYp (t : ℝ≥0) (ht : t ≤ S) : 0 ≤ calibratedTransform ν χ T (X t) := by
    have hp := (calibrated_transform_strictMono hν hα hχ hT).monotoneOn
      (show (0 : ℝ) ∈ Icc 0 α from ⟨le_rfl, hα⟩) (hx t ht) (hx t ht).1
    simpa only [calibrated_transform_zero] using hp
  apply reflected_perturbation_distance H S hSH
    (fun t ↦ calibratedTransform ν χ T (X t)) (fun t ↦ K t / χ) W E
    (fun t ↦ if t ≤ S then calibratedResidual ν χ α T (U t) (X t) else 0)
    ((continuous_calibratedTransform ν χ T).comp hXc) (hKc.div_const χ) hWc hYp
    (fun _ ha _ hb hab ↦ div_le_div_of_nonneg_right (hKm ha hb hab) hχp.le) _ _
    (div_nonneg hδ₀ hm.le) (mul_nonneg hD hδ) hb _ _ hE s hs
  · intro a d had hd hp
    have hk := hKf a d had hd (fun t ht ↦ by
      have hxt := hx t (ht.2.trans hd)
      have hpositive := hp t ht
      by_contra hn
      have hz : X t = 0 := le_antisymm (le_of_not_gt hn) hxt.1
      rw [hz, calibrated_transform_zero] at hpositive
      exact (lt_irrefl (0 : ℝ)) hpositive)
    rw [hk]
  · intro t ht
    convert he t ht using 1
    ring
  · rw [abs_of_nonneg (hYp 0 bot_le)]
    exact (calibrated_transform_le hν hα hχ hT (hx 0 bot_le)).trans
      (div_le_div_of_nonneg_right hx0 hm.le)
  · intro t ht
    rw [ite_eq_left ht]
    exact calibrated_residual_bound hν.le hα hχ hT (hx t ht) (hU t ht)


/-- The complete entering-state version of the fixed-chart perturbation bound for RC8. -/
theorem calibrated_distance_from (H S : ℝ≥0) (hSH : S ≤ H)
    (X K W E : ℝ≥0 → ℝ) (U : ℝ≥0 → ℝ)
    (hXc : Continuous X) (hKc : Continuous K) (hWc : Continuous W)
    {ν χ α T x₀ δ₀ δ b : ℝ} (hν : 0 < ν) (hα : 0 ≤ α)
    (hχ : Real.sqrt (2 * ν) * α < χ) (hT : 0 ≤ T) (hx₀ : x₀ ∈ Icc 0 α)
    (hδ₀ : 0 ≤ δ₀) (hδ : 0 ≤ δ) (hb : 0 ≤ b)
    (hx : ∀ s ≤ S, X s ∈ Icc 0 α) (hx0 : |X 0 - x₀| ≤ δ₀)
    (hU : ∀ s ≤ S, |U s - T| ≤ δ)
    (hKm : MonotoneOn K (Icc 0 S))
    (hKf : ∀ a d, a ≤ d → d ≤ S → (∀ s ∈ Icc a d, 0 < X s) → K a = K d)
    (he : ∀ s ≤ S,
      calibratedTransform ν χ T (X s) - calibratedTransform ν χ T (X 0) =
        (∫ t in Ioc 0 s, if t ≤ S then calibratedResidual ν χ α T (U t) (X t)
          else 0 ∂timeMeasure) + (K s - K 0) / χ + (W s - W 0) + E s)
    (hE : ∀ s ≤ S, |E s| ≤ b) (s : ℝ≥0) (hs : s ≤ S) :
    |calibratedTransform ν χ T (X s) -
      reflectedBrownianPath (calibratedTransform ν χ T x₀) W hWc s| ≤
      2 * (δ₀ / calibratedMarginRoot ν χ α + calibratedDriftConstant ν χ α * δ * H + b) := by
  have hχp := (calibrated_margin hν.le hα hχ).1
  have hm : 0 < calibratedMarginRoot ν χ α :=
    Real.sqrt_pos.2 (calibrated_margin hν.le hα hχ).2
  have hD : 0 ≤ calibratedDriftConstant ν χ α := by
    unfold calibratedDriftConstant
    positivity
  have hYp (t : ℝ≥0) (ht : t ≤ S) : 0 ≤ calibratedTransform ν χ T (X t) := by
    have hp := (calibrated_transform_strictMono hν hα hχ hT).monotoneOn
      (show (0 : ℝ) ∈ Icc 0 α from ⟨le_rfl, hα⟩) (hx t ht) (hx t ht).1
    simpa only [calibrated_transform_zero] using hp
  have hz : 0 ≤ calibratedTransform ν χ T x₀ := by
    have hh := (calibrated_transform_strictMono hν hα hχ hT).monotoneOn
      (show (0 : ℝ) ∈ Icc 0 α from ⟨le_rfl, hα⟩) hx₀ hx₀.1
    simpa only [calibrated_transform_zero] using hh
  apply reflected_perturbation_distance_from H S hSH
    (fun t ↦ calibratedTransform ν χ T (X t)) (fun t ↦ K t / χ) W E
    (fun t ↦ if t ≤ S then calibratedResidual ν χ α T (U t) (X t) else 0)
    ((continuous_calibratedTransform ν χ T).comp hXc) (hKc.div_const χ) hWc hYp
    (fun _ ha _ hb hab ↦ div_le_div_of_nonneg_right (hKm ha hb hab) hχp.le) _ _
    hz (div_nonneg hδ₀ hm.le) (mul_nonneg hD hδ) hb _ _ hE s hs
  · intro a d had hd hp
    have hk := hKf a d had hd (fun t ht ↦ by
      have hxt := hx t (ht.2.trans hd)
      have hpositive := hp t ht
      by_contra hn
      have hz : X t = 0 := le_antisymm (le_of_not_gt hn) hxt.1
      rw [hz, calibrated_transform_zero] at hpositive
      exact (lt_irrefl (0 : ℝ)) hpositive)
    rw [hk]
  · intro t ht
    convert he t ht using 1
    ring
  · exact (calibrated_transform_distance hν hα hχ hT (hx 0 bot_le) hx₀).trans
      (div_le_div_of_nonneg_right hx0 hm.le)
  · intro t ht
    rw [ite_eq_left ht]
    exact calibrated_residual_bound hν.le hα hχ hT (hx t ht) (hU t ht)

end
end MindFormal.A699Shared
