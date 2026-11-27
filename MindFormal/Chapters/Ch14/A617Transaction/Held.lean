import MindTag
import MindFormal.Tools.A617Transaction.Held

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A617Transaction
noncomputable section
open scoped BigOperators

/-- TX1.6, separately for each kind/horizon. The displayed content-vector
course has the entering bank, solves the complete held-pattern III writer,
and its shared residual decays at eta times squared presence norm / horizon.
These are the named deterministic comparison holds, not actual noisy paths. -/
@[clause "17.10" 24]
theorem result_17_10_24_L619 {I : Type*} [Fintype I]
    (C v : I → ℝ) (η τ κ : ℝ) (hC : patternNorm C≠0) (hτ : τ≠0) :
    heldValue C v η τ κ 0=v ∧
    (∀ h i, HasDerivAt (fun t ↦ heldValue C v η τ κ t i)
      (C i*η*(κ-patternForecast C (heldValue C v η τ κ h)/τ)) h) ∧
    (∀ h, κ-patternForecast C (heldValue C v η τ κ h)/τ=
      (κ-patternForecast C v/τ)*Real.exp (-(η*patternNorm C/τ)*h)) := by
  refine ⟨heldValue_initial C v η τ κ,fun h i ↦ heldValue_derivative C v η τ κ h hC hτ i,?_⟩
  intro h
  rw [heldValue_forecast C v η τ κ h hC]
  field_simp [hτ]
  ring

/-- TX1.7, the accumulated surprise-gain clock in logarithmic-ratio form
and the full relation-row course in its perpendicular/parallel eigenspaces.
The derivative retains prediction correction and binding. Zero initial
surprises contribute zero log terms; setting their gain weights to zero
recovers the further constant-gain corner. -/
@[clause "17.10" 25]
theorem result_17_10_25_L619 {I K : Type*} [Fintype I] [Fintype K]
    (C w : I → ℝ) (β receiver drive m0 : ℝ) (m γ δ : K → ℝ)
    (hC : patternNorm C≠0) (hγ : ∀ k, γ k≠0)
    (hloss : β*receiver+(1-β)*patternNorm C≠0) :
    (∀ h, accumulatedGain m0 m γ δ h=m0*h+∑ k,
      m k/(2*γ k)*Real.log ((1+δ k^2)/(1+δ k^2*Real.exp (-2*γ k*h)))) ∧
    (∀ h, HasDerivAt (accumulatedGain m0 m γ δ) (decayingGain m0 m γ δ h) h) ∧
    heldRow C w (β*receiver) (β*receiver+(1-β)*patternNorm C)
      ((1-β)*drive+β*receiver) (accumulatedGain m0 m γ δ) 0=w ∧
    (∀ h j, HasDerivAt
      (fun t ↦ heldRow C w (β*receiver) (β*receiver+(1-β)*patternNorm C)
        ((1-β)*drive+β*receiver) (accumulatedGain m0 m γ δ) t j)
      (decayingGain m0 m γ δ h*
        ((1-β)*C j*(drive-patternForecast C (heldRow C w (β*receiver)
          (β*receiver+(1-β)*patternNorm C) ((1-β)*drive+β*receiver)
          (accumulatedGain m0 m γ δ) h))+
          β*receiver*(C j-heldRow C w (β*receiver) (β*receiver+(1-β)*patternNorm C)
            ((1-β)*drive+β*receiver) (accumulatedGain m0 m γ δ) h j))) h) := by
  exact ⟨accumulatedGain_log_ratio m0 m γ δ,
    fun h ↦ accumulatedGain_derivative m0 m γ δ h hγ,
    heldRow_initial C w _ _ _ (accumulatedGain_initial m0 m γ δ),
    fun h j ↦ heldRow_derivative C w β receiver drive h hC hloss
      (accumulatedGain_derivative m0 m γ δ h hγ) j⟩

end
end MindFormal.A617Transaction
