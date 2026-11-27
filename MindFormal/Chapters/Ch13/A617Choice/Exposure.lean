import MindFormal.Run.A617Choice.Encounter
import MindFormal.Chapters.Ch13.ProspectExposure
import MindTag

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld EncounterIncidence
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- 16.17.8; ORDER L621, PT1.7--8 at their actual learning hold.
E is the complete original-noise experiment with physical activity floor
and signed unbounded W/v. Existing stationary joint moments and the true
martingale holds center the complete gain-weighted II writers and this
identity-response III coordinate; no writer equality is a premise. K
retains the baseline, event delivery, every other content and covariance.
The actual conditional presences partition E C, giving the exact learned
event coefficient, its difference from episode frequency and all three
over/under/matched tests. Positive E H and E C justify the displayed
normalizations; the residual and learning scale remain explicit. A common
cross-prospect scale/residual and an independently calibrated local native
read are still required to turn this coefficient into a choice weight.
Gain acts through the complete II equation and its induced actual C,
not as a new multiplier of III. Rates are not merged; no actual transient
mean is identified with the averaged learning comparison or a ratio of
means with a mean noisy ratio. No invariant regime, acquisition, event
independence or supplied proof step is assumed. -/
@[clause "16.17" 8]
theorem result_16_17_8_L621
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (boundary : A648CenteredOccupation.NativeBoundaries E)
    (a : A) (t : ℝ≥0) (i : Fin (N a)) (k : Fin (n a)) (v : V a)
    (HII : ∀ j l, A617Judgment.StationaryMoments E a t (.inl (j, l)))
    (hmII : ∀ j l, OriginalMartingale E a (.inl (j, l)))
    (H : A617Judgment.StationaryMoments E a t (.inr (.inr (.inl (i, k, v)))))
    (hm : OriginalMartingale E a (.inr (.inr (.inl (i, k, v)))))
    (event : Set Ω) (d₀ d₁ : ℝ) (K : EncounterHolds E a i k v event d₀ d₁)
    (hp : 0 < μ.real event) (hp1 : μ.real event < 1)
    (hC : 0 < ∫ ω, presence E a i 0 ω ∂μ)
    (hH : 0 < ∫ ω, retention E a i v 0 ω ∂μ) (hd₁ : 0 < d₁) :
    let C := presence E a i 0
    let V₀ := fun ω ↦ mindValue (E.observed.path a 0 ω) i k v
    let H₀ := retention E a i v 0
    let Q := otherContent E a i k v 0
    let p := μ.real event
    let C₁ := conditionalPresence μ C event
    let C₀ := conditionalPresence μ C eventᶜ
    (∀ j l, (∫ ω, A652JudgmentBalance.relationWriter E a j l 0 ω ∂μ) = 0) ∧
    (∫ ω, V₀ ω ∂μ) = learnedResidual μ C V₀ H₀ Q d₀ +
      d₁ * learningScale μ C H₀ * incidence μ C event ∧
    ((∫ ω, V₀ ω ∂μ) - learnedResidual μ C V₀ H₀ Q d₀) /
      (d₁ * learningScale μ C H₀) = incidence μ C event ∧
    incidence μ C event = Prospect.exposureWeight p C₁ C₀ ∧
    incidence μ C event - p = p * (1 - p) * (C₁ - C₀) / (p * C₁ + (1 - p) * C₀) ∧
    (p < incidence μ C event ↔ C₀ < C₁) ∧
    (incidence μ C event < p ↔ C₁ < C₀) ∧
    (incidence μ C event = p ↔ C₁ = C₀) := by
  dsimp only
  let M : EncounterIncidence.StationaryMoments μ (presence E a i 0)
      (fun ω ↦ mindValue (E.observed.path a 0 ω) i k v) (retention E a i v 0)
      (otherContent E a i k v 0) event d₀ d₁ := {
    presence_integrable := K.presence_integrable
    value_integrable := K.value_integrable
    retention_integrable := K.retention_integrable
    retention_value_integrable := K.retention_value_integrable
    other_integrable := K.other_integrable
    mean_retention_pos := hH
    balance := stationary_product E boundary a t i k v H hm event d₀ d₁ K }
  obtain ⟨he, _, ht⟩ := conditional_partition μ K.measurable_event
    K.presence_integrable hp hp1
  have hi : incidence μ (presence E a i 0) event = Prospect.exposureWeight
      (μ.real event) (conditionalPresence μ (presence E a i 0) event)
      (conditionalPresence μ (presence E a i 0) eventᶜ) := by
    unfold incidence Prospect.exposureWeight
    rw [he, ht]
  have hd : 0 < μ.real event * conditionalPresence μ (presence E a i 0) event +
      (1 - μ.real event) * conditionalPresence μ (presence E a i 0) eventᶜ := by
    rw [ ← ht]
    exact hC
  refine ⟨fun j l ↦ relation_balance E boundary a t j l (HII j l) (hmII j l),
    mean_value_decomposition μ M hC, calibrated_mean μ M hC hd₁, hi, ?_, ?_⟩
  · rw [hi]
    exact Prospect.exposure_difference _ _ _ hd
  · rw [hi]
    exact Prospect.exposure_tests hp hp1 hd

end
end MindFormal.A617Choice
