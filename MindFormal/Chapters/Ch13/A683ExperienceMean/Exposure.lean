import MindFormal.Run.A683ExperienceMean.Encounter
import MindFormal.Run.GroupsWorld.NativeMargins
import MindFormal.Chapters.Ch13.EncounterIncidence.Statistics

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A683ExperienceMean
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld A617Choice EncounterIncidence
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- The native path is physical almost surely. Null exceptional histories
do not require a new pointwise positivity assumption on that path. -/
theorem statistical_law_ae (μ : Measure Ω) [IsProbabilityMeasure μ]
    {C : Ω → ℝ} {event : Set Ω} (hA : MeasurableSet event)
    (hC : Integrable C μ) (hC₀ : ∀ᵐ ω ∂μ, 0 ≤ C ω)
    (hp : 0 < μ.real event) (hp1 : μ.real event < 1)
    (hd : 0 < μ.real event * conditionalPresence μ C event +
      (1 - μ.real event) * conditionalPresence μ C eventᶜ) :
    IncidenceLaw μ C event := by
  obtain ⟨he, hn, ht⟩ := conditional_partition μ hA hC hp hp1
  have hc₁ : 0 ≤ conditionalPresence μ C event := by
    rw [conditionalPresence_eq]
    exact div_nonneg (integral_nonneg_of_ae (ae_restrict_of_ae hC₀)) measureReal_nonneg
  have hc₀ : 0 ≤ conditionalPresence μ C eventᶜ := by
    rw [conditionalPresence_eq]
    exact div_nonneg (integral_nonneg_of_ae (ae_restrict_of_ae hC₀)) measureReal_nonneg
  have hr : incidence μ C event = Prospect.exposureWeight (μ.real event)
      (conditionalPresence μ C event) (conditionalPresence μ C eventᶜ) := by
    rw [incidence, he, ht]
    rfl
  obtain ⟨hl, hu, hz, ho⟩ := ratio_bounds hp hp1 hc₁ hc₀ hd
  obtain ⟨ha, hb, hm⟩ := Prospect.exposure_tests hp hp1 hd
  refine ⟨hc₁, hc₀, he, hn, ht, by rwa [ht], hr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hr]
    exact Prospect.exposure_difference _ _ _ hd
  all_goals rwa [hr]

variable {A J : Type*} [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- DW6.4 on the same native III coordinate at DW6.3's horizon mean hold.
The algebraic moment record is constructed from the derived product
balance; it is not a hypothesis containing the desired writer equation.
The residual retains all other contents and covariance, while the scale
and positive normalizing denominators remain explicit. -/
theorem stationary_incidence (boundary : A648CenteredOccupation.NativeBoundaries E)
    (a : A) (t : ℝ≥0) (i : Fin (N a)) (k : Fin (n a)) (v : V a)
    (H : A617Judgment.StationaryMoments E a t (.inr (.inr (.inl (i, k, v)))))
    (hzero : (∫ ω, NativeExpectationRepair.innovation E a t
      (.inr (.inr (.inl (i, k, v)))) ω ∂μ) = 0)
    (event : Set Ω) (d₀ d₁ : ℝ) (K : EncounterHolds E a i k v event d₀ d₁)
    (hp : 0 < μ.real event) (hp1 : μ.real event < 1)
    (hC : 0 < ∫ ω, presence E a i 0 ω ∂μ)
    (hH : 0 < ∫ ω, retention E a i v 0 ω ∂μ) (hd₁ : 0 < d₁) :
    let C := presence E a i 0
    let V₀ := fun ω ↦ mindValue (E.observed.path a 0 ω) i k v
    let H₀ := retention E a i v 0
    let Q := otherContent E a i k v 0
    (∫ ω, V₀ ω ∂μ) = learnedResidual μ C V₀ H₀ Q d₀ +
      d₁ * learningScale μ C H₀ * incidence μ C event ∧
    ((∫ ω, V₀ ω ∂μ) - learnedResidual μ C V₀ H₀ Q d₀) /
      (d₁ * learningScale μ C H₀) = incidence μ C event ∧
    IncidenceLaw μ C event := by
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
    balance := stationary_product E boundary a t i k v H hzero event d₀ d₁ K }
  obtain ⟨_, _, ht⟩ := conditional_partition μ K.measurable_event
    K.presence_integrable hp hp1
  have hd : 0 < μ.real event * conditionalPresence μ (presence E a i 0) event +
      (1 - μ.real event) * conditionalPresence μ (presence E a i 0) eventᶜ := by
    rw [← ht]
    exact hC
  have hn : ∀ᵐ ω ∂μ, 0 ≤ presence E a i 0 ω := by
    filter_upwards [E.observed.physical] with ω hω
    exact (E.admitted a).presence_nonnegative _ ((hω a 0).2 i)
  exact ⟨mean_value_decomposition μ M hC, calibrated_mean μ M hC hd₁,
    statistical_law_ae μ K.measurable_event K.presence_integrable hn hp hp1 hd⟩

/-- A displayed probability equals stationary time probability only with
its separate duration accounting. This partition identity needs neither
stationarity nor a zero innovation expectation. -/
theorem duration_incidence (a : A) (i : Fin (N a)) (event : Set Ω)
    (hA : MeasurableSet event) (hC : Integrable (presence E a i 0) μ)
    (p : ℝ) (duration : μ.real event = p) (hp : 0 < p) (hp1 : p < 1) :
    incidence μ (presence E a i 0) event = Prospect.exposureWeight p
      (conditionalPresence μ (presence E a i 0) event)
      (conditionalPresence μ (presence E a i 0) eventᶜ) := by
  obtain ⟨he, _, ht⟩ := conditional_partition μ hA hC
    (duration.symm ▸ hp) (duration.symm ▸ hp1)
  unfold incidence Prospect.exposureWeight
  rw [he, ht, duration]

/-- The actual native IV/V score is calibrated to the unadjusted value
mean, residual and scale separately. The incidence is derived, rather
than supplied as a native score or decision equality. Common units across
prospects require these same scale/residual calibrations for each read. -/
theorem stationary_native_read (boundary : A648CenteredOccupation.NativeBoundaries E)
    (a : A) (t : ℝ≥0) (i : Fin (N a)) (k : Fin (n a)) (v : V a)
    (H : A617Judgment.StationaryMoments E a t (.inr (.inr (.inl (i, k, v)))))
    (hzero : (∫ ω, NativeExpectationRepair.innovation E a t
      (.inr (.inr (.inl (i, k, v)))) ω ∂μ) = 0)
    (event : Set Ω) (d₀ d₁ : ℝ) (K : EncounterHolds E a i k v event d₀ d₁)
    (hp : 0 < μ.real event) (hp1 : μ.real event < 1)
    (hC : 0 < ∫ ω, presence E a i 0 ω ∂μ)
    (hH : 0 < ∫ ω, retention E a i v 0 ω ∂μ) (hd₁ : 0 < d₁)
    (readH : ℝ≥0) (ω : Ω) (clock : Bool) (readTime : ℝ) (output : Fin (N a))
    (offset gain baseline unit : ℝ) (hunit : 0 < unit)
    (hroute : E.observed.nativeScore readH ω a clock readTime output = offset + gain *
      (∫ z, mindValue (E.observed.path a 0 z) i k v ∂μ))
    (hresidual : baseline = offset + gain * learnedResidual μ (presence E a i 0)
      (fun z ↦ mindValue (E.observed.path a 0 z) i k v) (retention E a i v 0)
      (otherContent E a i k v 0) d₀)
    (hscale : unit = gain * (d₁ * learningScale μ
      (presence E a i 0) (retention E a i v 0))) :
    (E.observed.nativeScore readH ω a clock readTime output - baseline) / unit =
      incidence μ (presence E a i 0) event := by
  have hm := (stationary_incidence E boundary a t i k v H hzero event d₀ d₁ K
    hp hp1 hC hH hd₁).2.1
  have hs : d₁ * learningScale μ (presence E a i 0) (retention E a i v 0) ≠ 0 :=
    (mul_pos hd₁ (div_pos hC hH)).ne'
  apply (div_eq_iff hunit.ne').mpr
  rw [hroute, hresidual, hscale]
  have he := (div_eq_iff hs).mp hm
  linear_combination gain * he

end
end MindFormal.A683ExperienceMean
