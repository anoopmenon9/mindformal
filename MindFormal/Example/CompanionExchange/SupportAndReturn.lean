import MindFormal.Example.CompanionExchange.Decisions
import MindFormal.Example.CompanionExchange.Noise

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionExchange
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ReceiptTiming
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {K : Fin 2 → ℝ} {hε : 0 < epsilon} {hε1 : epsilon ≤ 1}
  {hK : ∀ j, K j ∈ Icc (0 : ℝ) 1}
  {B : PairSource → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {r : PrimitiveGroup.NativeContinuation (exchangeGroup hε hε1 hK) hB}

def NativeTrial (L : r.Regulator) (ω : Ω) : Prop :=
  ∃ P : ∀ j, NativeSample L ω j, ∀ j, SharpTube (trialPath P j)

/-- L871's first native export. The original source event, all 56 signed
and activity rows, the actual joint world and the initial native clocks
discharge the complete W2.4 contract, uniformly in each person's reward.
No tube, successful request, fixed writer, calendar or Gaussian surrogate
is a hypothesis. The preparation is the declared entering state. -/
theorem native_trial_event (L : r.Regulator) (hupper : ∀ j, K j ≤ 4 / 5) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - exchangeFailure ≤ μ.real good ∧ ∀ ω ∈ good, NativeTrial L ω := by
  apply A640SharedReports.measurable_success_core (originalGood B) (NativeTrial L)
    (hp := originalGood_failure (hB := hB))
  have hi := original_innovations (completeExchange L) (fun _ ↦ rfl)
  filter_upwards [native_samples L, hi] with ω hs hi hg
  let P : ∀ j, NativeSample L ω j := fun j ↦ (hs j).some
  refine ⟨P, fun j ↦ ?_⟩
  apply (trialPath P j).sharp_tube (by norm_num [epsilon])
    (by norm_num [epsilon]) (hK j).1 (hupper j)
  intro t ht c
  rw [(trialPath P j).noise_id t ⟨ht.1, by linarith [ht.2]⟩]
  change |(P j).sharp.driver t.toNNReal c| ≤ noiseRadius
  rw [(P j).driver]
  have ht' : t.toNNReal ≤ (10 : ℝ≥0) := by
    exact_mod_cast (show (t.toNNReal : ℝ) ≤ 10 by
      rw [Real.coe_toNNReal t ht.1]
      exact ht.2)
  convert hi hg j t.toNNReal ht' c using 1
  norm_num [noiseRadius, noiseBudget]

/-- Global existence precedes, and is independent of, the successful
finite trial event. This is the complete prepared two-person family. -/
theorem native_family_exists (K : Fin 2 → ℝ)
    (hK : ∀ j, K j ∈ Icc (0 : ℝ) 1) (hupper : ∀ j, K j ≤ 4 / 5)
    (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    ∃ r : PrimitiveGroup.NativeContinuation
      (exchangeGroup (by norm_num [epsilon]) (by norm_num [epsilon]) hK) hB,
      ∃ L : r.Regulator, ∃ good : Set Ω, MeasurableSet good ∧
        1 - exchangeFailure ≤ μ.real good ∧ ∀ ω ∈ good, NativeTrial L ω := by
  obtain ⟨r, ⟨L⟩⟩ := native_exists (ε := epsilon) (by norm_num [epsilon])
    (by norm_num [epsilon]) hK hB hnull
  exact ⟨r, L, native_trial_event L hupper⟩

end
end MindFormal.CompanionExchange
