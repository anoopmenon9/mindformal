/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1046GeneralNoiseAttention.Departure
import MindFormal.Run.A1043LongRunAttention.ActTube

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A1059GeneralNoiseLongRun
noncomputable section
open Set MeasureTheory ProbabilityTheory A1029AttentionTiming
open scoped NNReal ENNReal

export MindFormal.A1046GeneralNoiseAttention
  (ActivityRow actRow act act_adapted act_measurable act_nonneg act_moment groundBasis
    pauseN pauseN_pos)

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- The run's construction event together with its original activity-driver
identities. No relation or value coefficient is required to be constant. -/
def ActivityGood (E : NoiseExperiment Ω N n T Λ J 𝒩) [∀ i, ActivityRow E i] (ω : Ω) : Prop :=
  E.data.toPhysicalNoiseData.Good ω ∧ ∀ i t,
    (𝒩.driver E.noise).path t ω (.inr (.inl i)) =
      loadedSum (actRow E i) E.ground.brownian t ω

theorem activity_good_ae (E : NoiseExperiment Ω N n T Λ J 𝒩) [∀ i, ActivityRow E i] :
    ∀ᵐ ω ∂E.ground.μ, ActivityGood E ω := by
  have hrows : ∀ᵐ ω ∂E.ground.μ, ∀ i t,
      (𝒩.driver E.noise).path t ω (.inr (.inl i)) =
        loadedSum (actRow E i) E.ground.brownian t ω :=
    ae_all_iff.mpr fun i ↦ A1046GeneralNoiseAttention.ActivityRow.original (E := E) (i := i)
  filter_upwards [physicalBrownian_good_ae E.data.toPhysicalNoiseData, hrows] with ω hg hr
  exact ⟨hg, hr⟩

/-- Only the named activity coordinate is identified with its constant row. -/
theorem activity_driver (E : NoiseExperiment Ω N n T Λ J 𝒩) [∀ i, ActivityRow E i] {ω : Ω}
    (hω : ActivityGood E ω) (t : ℝ≥0) (i : Fin N) :
    (E.data.toPhysicalNoiseData.globalData ω).driver t (.inr (.inl i)) =
      loadedSum (actRow E i) E.ground.brownian t ω :=
  (A1046GeneralNoiseAttention.primitive_driver E hω.1 t _).trans (hω.2 i t)

end
end MindFormal.A1059GeneralNoiseLongRun
