/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1046GeneralNoiseAttention.WindowNoise
import MindFormal.Tools.A699Shared.VectorBrownian
import MindFormal.Tools.A699Shared.CutFiltration

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A1625LongOmission
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter ItoFiltration GroupsWorld A699Shared
open A1046GeneralNoiseAttention (act act_adapted act_continuous groundBasis primitive_driver)
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- Normalize the actual activity innovation without changing any of the native
run's sources, coefficients, or information. -/
def activityDriver (E : NoiseExperiment Ω N n T Λ J 𝒩) (G : Fin N → ℝ)
    (i : Fin N) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (𝒩.driver E.noise).path t ω (.inr (.inl i)) / G i

/-- The B10.10 activity drivers are Brownian on the full original ground. -/
structure ActivityNoise (E : NoiseExperiment Ω N n T Λ J 𝒩) (G : Fin N → ℝ) : Prop where
  positive : ∀ i, 0 < G i
  brownian : BrownianFiltration E.ground.μ E.ground.filtration (activityDriver E G)

/-- On every finite horizon, the actual activity martingales are integrals
against the original finite sources and their joint bracket has constant
diagonal density. The original predictable directions may depend on the
run, including on its other innovations. -/
structure DiagonalActivityRows (E : NoiseExperiment Ω N n T Λ J 𝒩) (G : Fin N → ℝ) : Prop where
  positive : ∀ i, 0 < G i
  original : ∀ H : ℝ≥0, ∃ f : Fin N → OriginalRow E.ground.filtration E.ground.μ H J,
    (∀ i k, rowCovDensity (f i) (f k) =ᵐ[predMeasure E.ground.filtration E.ground.μ H]
      fun _ ↦ if i = k then (G i)^2 else 0) ∧
    (∀ i t, t ≤ H → (fun ω ↦ (𝒩.driver E.noise).path t ω (.inr (.inl i))) =ᵐ[E.ground.μ]
      rowCont (groundBasis E) H (f i) t)

theorem activityNoise_of_rows {E : NoiseExperiment Ω N n T Λ J 𝒩} {G : Fin N → ℝ}
    (R : DiagonalActivityRows E G) : ActivityNoise E G := by
  refine ⟨R.positive, brownianFiltration_of_orthonormal_rows (groundBasis E) (activityDriver E G)
    (fun i t ↦ (((𝒩.driver E.noise).adapted (.inr (.inl i)) t).measurable.div_const (G i)).stronglyMeasurable) ?_ ?_⟩
  · intro i
    filter_upwards [(𝒩.driver E.noise).continuous] with ω hω
    exact ((continuous_apply _).comp hω).div_const _
  · intro H
    obtain ⟨f, hf, he⟩ := R.original H
    refine ⟨fun i ↦ (G i)⁻¹ • f i, ?_, ?_⟩
    · intro i k
      filter_upwards [rowCovDensity_smul_left (G i)⁻¹ (f i) ((G k)⁻¹ • f k),
        rowCovDensity_smul_left (G k)⁻¹ (f k) (f i), hf i k] with z h₁ h₂ hh
      rw [h₁, rowCovDensity_symm (f i), h₂, rowCovDensity_symm (f k), hh]
      by_cases hik : i = k
      · subst k
        simp only [ite_true]
        field_simp [(R.positive i).ne']
      · simp [hik]
    · intro i t ht
      filter_upwards [he i t ht, rowCont_smul (groundBasis E) H (G i)⁻¹ (f i)] with ω hω hs
      rw [hs t]
      simp [activityDriver, hω, div_eq_mul_inv, mul_comm]

variable {E : NoiseExperiment Ω N n T Λ J 𝒩} {G : Fin N → ℝ}

/-- At every time on the construction event the native driver is the
innovation used in the Brownian tube. This reads the carried run's driver. -/
theorem physical_driver_ae (C : ActivityNoise E G) :
    ∀ᵐ ω ∂E.ground.μ, ∀ (i : Fin N) (t : ℝ≥0),
      (E.data.toPhysicalNoiseData.globalData ω).driver t (.inr (.inl i)) =
        G i * activityDriver E G i t ω := by
  filter_upwards [physicalBrownian_good_ae E.data.toPhysicalNoiseData] with ω hω i t
  rw [primitive_driver E hω]
  unfold activityDriver
  field_simp [(C.positive i).ne']

/-- The activity total measures the current state of the carried run. -/
def actMoment (E : NoiseExperiment Ω N n T Λ J 𝒩) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ i, act E i t ω ^ 2

theorem actMoment_adapted (E : NoiseExperiment Ω N n T Λ J 𝒩) (t : ℝ≥0) :
    Measurable[E.ground.filtration t] (actMoment E t) := by
  unfold actMoment
  exact Finset.measurable_sum _ fun i _ ↦ ((act_adapted E i t).measurable).pow_const 2

theorem actMoment_continuous (E : NoiseExperiment Ω N n T Λ J 𝒩) (ω : Ω) :
    Continuous (fun t ↦ actMoment E t ω) :=
  continuous_finsetSum _ fun i _ ↦ (act_continuous E i ω).pow 2

theorem actMoment_at_measurable (E : NoiseExperiment Ω N n T Λ J 𝒩) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime E.ground.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    Measurable[hτ.measurableSpace] (fun ω ↦ actMoment E (τ ω) ω) := by
  have ha : StronglyAdapted E.ground.filtration (actMoment E) :=
    fun t ↦ (actMoment_adapted E t).stronglyMeasurable
  exact GroupsWorld.measurable_progressive_sample
    (ha.isStronglyProgressive_of_continuous (actMoment_continuous E)) hτ

/-- The finite equilibrium bound in (B10.2) and (B10.3). -/
def momentStar (E : NoiseExperiment Ω N n T Λ J 𝒩) (G : Fin N → ℝ) : ℝ :=
  ∑ i, ((1 - E.mind.drift.activity.g)^2 + (G i)^2 / E.mind.drift.activity.ν)

theorem momentStar_pos (C : ActivityNoise E G) (i : Fin N) : 0 < momentStar E G := by
  unfold momentStar
  have hν := E.mind.drift.activity.ν_pos
  have hG := C.positive i
  exact Finset.sum_pos' (fun k _ ↦ by positivity) ⟨i, Finset.mem_univ _, by positivity⟩

end
end MindFormal.A1625LongOmission
