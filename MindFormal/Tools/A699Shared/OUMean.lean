import MindFormal.Tools.A699Shared.OUCappedMean
import MindFormal.Tools.A699Shared.CappedMeanLimit
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld
open scoped NNReal ENNReal Topology

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Unit → ℝ≥0 → Ω → ℝ}

theorem measurable_at_cappedLevelHit (X : ℝ≥0 → Ω → ℝ)
    (ha : StronglyAdapted ℱ X) (hc : ∀ ω, Continuous fun t ↦ X t ω)
    (α : ℝ) (H : ℝ≥0) : Measurable fun ω ↦ X (cappedLevelHit X α H ω) ω := by
  let τ := cappedLevelHit X α H
  have hτ := isStoppingTime_cappedLevelHit ha hc α H
  have hm := ((ha.stoppedProcess hc hτ H).mono (ℱ.le H)).measurable
  have he : stoppedProcess X (fun ω ↦ (τ ω : WithTop ℝ≥0)) H =
      fun ω ↦ X (τ ω) ω := by
    funext ω
    simp only [stoppedProcess, ← WithTop.coe_min]
    change X (min H (τ ω)) ω = X (τ ω) ω
    rw [min_eq_right (cappedLevelHit_le X α H ω)]
  rwa [he] at hm

set_option maxHeartbeats 1000000 in
-- All compact equations instantiate the original-row stopped identity.
/-- SI5 for a continuous adapted solution of the original reflected OU
equation on every finite horizon. The first hit, its almost-sure finiteness,
integrability and explicit double-integral mean are all derived. No finite
box or finite-time event is extrapolated to infinite time. -/
theorem reflected_ou_mean (hB : BrownianFiltration μ ℱ B)
    (hc : ∀ ω, Continuous fun t ↦ B () t ω)
    (ν χ T α x₀ : ℝ) (hχ : χ ≠ 0) (hxα : x₀ ≤ α)
    (X : ℝ≥0 → Ω → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ ω, Continuous fun t ↦ X t ω) (hX0 : ∀ ω, X 0 ω = x₀)
    (hx : ∀ (H : ℝ≥0) ω, ScalarDynamics H.coe_nonneg
      (restrictScalar H (fun t ↦ X t ω) (hXc ω))
      (restrictScalar H (fun t ↦ χ * B () t ω) ((hc ω).const_mul χ))
      (fun s ↦ ν * (T - X s.toNNReal ω))) :
    (∫⁻ ω, levelHit X α ω ∂μ) = ENNReal.ofReal (ouMeanPotential ν χ T α x₀) ∧
      (∀ᵐ ω ∂μ, levelHit X α ω < ∞) ∧
      Integrable (fun ω ↦ ENNReal.toReal (levelHit X α ω)) μ ∧
      (∫ ω, ENNReal.toReal (levelHit X α ω) ∂μ) = ouMeanPotential ν χ T α x₀ := by
  let c : ℕ → Ω → ℝ≥0 := fun n ↦ cappedLevelHit X α n
  let f := ouMeanPotential ν χ T α
  let v : ℕ → Ω → ℝ := fun n ω ↦ f (X (c n ω) ω)
  have hcm (n : ℕ) : Measurable (c n) := by
    have hs := isStoppingTime_cappedLevelHit hXa hXc α n
    simpa only [WithTop.untopD_coe] using hs.measurable'.untopD 0
  have hf : Continuous f := (ouMeanPotential_smooth ν χ T α).continuous
  have hvm (n : ℕ) : Measurable (v n) :=
    hf.measurable.comp (measurable_at_cappedLevelHit X hXa hXc α n)
  have hr (n : ℕ) (ω : Ω) : X (c n ω) ω ∈ Icc 0 α := by
    constructor
    · have hn := (hx n ω).nonnegative
        ⟨c n ω, (c n ω).coe_nonneg, cappedLevelHit_le X α n ω⟩
      simpa only [restrictScalar, ContinuousMap.coe_mk, Real.toNNReal_coe] using hn
    · exact cappedLevelHit_before_le (hXc ω) ((hX0 ω).trans_le hxα) le_rfl
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
    (s := Icc (0 : ℝ) α)
  apply mean_from_capped_identities (fun ω ↦ levelHit X α ω)
    (isStoppingTime_levelHit hXa hXc α).measurable' c hcm
    (fun n ω ↦ coe_cappedLevelHit X α n ω) v hvm
    (fun n ω ↦ ouMeanPotential_nonneg ν χ T α _ (hr n ω).1 (hr n ω).2)
    D (fun n ω ↦ hD _ (hr n ω))
  · intro n ω hn
    have he := cappedLevelHit_contact (hXc ω) ((hX0 ω).trans_le hxα)
      ((levelHit_le_iff (hXc ω) α n).mp hn)
    change ouMeanPotential ν χ T α (X (cappedLevelHit X α n ω) ω) = 0
    rw [he]
    exact (ouMeanPotential_boundary_generator ν χ T α hχ).2.1
  · intro n
    exact (reflected_ou_capped_mean hB hc n ν χ T α x₀ hχ hxα
      X hXa hXc hX0 (hx n)).1

/-- The full SI5 law of the constructed global scalar solver, with the
original additive Brownian source, arbitrary nonnegative entering position
below the bar, and minimal zero-only reflection. Provides the finite mean
as the evaluated potential, not as an input law for an unspecified path. -/
theorem global_ou_mean (hB : BrownianFiltration μ ℱ B)
    (hc : ∀ ω, Continuous fun t ↦ B () t ω) (ν : ℝ≥0)
    (χ T α x₀ : ℝ) (hχ : χ ≠ 0) (hx₀ : 0 ≤ x₀) (hxα : x₀ ≤ α) :
    let X := fun t ω ↦ globalScalar ν T x₀ (fun s ↦ χ * B () s ω) ((hc ω).const_mul χ) t
    (∫⁻ ω, levelHit X α ω ∂μ) = ENNReal.ofReal (ouMeanPotential ν χ T α x₀) ∧
      (∀ᵐ ω ∂μ, levelHit X α ω < ∞) ∧
      Integrable (fun ω ↦ ENNReal.toReal (levelHit X α ω)) μ ∧
      (∫ ω, ENNReal.toReal (levelHit X α ω) ∂μ) = ouMeanPotential ν χ T α x₀ := by
  exact reflected_ou_mean hB hc ν χ T α x₀ hχ hxα _
    (globalScalar_adapted ℱ ν T x₀ _ (fun ω ↦ (hc ω).const_mul χ)
      (fun t ↦ stronglyMeasurable_const.mul ((hB.adapted ()) t)))
    (fun ω ↦ globalScalar_continuous ν T hx₀ _ ((hc ω).const_mul χ))
    (fun ω ↦ globalScalar_zero ν T hx₀ _ ((hc ω).const_mul χ))
    (fun H ω ↦ globalScalar_dynamics ν T hx₀ _ ((hc ω).const_mul χ) H)

end
end MindFormal.A699Shared
