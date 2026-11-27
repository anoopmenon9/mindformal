import MindFormal.Tools.A699Shared.StoppedOUMean
import MindFormal.Tools.A699Shared.ScalarCompensator
import MindFormal.Tools.A699Shared.StoppedScalarRow
import MindFormal.Tools.A699Shared.StoppedLevelRange
import MindFormal.Tools.A699Shared.StoppedFloor
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration
open scoped NNReal ENNReal Topology
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Unit → ℝ≥0 → Ω → ℝ}

set_option maxHeartbeats 1000000 in
-- The stopped original-row equation contains dependent continuity proofs.
/-- The finite stopped mean identity for an actual reflected OU equation.
The stop is constructed from its first closed-level hit. The scalar
compensator supplies the physical minimal floor; the same Brownian row
supplies the stopped integral and energy. No passage law is a premise. -/
theorem reflected_ou_capped_mean (hB : BrownianFiltration μ ℱ B)
    (hc : ∀ ω, Continuous fun t ↦ B () t ω) (H : ℝ≥0)
    (ν χ T α x₀ : ℝ) (hχ : χ ≠ 0) (hxα : x₀ ≤ α)
    (X : ℝ≥0 → Ω → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ ω, Continuous fun t ↦ X t ω) (hX0 : ∀ ω, X 0 ω = x₀)
    (hx : ∀ ω, ScalarDynamics H.coe_nonneg
      (restrictScalar H (fun t ↦ X t ω) (hXc ω))
      (restrictScalar H (fun t ↦ χ * B () t ω) ((hc ω).const_mul χ))
      (fun s ↦ ν * (T - X s.toNNReal ω))) :
    (∫ ω, (cappedLevelHit X α H ω : ℝ) ∂μ) +
        (∫ ω, ouMeanPotential ν χ T α (X (cappedLevelHit X α H ω) ω) ∂μ) =
          ouMeanPotential ν χ T α x₀ ∧
      (∫ ω, (cappedLevelHit X α H ω : ℝ) ∂μ) ≤ ouMeanPotential ν χ T α x₀ := by
  let τ := cappedLevelHit X α H
  have hτ := isStoppingTime_cappedLevelHit hXa hXc α H
  have hτH (ω : Ω) : τ ω ≤ H := cappedLevelHit_le X α H ω
  have hτm : Measurable τ := by
    simpa only [WithTop.untopD_coe] using hτ.measurable'.untopD 0
  let Z : ℝ≥0 → Ω → ℝ := fun t ω ↦ X (min t (τ ω)) ω
  let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ B () (min t (τ ω)) ω
  have hZe : Z = stoppedProcess X (fun ω ↦ (τ ω : WithTop ℝ≥0)) := by
    funext t ω
    simp only [Z, stoppedProcess, ← WithTop.coe_min]
    rfl
  have hWe : W = stoppedProcess (B ()) (fun ω ↦ (τ ω : WithTop ℝ≥0)) := by
    funext t ω
    simp only [W, stoppedProcess, ← WithTop.coe_min]
    rfl
  have hZa : StronglyAdapted ℱ Z := hZe ▸ hXa.stoppedProcess hXc hτ
  have hWa : StronglyAdapted ℱ W := hWe ▸ (hB.adapted ()).stoppedProcess hc hτ
  have hZc (ω : Ω) : Continuous fun t ↦ Z t ω :=
    (hXc ω).comp (continuous_id.min continuous_const)
  have hZ0 (ω : Ω) : Z 0 ω = x₀ := by
    simpa only [Z, min_eq_left (show (0 : ℝ≥0) ≤ τ ω from bot_le)] using hX0 ω
  have hZrange (t : ℝ≥0) (ω : Ω) : Z t ω ∈ Icc 0 α := by
    constructor
    · have hn := (hx ω).nonnegative
        ⟨min t (τ ω), (min t (τ ω)).coe_nonneg, (min_le_right _ _).trans (hτH ω)⟩
      simpa only [restrictScalar, ContinuousMap.coe_mk, ← NNReal.coe_min,
        Real.toNNReal_coe] using hn
    · change X (min t (τ ω)) ω ≤ α
      exact cappedLevelHit_before_le (hXc ω) ((hX0 ω).trans_le hxα) (min_le_right _ _)
  let K : ℝ≥0 → Ω → ℝ := fun t ω ↦
    scalarCompensator H ν T x₀ (fun s ↦ X s ω) (fun s ↦ χ * B () s ω) t
  let Q : ℝ≥0 → Ω → ℝ := fun t ω ↦ K (min t (τ ω)) ω
  have hKc (ω : Ω) : Continuous fun t ↦ K t ω :=
    scalarCompensator_continuous H ν T x₀ _ _ (hXc ω) ((hc ω).const_mul χ)
  have hKfloor (ω : Ω) := scalarCompensator_floor H ν T x₀ _ _
    (hXc ω) ((hc ω).const_mul χ) (hX0 ω) (hx ω)
  have hQc (ω : Ω) : Continuous fun t ↦ Q t ω :=
    (hKc ω).comp (continuous_id.min continuous_const)
  have hQfloor (ω : Ω) := floor_push_stopped (hτH ω) (fun t ↦ X t ω) (fun t ↦ K t ω)
    (hKfloor ω).2.1 (hKfloor ω).2.2
  let A : ℝ≥0 → Ω → ℝ := fun t ω ↦ Z t ω - x₀ - χ * (W t ω - B () 0 ω)
  have hAm (t : ℝ≥0) : Measurable (A t) :=
    (((hZa t).mono (ℱ.le t)).measurable.sub measurable_const).sub
      (measurable_const.mul (((hWa t).mono (ℱ.le t)).measurable.sub
        (((hB.adapted ()) 0).mono (ℱ.le 0)).measurable))
  have hAK (ω : Ω) (s : ℝ≥0) :
      A s ω = timePrimitive H (fun t ↦ if t ≤ τ ω then ν * (T - Z t ω) else 0) s +
        Q s ω := by
    rw [timePrimitive_stopped H (τ ω) (hτH ω)]
    have he : (∫ t in Ioc 0 (min s (τ ω)), ν * (T - Z t ω) ∂timeMeasure) =
        timePrimitive H (fun t ↦ ν * (T - X t ω)) (min s (τ ω)) := by
      rw [timePrimitive, min_eq_left ((min_le_right _ _).trans (hτH ω))]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      simp only [Z, min_eq_left (ht.2.trans (min_le_right _ _))]
    rw [he]
    dsimp only [A, Q, K, scalarCompensator, Z, W]
    rw [min_eq_left ((min_le_right _ _).trans (hτH ω))]
    ring
  have hid := stopped_ou_mean_identity hB H (stoppedScalarRow H χ hτ)
    ν χ T α x₀ hχ τ hτm hτH A Z Q
    (by
      filter_upwards [stoppedScalarRow_integral hB H χ hτ hτH] with ω hr s
      rw [hr s]
      dsimp only [A, W]
      ring)
    hAm (hZa.isStronglyPredictable_of_leftContinuous fun ω _ ↦ (hZc ω).continuousWithinAt)
    hZc hZ0 hZrange (Eventually.of_forall fun ω s _ ↦ hAK ω s)
    (Eventually.of_forall fun ω ↦ (hQc ω).continuousOn)
    (Eventually.of_forall fun ω ↦ (hQfloor ω).1)
    (Eventually.of_forall fun ω ↦ (hQfloor ω).2)
    (stoppedScalarRow_energy_sections H χ hτ)
  simpa only [Z, min_eq_right (hτH _)] using hid

/-- SI5's finite stopped identity instantiated on the constructed global
reflected OU path. All finite-horizon equations are supplied by the solver,
with its original additive Brownian source and zero-only reflection. -/
theorem global_ou_capped_mean (hB : BrownianFiltration μ ℱ B)
    (hc : ∀ ω, Continuous fun t ↦ B () t ω) (H ν : ℝ≥0)
    (χ T α x₀ : ℝ) (hχ : χ ≠ 0) (hx₀ : 0 ≤ x₀) (hxα : x₀ ≤ α) :
    let X := fun t ω ↦ globalScalar ν T x₀ (fun s ↦ χ * B () s ω) ((hc ω).const_mul χ) t
    (∫ ω, (cappedLevelHit X α H ω : ℝ) ∂μ) +
        (∫ ω, ouMeanPotential ν χ T α (X (cappedLevelHit X α H ω) ω) ∂μ) =
          ouMeanPotential ν χ T α x₀ ∧
      (∫ ω, (cappedLevelHit X α H ω : ℝ) ∂μ) ≤ ouMeanPotential ν χ T α x₀ := by
  exact reflected_ou_capped_mean hB hc H ν χ T α x₀ hχ hxα _
    (globalScalar_adapted ℱ ν T x₀ _ (fun ω ↦ (hc ω).const_mul χ)
      (fun t ↦ stronglyMeasurable_const.mul ((hB.adapted ()) t)))
    (fun ω ↦ globalScalar_continuous ν T hx₀ _ ((hc ω).const_mul χ))
    (fun ω ↦ globalScalar_zero ν T hx₀ _ ((hc ω).const_mul χ))
    (fun ω ↦ globalScalar_dynamics ν T hx₀ _ ((hc ω).const_mul χ) H)

end
end MindFormal.A699Shared
