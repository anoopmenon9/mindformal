import MindFormal.Run.A907OutputSupport.PathBounds
import MindFormal.Tools.A907OutputSupport.SteeringCore
import MindFormal.Equations.A897NativeProbability.OutputSteering
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

/-! The steering velocity of the value vector: each content's value projection
follows its profile from the actual start. The velocity reads only the start, so
it is known at time zero. -/

namespace MindFormal.A907OutputSupport
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld Filter
open A897NativeProbability
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.propDecidable

variable {C T : Type*} [Fintype C] [Fintype T] {n : ℕ} {m : ℕ}

/-- The value projection `ℓ · v_i` of a state. -/
def projection {Λ : Type*} (ℓ : Fin n → T → ℝ) (s : MindState C n T Λ) (i : C) : ℝ :=
  ∑ b, ∑ τ, ℓ b τ * mindValue s i b τ

/-- One nonzero readout weight, the same for every content. -/
def readWeight (ℓ : Fin n → T → ℝ) (_hℓ : ∃ bt : Fin n × T, ℓ bt.1 bt.2 ≠ 0) :
    C → Fin n × T → ℝ := fun _ bt ↦ ℓ bt.1 bt.2

theorem readWeight_ne (ℓ : Fin n → T → ℝ) (hℓ : ∃ bt : Fin n × T, ℓ bt.1 bt.2 ≠ 0) :
    ∀ i : C, ∃ bt, readWeight ℓ hℓ i bt ≠ 0 := fun _ ↦ hℓ

/-- The steering velocity of the whole value vector, from the start projections `P`. -/
def steerVelocity (ℓ : Fin n → T → ℝ) (hℓ : ∃ bt : Fin n × T, ℓ bt.1 bt.2 ≠ 0)
    (word : Fin m → C) (s : Fin m → ℝ) (ρ tr low high : ℝ) (P : C → ℝ) (t : ℝ≥0) :
    ValueIndex C n T → ℝ :=
  projectionLift (readWeight ℓ hℓ) (readWeight_ne ℓ hℓ)
    (fun i ↦ profileRate word s ρ tr low high P i t)

theorem projection_lift (ℓ : Fin n → T → ℝ) (hℓ : ∃ bt : Fin n × T, ℓ bt.1 bt.2 ≠ 0)
    (p : C → ℝ) (i : C) :
    ∑ b, ∑ τ, ℓ b τ * projectionLift (readWeight ℓ hℓ) (readWeight_ne ℓ hℓ) p (i, b, τ) =
      p i := by
  have h := outputProjection_lift (readWeight ℓ hℓ) (readWeight_ne ℓ hℓ) p i
  unfold outputProjection at h
  rw [Fintype.sum_prod_type] at h
  exact h

theorem projectionLift_norm_le (ℓ : Fin n → T → ℝ) (hℓ : ∃ bt : Fin n × T, ℓ bt.1 bt.2 ≠ 0)
    (p : C → ℝ) (z : C × (Fin n × T)) :
    |projectionLift (readWeight ℓ hℓ) (readWeight_ne ℓ hℓ) p z| ≤
      |p z.1| / |ℓ (Classical.choose hℓ).1 (Classical.choose hℓ).2| := by
  unfold projectionLift
  split_ifs
  · rw [abs_div]
    rfl
  · simp only [abs_zero]
    positivity

theorem profileRate_measurable₂ (word : Fin m → C) (s : Fin m → ℝ) (ρ tr low high : ℝ)
    (i : C) : Measurable fun q : (C → ℝ) × ℝ≥0 ↦ profileRate word s ρ tr low high q.1 i q.2 := by
  unfold profileRate
  have hP : Measurable fun q : (C → ℝ) × ℝ≥0 ↦ q.1 i := (measurable_pi_apply i).comp measurable_fst
  have hind (S : Set ℝ≥0) (hS : MeasurableSet S) :
      Measurable fun q : (C → ℝ) × ℝ≥0 ↦ S.indicator (fun _ ↦ (1 : ℝ)) q.2 :=
    (measurable_const.indicator hS).comp measurable_snd
  refine Measurable.add ((((hP.min measurable_const).sub hP).div_const _).mul
    (hind _ measurableSet_Ioc)) (Finset.measurable_fun_sum _ fun k _ ↦ ?_)
  split_ifs
  · exact ((measurable_const.sub (hP.min measurable_const)).div_const _).mul
      ((hind _ measurableSet_Ioc).sub (hind _ measurableSet_Ioc))
  · exact measurable_const

theorem steerVelocity_measurable₂ (ℓ : Fin n → T → ℝ) (hℓ : ∃ bt : Fin n × T, ℓ bt.1 bt.2 ≠ 0)
    (word : Fin m → C) (s : Fin m → ℝ) (ρ tr low high : ℝ) :
    Measurable fun q : (C → ℝ) × ℝ≥0 ↦ steerVelocity ℓ hℓ word s ρ tr low high q.1 q.2 := by
  apply Measurable.of_eval
  intro z
  change Measurable fun q : (C → ℝ) × ℝ≥0 ↦ projectionLift (readWeight ℓ hℓ) (readWeight_ne ℓ hℓ)
    (fun i ↦ profileRate word s ρ tr low high q.1 i q.2) z
  unfold projectionLift
  split_ifs
  · exact (profileRate_measurable₂ word s ρ tr low high z.1).div_const _
  · exact measurable_const

theorem steerVelocity_integral (ℓ : Fin n → T → ℝ) (hℓ : ∃ bt : Fin n × T, ℓ bt.1 bt.2 ≠ 0)
    (word : Fin m → C) (s : Fin m → ℝ) {ρ tr low high : ℝ} (P : C → ℝ)
    (hρ : 0 < ρ) (htr : 0 < tr) (hs : ∀ k, 0 ≤ s k) (t : ℝ≥0) (z : C × (Fin n × T)) :
    (∫ u in Ioc (0 : ℝ≥0) t, steerVelocity ℓ hℓ word s ρ tr low high P u z ∂timeMeasure) =
      projectionLift (readWeight ℓ hℓ) (readWeight_ne ℓ hℓ)
        (fun i ↦ profile word s ρ tr low high P i t) z := by
  simp only [steerVelocity]
  unfold projectionLift
  split_ifs
  · rw [integral_div, profileRate_integral word s P z.1 hρ htr hs t]
  · simp

end
end MindFormal.A907OutputSupport
