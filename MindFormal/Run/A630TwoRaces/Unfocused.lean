import MindFormal.Run.A630TwoRaces.Moving
import MindFormal.Run.CountableContinuationRepair.SharpEvent
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory CountableContinuationRepair GroupsWorld ItoFiltration
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- Recompute only the focus argument on the same actual moving state,
input, relations, values and traces. This is not a second run. -/
def unfocusedTarget (G : SharpPath N n T Λ) (i : Fin N) (s : ℝ) : ℝ :=
  normalizedTarget G.data.activity.σ G.data.activity.g
    (assembledInputs G.data (G.input s) 0 (G.state s)) i

theorem unfocused_measurable (G : SharpPath N n T Λ)
    (hd : PresenceIndependentRegularity G.data) (hu : Measurable G.input) (i : Fin N) :
    Measurable (unfocusedTarget G i) := by
  let d0 := {G.data with presenceDerivative := fun _ _ ↦ 0}
  have hreg : PhysicalCoefficientRegularity d0 := by
    refine ⟨hd.transform, hd.drive, hd.residue, hd.presence, ?_, hd.reward, hd.response,
      hd.gain, hd.beta_nonnegative, hd.beta_le_one, hd.drive_growth, hd.reward_growth,
      hd.response_growth, hd.gain_bound⟩
    intro R hR
    exact ⟨0, (LipschitzWith.const _).lipschitzOnWith⟩
  have hm : Measurable (fun s ↦ assembledDrift (extendMindData d0)
      (G.input s) 0 (G.state s) (.inr (.inl i))) :=
    (measurable_pi_apply _).comp
      ((assembledDrift_localLipschitz _ (extendMindData_regular d0 hreg)).continuous.measurable.comp
        (hu.prodMk (measurable_const.prodMk G.state.continuous.measurable)))
  have heq : unfocusedTarget G i = fun s ↦ G.data.activity.ν⁻¹ *
      assembledDrift (extendMindData d0) (G.input s) 0 (G.state s) (.inr (.inl i)) +
        mindActivity (G.state s) i := by
    funext s
    rw [extendMindData_drift_eq d0 (G.input s) 0 (G.state s) (G.input_nonneg s)
      (fun _ ↦ by simp) (G.physical s).2]
    change unfocusedTarget G i s = G.data.activity.ν⁻¹ *
      (G.data.activity.ν * (unfocusedTarget G i s - mindActivity (G.state s) i)) +
        mindActivity (G.state s) i
    rw [← mul_assoc, inv_mul_cancel₀ G.data.activity.ν_pos.ne', one_mul, sub_add_cancel]
  rw [heq]
  exact (hm.const_mul _).add
    (((continuous_apply _).comp G.state.continuous).measurable)

theorem unfocused_integrable (G : SharpPath N n T Λ)
    (hd : PresenceIndependentRegularity G.data) (hu : Measurable G.input)
    (i : Fin N) (H : ℝ) : IntervalIntegrable (unfocusedTarget G i) volume 0 H := by
  apply (intervalIntegrable_const (c := 1-G.data.activity.g)).mono_fun'
    (unfocused_measurable G hd hu i).aestronglyMeasurable
  exact .of_forall fun s ↦ by
    have hb := assembledTarget_bounds G.data (G.input s) 0 (G.state s) i
    simpa only [unfocusedTarget, Real.norm_eq_abs, abs_of_nonneg hb.1] using hb.2.le

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {Na na : A → ℕ} {V La : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (La a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := Na) (n := na) (V := V) (Λ := La) hB}

theorem native_unfocused_integrable {a : A} {ω : Ω} (R : SharpRealization E a ω)
    (i : Fin (Na a)) (H : ℝ) :
    IntervalIntegrable (unfocusedTarget R.path i) volume 0 H := by
  apply unfocused_integrable R.path
  · rw [R.data]
    exact (E.admitted a).regular
  · have hm := measurable_progressive_joint E.observed.input_progressive
    have hu : Measurable (fun t : ℝ ↦ E.observed.input t.toNNReal ω a) :=
      (measurable_pi_apply a).comp (hm.comp
        (continuous_real_toNNReal.measurable.prodMk measurable_const))
    have heq : R.path.input = fun t ↦ E.observed.input t.toNNReal ω a := funext R.input
    rwa [heq]

end
end MindFormal.A630TwoRaces
