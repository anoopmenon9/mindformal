import MindFormal.Example.A617Judgment.FiveBounds
import MindFormal.Run.A617Judgment.BoundedNative
import MindFormal.Run.A595Finite.Template
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! J15's all-time original-ground native experiment. The strict-past returned
program, entering state and forty original loadings are primitive data; the
state, normal push, stopped equations and causal receipts are constructed. -/
namespace MindFormal.A617Judgment.FiveContent
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal BigOperators ENNReal
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Noise → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

def primitiveWorld : PrimitiveWorld μ ℱ (fun _ : Unit ↦ mind.sensed) where
  emit _ h _ _ := returned (h ())
  joint := by
    apply Measurable.of_eval
    intro a
    exact (returned_measurable.comp actionPast_measurable).comp
      ((measurable_coe_nnreal_real.comp measurable_fst).prodMk
        (measurable_subtype_coe.comp ((measurable_pi_apply ()).comp
          (measurable_fst.comp measurable_snd))))
  progressive := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    apply Measurable.of_eval
    intro a
    exact (returned_measurable.comp actionPast_measurable).comp
      ((measurable_coe_nnreal_real.comp
        (measurable_subtype_coe.comp measurable_fst)).prodMk
        (measurable_subtype_coe.comp ((measurable_pi_apply ()).comp
          (measurable_fst.comp measurable_snd))))
  common_bound := .of_forall fun _ _ _ ↦ ⟨5, by norm_num, fun _ _ ↦ by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 5)).mpr
    intro a
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 5)).mpr
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (returned_bounds _ i).1]
    exact (returned_bounds _ i).2⟩
  nonnegative := fun _ _ _ _ i ↦ (returned_bounds _ i).1
  off_sensed := by
    intro _ _ _ _ i hi
    exact False.elim (hi (by simp [mind, RationalMind.toInstance, data]))

def primitive : PrimitiveGroup μ ℱ Unit (fun _ ↦ 5) (fun _ ↦ 2)
    (fun _ ↦ Unit) (fun _ ↦ Unit) Noise where
  member _ := mind
  admission _ := hsAdmissionOfConstant admitted
    { matrix := mind.amplitude (0,0,0), constant := fun _ ↦ rfl }
  start _ _ := 0
  start_measurable _ := stronglyMeasurable_const
  start_physical _ := .of_forall fun _ ↦ by
    constructor <;> intros <;> norm_num [mindActivity, mindTrace]
  release _ _ _ := 0
  release_measurable _ := measurable_const
  pulseRemaining _ _ _ := 0
  pulse_measurable _ := measurable_const
  world := primitiveWorld

abbrev Native (hB : BrownianFiltration μ ℱ B) := primitive.NativeContinuation hB

theorem rawInput_bound (r : Native hB) (t : ℝ≥0) (ω : Ω) :
    ‖r.rawInput t ω ()‖ ≤ (5 : ℝ≥0) := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 5)).mpr
  intro i
  change ‖returned _ i‖ ≤ 5
  rw [Real.norm_eq_abs, abs_of_nonneg (returned_bounds _ i).1]
  exact (returned_bounds _ i).2

theorem input_primary (k : Fin 3) :
    0 ≤ inputVector k 2 ∧ inputVector k 2 ≤ 4/5 ∧
      0 ≤ inputVector k 3 ∧ inputVector k 3 ≤ 4/5 := by
  fin_cases k <;> norm_num [inputVector]

theorem returned_primary (h : FiniteActionHistory (Fin 5)) :
    0 ≤ returned h 2 ∧ returned h 2 ≤ 4/5 ∧
      0 ≤ returned h 3 ∧ returned h 3 ≤ 4/5 := by
  unfold returned
  split_ifs <;> exact input_primary _

variable [ℱ.IsRightContinuous]

def nativeComplete {r : Native hB} (L : r.Regulator) :=
  BoundedNative.complete L 5 (fun _ ↦ rfl) (rawInput_bound r)

omit [ℱ.IsRightContinuous] in
theorem native_floor {r : Native hB} (L : r.Regulator) :
    CountableContinuationRepair.OrdinaryFloor (nativeComplete L) () where
  activity _ := rfl
  other c hc := by
    change (if mindFloor c then some 0 else none) = none
    rw [hc]
    rfl
  upper _ := rfl

/-- The solver is applied to primitive data on the given usual original
Brownian ground; no enclosure, successful record or read is an input. -/
theorem native_exists (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    ∃ E : CompleteExperiment (A := Unit) (N := fun _ ↦ 5) (n := fun _ ↦ 2)
      (V := fun _ ↦ Unit) (Λ := fun _ ↦ Unit) hB,
      E.observed.member () = mind ∧
      (∀ᵐ ω ∂μ, E.observed.path () 0 ω = 0) ∧
      CountableContinuationRepair.OrdinaryFloor E () := by
  obtain ⟨r⟩ := PrimitiveGroup.exists_native_continuation primitive hB hnull
  obtain ⟨L⟩ := r.exists_regulator hnull
  refine ⟨nativeComplete L, rfl, ?_, native_floor L⟩
  exact r.initial.mono fun _ h ↦ h ()

end
end MindFormal.A617Judgment.FiveContent
