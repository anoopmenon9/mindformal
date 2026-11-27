import MindFormal.Example.A617Judgment.FiveParameters
import MindFormal.Example.A617Judgment.FiveSupport
import MindFormal.Run.A617Judgment.PreparedNative
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Two signed elapsed - time experiments. The question and the complete physical
preparation are fixed within each early / late pair. Only the carried answer release
changes. All forty original sources, full writers and strict - past returns remain. -/
namespace MindFormal.A617Judgment.Elapsed
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal BigOperators ENNReal
attribute [local instance] Classical.propDecidable

abbrev Noise := FiveContent.Noise

def old (z : Bool) : Fin 5 := if z then 0 else 1

def fresh (z : Bool) : Fin 5 := if z then 1 else 0

def data : RationalMind 5 2 Unit Unit Noise :=
  {FiveContent.data with outputs := fun i ↦ i = 0 ∨ i = 1
                         awarenessBar := 1 / 10
                         pause := fun _ ↦ 1}

theorem data_admissible : data.Admissible := by
  refine {FiveContent.data_admissible with
    awareness_nonneg := ?_, pause_pos := ?_}
  all_goals norm_num [data]

def mind : EquationInstance 5 2 Unit Unit Noise :=
  {data.toInstance data_admissible (1 / 1000000) with
    drive := FiveContent.drive, gain := FiveContent.gain}

theorem admitted : InstanceAdmission mind := by
  refine {FiveContent.admitted with
    awareness_nonnegative := ?_, pause_positive := ?_}
  all_goals norm_num [mind,data,RationalMind.toInstance]

def start (z : Bool) : MindState (Fin 5) 2 Unit Unit := fun c ↦ match c with
  | .inl (i,j) => if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 / 1000000 else 0
  | .inr (.inl i) => if i = old z then 1 / 4 else 0
  | _ => 0

theorem start_physical (z : Bool) : PhysicalMindState (start z) := by
  constructor
  · intro i
    change 0 ≤ if i = old z then (1 / 4 : ℝ) else 0
    split_ifs <;> norm_num
  · intro i l; exact le_rfl

def load (z : Bool) (i : Fin 5) : ℝ :=
  if i = old z then 1 else if i = fresh z then 4 else
    if i = 2 then 3 / 5 else if i = 3 then 4 / 5 else 1

def returned (z : Bool) (h : FiniteActionHistory (Fin 5)) (i : Fin 5) : ℝ :=
  load z i + if i = 4 ∧ (h.val 0).2 ≠ Sum.inr () then 1 / 1000 else 0

theorem load_bounds (z : Bool) (i : Fin 5) : 0 ≤ load z i ∧ load z i ≤ 4 := by
  cases z <;> fin_cases i <;> norm_num [load,old,fresh]

theorem returned_bounds (z : Bool) (h : FiniteActionHistory (Fin 5)) (i : Fin 5) :
    0 ≤ returned z h i ∧ returned z h i ≤ 5 := by
  have hl := load_bounds z i
  unfold returned
  split_ifs <;> constructor <;> linarith

theorem returned_close (z : Bool) (h : FiniteActionHistory (Fin 5)) (i : Fin 5) :
    |returned z h i - load z i| ≤ 1 / 1000 := by
  unfold returned
  split_ifs <;> norm_num

theorem returned_primary (z : Bool) (h : FiniteActionHistory (Fin 5)) :
    0 ≤ returned z h 2 ∧ returned z h 2 ≤ 4 / 5 ∧
      0 ≤ returned z h 3 ∧ returned z h 3 ≤ 4 / 5 := by
  cases z <;> norm_num [returned,load,old,fresh]

theorem returned_measurable (z : Bool) : Measurable (returned z) := by
  apply Measurable.of_eval
  intro i
  apply measurable_const.add
  apply Measurable.ite _ measurable_const measurable_const
  exact (MeasurableSet.const _).inter
    ((((measurable_pi_apply 0).comp measurable_subtype_coe).snd
      (measurableSet_singleton (Sum.inr ()))).compl)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Noise → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

def world (z : Bool) : PrimitiveWorld μ ℱ (fun _ : Unit ↦ mind.sensed) where
  emit _ h _ _ := returned z (h ())
  joint := by
    apply Measurable.of_eval
    intro a
    exact ((returned_measurable z).comp actionPast_measurable).comp
      ((measurable_coe_nnreal_real.comp measurable_fst).prodMk
        (measurable_subtype_coe.comp ((measurable_pi_apply ()).comp
          (measurable_fst.comp measurable_snd))))
  progressive := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    apply Measurable.of_eval
    intro a
    exact ((returned_measurable z).comp actionPast_measurable).comp
      ((measurable_coe_nnreal_real.comp
        (measurable_subtype_coe.comp measurable_fst)).prodMk
        (measurable_subtype_coe.comp ((measurable_pi_apply ()).comp
          (measurable_fst.comp measurable_snd))))
  common_bound := .of_forall fun _ _ _ ↦ ⟨5, by norm_num, fun _ _ ↦ by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 5)).mpr
    intro a
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 5)).mpr
    intro i
    rw [Real.norm_eq_abs,abs_of_nonneg (returned_bounds z _ i).1]
    exact (returned_bounds z _ i).2⟩
  nonnegative := fun _ _ _ _ i ↦ (returned_bounds z _ i).1
  off_sensed := by
    intro _ _ _ _ i hi
    exact False.elim (hi (by change i ∈ Finset.univ; exact Finset.mem_univ i))

def release (late : Bool) : ℝ≥0 := if late then 1 / 2 else 1 / 100

def primitive (z late : Bool) : PrimitiveGroup μ ℱ Unit (fun _ ↦ 5) (fun _ ↦ 2)
    (fun _ ↦ Unit) (fun _ ↦ Unit) Noise where
  member _ := mind
  admission _ := hsAdmissionOfConstant admitted
    {matrix := mind.amplitude (0,0,0), constant := fun _ ↦ rfl}
  start _ _ := start z
  start_measurable _ := stronglyMeasurable_const
  start_physical _ := .of_forall fun _ ↦ start_physical z
  release _ _ c := if c then 0 else release late
  release_measurable _ := measurable_const
  pulseRemaining _ _ _ := 0
  pulse_measurable _ := measurable_const
  world := world z

abbrev Native (z late : Bool) (hB : BrownianFiltration μ ℱ B) :=
  (primitive z late).NativeContinuation hB

variable {z late : Bool} {r : Native z late hB} (L : r.Regulator)

abbrev actual := L.observed

variable [ℱ.IsRightContinuous]

def complete := PreparedNative.complete L ⌈‖start z‖⌉₊ 5 (fun _ ↦ rfl) (fun _ _ ↦ by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 5)).mpr
  intro i
  change ‖returned z _ i‖ ≤ 5
  rw [Real.norm_eq_abs,abs_of_nonneg (returned_bounds z _ i).1]
  exact (returned_bounds z _ i).2)

omit [ℱ.IsRightContinuous] in
theorem floor : CountableContinuationRepair.OrdinaryFloor (complete L) () where
  activity _ := rfl
  other c hc := by
    change (if mindFloor c then some 0 else none) = none
    rw [hc]
    rfl
  upper _ := rfl

end
end MindFormal.A617Judgment.Elapsed
