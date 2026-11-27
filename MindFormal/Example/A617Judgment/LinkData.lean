import MindFormal.Example.ReadWitnessArithmetic
import MindFormal.Run.A617Judgment.PreparedNative
import MindFormal.Run.A617Judgment.WriterRanges
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The two signed link-strength countercases. The same positive link to
one numerical report is strengthened within a pair. The other report has a
small question bias. Every coordinate uses the original positive common
Brownian source, with both II terms, both III kinds and act returns live. -/
namespace MindFormal.A617Judgment.LinkStrength
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal BigOperators ENNReal

def old (z : Bool) : Fin 4 := if z then 0 else 1

def fresh (z : Bool) : Fin 4 := if z then 1 else 0

def links (z strong : Bool) (i j : Fin 4) : ℚ :=
  if i = fresh z ∧ j = 2 then (if strong then 10 else 1 / 100) else
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 / 1000000 else 0

def data (z strong : Bool) : RationalMind 4 2 Unit Unit Unit :=
  {ReadWitness.data 1 (1 / 100) (1 / 10) (links z strong) 0 true with
    attentionActivity := 1
    actionBar := 0
    pause := fun _ ↦ 1}

theorem data_admissible (z strong : Bool) : (data z strong).Admissible := by
  refine {ReadWitness.admissible 1 (1 / 100) (1 / 10) (links z strong) 0 true
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) with
    attention_nonneg := ?_, pause_pos := ?_}
  all_goals norm_num [data]

def mind (z strong : Bool) : EquationInstance 4 2 Unit Unit Unit :=
  (data z strong).toInstance (data_admissible z strong) (1 / 1000000000000000)

theorem admitted (z strong : Bool) : InstanceAdmission (mind z strong) :=
  (data z strong).admission (data_admissible z strong) (by norm_num)

def start (z strong : Bool) : MindState (Fin 4) 2 Unit Unit := fun c ↦ match c with
  | .inl (i,j) => links z strong i j
  | .inr (.inl i) => if i = 2 then 3 / 5 else 0
  | .inr (.inr (.inr (i,_))) => if i = 2 then 3 / 5 else 0
  | _ => 0

theorem start_physical (z strong : Bool) : PhysicalMindState (start z strong) := by
  constructor
  · intro i
    change 0 ≤ if i = 2 then (3 / 5 : ℝ) else 0
    split_ifs <;> norm_num
  · intro i l
    change 0 ≤ if i = 2 then (3 / 5 : ℝ) else 0
    split_ifs <;> norm_num

def input (z : Bool) (i : Fin 4) : ℚ :=
  if i = old z then 1 / 10 else if i = 2 then 1 else 0

theorem input_bounds (z : Bool) (i : Fin 4) :
    0 ≤ input z i ∧ input z i ≤ 1 := by
  cases z <;> fin_cases i <;> norm_num [input,old]

theorem returned_bounds (z : Bool) (h : FiniteActionHistory (Fin 4)) (i : Fin 4) :
    0 ≤ ReadWitness.returned (input z) h i ∧ ReadWitness.returned (input z) h i ≤ 5 := by
  have hi := input_bounds z i
  have he := ReadWitness.returned_bounds (input z) h i
  constructor
  · have hi' : (0 : ℝ) ≤ (input z i : ℝ) := by exact_mod_cast hi.1
    exact hi'.trans he.1
  · have hh : (input z i : ℝ) ≤ 1 := by exact_mod_cast hi.2
    norm_num [ReadWitness.slow] at he
    linarith

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Unit → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

def world (z strong : Bool) : PrimitiveWorld μ ℱ (fun _ : Unit ↦ (mind z strong).sensed) where
  emit _ h _ _ := ReadWitness.returned (input z) (h ())
  joint := by
    apply Measurable.of_eval
    intro a
    exact ((ReadWitness.returned_measurable (input z)).comp actionPast_measurable).comp
      ((measurable_coe_nnreal_real.comp measurable_fst).prodMk
        (measurable_subtype_coe.comp ((measurable_pi_apply ()).comp
          (measurable_fst.comp measurable_snd))))
  progressive := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    apply Measurable.of_eval
    intro a
    exact ((ReadWitness.returned_measurable (input z)).comp actionPast_measurable).comp
      ((measurable_coe_nnreal_real.comp
        (measurable_subtype_coe.comp measurable_fst)).prodMk
        (measurable_subtype_coe.comp ((measurable_pi_apply ()).comp
          (measurable_fst.comp measurable_snd))))
  common_bound := .of_forall fun _ _ _ ↦ ⟨5,by norm_num,fun _ _ ↦ by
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

def primitive (z strong : Bool) : PrimitiveGroup μ ℱ Unit (fun _ ↦ 4) (fun _ ↦ 2)
    (fun _ ↦ Unit) (fun _ ↦ Unit) Unit where
  member _ := mind z strong
  admission _ := hsAdmissionOfConstant (admitted z strong)
    {matrix := (mind z strong).amplitude (0,0,0),constant := fun _ ↦ rfl}
  start _ _ := start z strong
  start_measurable _ := stronglyMeasurable_const
  start_physical _ := .of_forall fun _ ↦ start_physical z strong
  release _ _ c := if c then 0 else 1 / 2
  release_measurable _ := measurable_const
  pulseRemaining _ _ _ := 0
  pulse_measurable _ := measurable_const
  world := world z strong

abbrev Native (z strong : Bool) (hB : BrownianFiltration μ ℱ B) :=
  (primitive z strong).NativeContinuation hB

variable {z strong : Bool} {r : Native z strong hB} (L : r.Regulator)

abbrev actual := L.observed

variable [ℱ.IsRightContinuous]

def complete := PreparedNative.complete L ⌈‖start z strong‖⌉₊ 5 (fun _ ↦ rfl) (fun _ _ ↦ by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 5)).mpr
  intro i
  change ‖ReadWitness.returned (input z) _ i‖ ≤ 5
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
end MindFormal.A617Judgment.LinkStrength
