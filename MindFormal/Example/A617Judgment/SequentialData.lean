import MindFormal.Example.A617Judgment.FiveNative
import MindFormal.Example.ReadWitnessArithmetic
import MindFormal.Run.A617Judgment.PreparedNative
import MindFormal.Run.A617Judgment.WriterRanges
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! A causal two-token experiment. Slot 2's physical input is withdrawn at
1, a blank follows, slot 3 is presented on (1.1,2.1), and the answer is
released at 2.2. The physical state is never reset. A second feature channel
can change while the signed fine-comparison bank remains identical. -/
namespace MindFormal.A617Judgment.Sequential
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal BigOperators

abbrev Noise := FiveContent.Noise

def links (i j : Fin 5) : ℚ :=
  if i=0 then (if j=2 then 4 else if j=3 then -4 else 0)
  else if i=1 then (if j=2 then -4 else if j=3 then 4 else 0) else 0

def data : RationalMind 5 2 Unit Unit Noise :=
  {FiveContent.data with
    ν := 1
    g := 1 / 10000
    driveFocus := ReadWitness.slow
    residue := 0
    η := fun b ↦ (b.val+1)*ReadWitness.slow
    gainFloor := ReadWitness.slow
    gainWeight := fun _ _ ↦ ReadWitness.slow
    gainCap := 1
    attentionActivity := 1
    outputActivity := 1
    outputValue := fun b _ ↦ if b=0 then 1 else 0
    outputs := fun i ↦ i=0 ∨ i=1
    awarenessBar := 1 / 10
    actionBar := 0
    pause := fun c ↦ if c then 11 / 10 else 1}

theorem admissible : data.Admissible := by
  refine {FiveContent.data_admissible with
    ν_pos := ?_,g_pos := ?_,g_lt_one := ?_,η_pos := ?_,
    driveFocus_pos := ?_,gainFloor_pos := ?_,gainWeight_nonneg := ?_,
    gainCap_nonneg := ?_,attention_nonneg := ?_,output_nonneg := ?_,
    awareness_nonneg := ?_,pause_pos := ?_}
  all_goals repeat' intro
  all_goals norm_num [data,ReadWitness.slow]
  all_goals positivity

def mind : EquationInstance 5 2 Unit Unit Noise :=
  data.toInstance admissible (1 / 1000000000000000)

theorem admitted : InstanceAdmission mind :=
  data.admission admissible (by norm_num)

def start : MindState (Fin 5) 2 Unit Unit := fun c ↦ match c with
  | .inl (i,j) => links i j
  | .inr (.inl i) => if i=4 then 1 / 2 else 0
  | _ => 0

theorem start_physical : PhysicalMindState start := by
  constructor
  · intro i
    change 0 ≤ if i=4 then (1 / 2 : ℝ) else 0
    split_ifs <;> norm_num
  · intro i l
    exact le_rfl

/-- Sensory levels. Fine stimuli and the signed fine bank do not change
with boost. The latter changes only the separate feature channel 4. -/
def input (different boost : Bool) (t : ℝ) (i : Fin 5) : ℝ :=
  if i=0 then 493 / 500 else if i=1 then 507 / 500 else
  if i=2 then (if t < 1 then (if different then 3 else 1 / 10) else 0) else
  if i=3 then (if 11 / 10 < t ∧ t < 21 / 10 then 1 / 10 else 0) else
  if boost then (if t < 1 then 2000 else 0) else 20

theorem input_bounds (different boost : Bool) (t : ℝ) (i : Fin 5) :
    0 ≤ input different boost t i ∧ input different boost t i ≤ 2000 := by
  cases different <;> cases boost <;> fin_cases i <;>
    dsimp only [input] <;> split_ifs <;> norm_num

theorem input_measurable (different boost : Bool) :
    Measurable (fun t : ℝ ↦ (fun i ↦ (input different boost t i : ℝ))) := by
  have h1 : MeasurableSet {t : ℝ | t < 1} := measurableSet_Iio
  have h2 : MeasurableSet {t : ℝ | 11 / 10 < t ∧ t < 21 / 10} :=
    measurableSet_Ioi.inter measurableSet_Iio
  apply measurable_pi_iff.mpr
  intro i
  fin_cases i <;> cases boost <;> cases different <;> norm_num [input]
  all_goals first
    | exact measurable_const
    | exact Measurable.ite h1 measurable_const measurable_const
    | exact Measurable.ite h2 measurable_const measurable_const

def returned (different boost : Bool) (t : ℝ) (h : FiniteActionHistory (Fin 5))
    (i : Fin 5) : ℝ := by
  exact input different boost t i +
    if (h.val 0).2 = Sum.inr () then (0 : ℝ) else (ReadWitness.slow : ℝ)

theorem returned_bounds (different boost : Bool) (t : ℝ)
    (h : FiniteActionHistory (Fin 5)) (i : Fin 5) :
    (input different boost t i : ℝ) ≤ returned different boost t h i ∧
    returned different boost t h i ≤ (input different boost t i : ℝ) + ReadWitness.slow := by
  classical
  simp only [returned]
  split_ifs <;> norm_num [ReadWitness.slow]

theorem returned_measurable (different boost : Bool) :
    Measurable (fun p : ℝ × FiniteActionHistory (Fin 5) ↦
      returned different boost p.1 p.2) := by
  have hh : Measurable (fun h : FiniteActionHistory (Fin 5) ↦ (h.val 0).2) :=
    ((measurable_pi_apply 0).comp measurable_subtype_coe).snd
  have hp : Measurable (fun p : ℝ × FiniteActionHistory (Fin 5) ↦ (p.2.val 0).2) :=
    hh.comp measurable_snd
  apply measurable_pi_iff.mpr
  intro i
  exact ((measurable_pi_apply i).comp
    ((input_measurable different boost).comp measurable_fst)).add
      (Measurable.ite (hp (measurableSet_singleton (Sum.inr ())))
        measurable_const measurable_const)

theorem returned_uniform (different boost : Bool) (t : ℝ)
    (h : FiniteActionHistory (Fin 5)) (i : Fin 5) :
    0 ≤ returned different boost t h i ∧ returned different boost t h i ≤ 2001 := by
  have hi := input_bounds different boost t i
  have hh := returned_bounds different boost t h i
  norm_num [ReadWitness.slow] at hh
  constructor <;> linarith

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Noise → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

def world (different boost : Bool) : PrimitiveWorld μ ℱ (fun _ : Unit ↦ mind.sensed) where
  emit t h _ _ := returned different boost t (h ())
  joint := by
    apply Measurable.of_eval
    intro a
    exact (returned_measurable different boost).comp
      ((measurable_coe_nnreal_real.comp measurable_fst).prodMk
        (actionPast_measurable.comp ((measurable_coe_nnreal_real.comp measurable_fst).prodMk
          (measurable_subtype_coe.comp ((measurable_pi_apply ()).comp
            (measurable_fst.comp measurable_snd))))))
  progressive := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    apply Measurable.of_eval
    intro a
    exact (returned_measurable different boost).comp
      ((measurable_coe_nnreal_real.comp
        (measurable_subtype_coe.comp measurable_fst)).prodMk
        (actionPast_measurable.comp ((measurable_coe_nnreal_real.comp
          (measurable_subtype_coe.comp measurable_fst)).prodMk
          (measurable_subtype_coe.comp ((measurable_pi_apply ()).comp
            (measurable_fst.comp measurable_snd))))))
  common_bound := .of_forall fun ω h H ↦ ⟨2001,by norm_num,fun t ht ↦ by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2001)).mpr
    intro a
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2001)).mpr
    intro i
    change ‖returned different boost t (actionPast t (h ()).val) i‖ ≤ 2001
    rw [Real.norm_eq_abs,abs_of_nonneg (returned_uniform different boost t _ i).1]
    exact (returned_uniform different boost t _ i).2⟩
  nonnegative := fun t h _ _ i ↦
    (returned_uniform different boost t (actionPast t (h ()).val) i).1
  off_sensed := by
    intro _ _ _ _ i hi
    exact False.elim (hi (by change i ∈ Finset.univ; exact Finset.mem_univ i))

def primitive (different boost : Bool) :
    PrimitiveGroup μ ℱ Unit (fun _ ↦ 5) (fun _ ↦ 2) (fun _ ↦ Unit) (fun _ ↦ Unit) Noise where
  member _ := mind
  admission _ := hsAdmissionOfConstant admitted
    {matrix := mind.amplitude (0,0,0),constant := fun _ ↦ rfl}
  start _ _ := start
  start_measurable _ := stronglyMeasurable_const
  start_physical _ := .of_forall fun _ ↦ start_physical
  release _ _ c := if c then 0 else 11 / 5
  release_measurable _ := measurable_const
  pulseRemaining _ _ _ := 0
  pulse_measurable _ := measurable_const
  world := world different boost

abbrev Native (different boost : Bool) (hB : BrownianFiltration μ ℱ B) :=
  (primitive different boost).NativeContinuation hB

variable {different boost : Bool} {r : Native different boost hB} (L : r.Regulator)

abbrev actual := L.observed

variable [ℱ.IsRightContinuous]

def complete := PreparedNative.complete L ⌈‖start‖⌉₊ 2001 (fun _ ↦ rfl) (fun t ω ↦ by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2001)).mpr
  intro i
  change ‖returned different boost t
    (actionPast t (r.records ⌈t⌉₊ ω () false).val) i‖ ≤ 2001
  rw [Real.norm_eq_abs,abs_of_nonneg (returned_uniform different boost _ _ i).1]
  exact (returned_uniform different boost _ _ i).2)

omit [ℱ.IsRightContinuous] in
theorem floor : CountableContinuationRepair.OrdinaryFloor (complete L) () where
  activity _ := rfl
  other c hc := by
    change (if mindFloor c then some 0 else none) = none
    rw [hc]
    rfl
  upper _ := rfl

end
end MindFormal.A617Judgment.Sequential
