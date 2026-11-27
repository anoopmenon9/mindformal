import MindFormal.Equations.RationalMind
import MindFormal.Run.HomogeneousActWorld
import MindFormal.Run.A617Judgment.PreparedNative
import MindFormal.Run.A595Finite.Template
import MindFormal.Run.A674GeneralNoise.Contract
import MindFormal.Run.A674GeneralNoise.Comparison
import MindFormal.Run.A674GeneralNoise.Recognition
import MindFormal.Run.A674GeneralNoise.Enclosure

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Primitive data for three continuing practice tasks. Each act is a
one-mark circuit; its actual strict past changes the next sensed input.
Mode 0 has an adverse learned value, mode 1 has a competing pool, and mode
2 is limited by its native refractory clock. No writer is frozen. -/
namespace MindFormal.A678PracticeCounters
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal BigOperators

def small : ℚ := 1 / 1000000000000
def gainSize : ℚ := 1 / 1000000
def base (k : Fin 3) (i : Fin 2) : ℚ :=
  if i = 0 then 1 / 10 else if k = 0 then 100 else if k = 1 then 10 else 1
def initialActivity (k : Fin 3) (i : Fin 2) : ℚ :=
  if i = 0 then (if k = 1 then 1 / 4 else 1) else 1 / 10
def initialValue (k : Fin 3) (i : Fin 2) : ℚ :=
  if k = 0 ∧ i = 1 then 10 else 0

def data (k : Fin 3) : RationalMind 2 1 Unit Unit Unit where
  horizons := [()]
  rates := [()]
  ν := if k = 1 then 1 / 10 else 1 / 1000000
  σ := 1
  g := 1 / 1000
  β := 1 / 2
  η _ := if k = 0 then 1 / 100 else small
  τ _ := 1
  rate _ := 1
  driveInput := 1
  driveFocus := small
  residue _ := 0
  presence _ := 1
  delivery _ i := if i = 1 then 1 else 0
  response _ _ := 1
  gainFloor := gainSize
  gainWeight _ _ := gainSize * small
  gainCap := 1
  sensed := Finset.univ
  primary := Finset.univ
  attentionActivity := 1
  attentionValue _ _ := 0
  outputActivity := 1
  outputValue _ _ := if k = 0 then -1 else 0
  outputs i := if k = 2 then i == 0 else true
  awarenessBar := 0
  attentionBar := 1 / 2
  actionBar := if k = 0 then -3 / 10 else if k = 1 then 3 / 20 else -2
  pause _ := 1
  loading c _ := match c with
    | .inr (.inr (.inr _)) => 0
    | _ => 1
  start c := match c with
    | .inl _ => 0
    | .inr (.inl i) => initialActivity k i
    | .inr (.inr (.inl (i,_,_))) => initialValue k i
    | .inr (.inr (.inr (i,_))) => initialActivity k i
  schedule := []

theorem admissible (k : Fin 3) : (data k).Admissible := by
  fin_cases k <;> decide +kernel

def mind (k : Fin 3) : EquationInstance 2 1 Unit Unit Unit :=
  (data k).toInstance (admissible k) (1 / 100000000000000000000)

theorem admitted (k : Fin 3) : InstanceAdmission (mind k) :=
  (data k).admission (admissible k) (by norm_num)

def start (k : Fin 3) : MindState (Fin 2) 1 Unit Unit :=
  fun c ↦ ((data k).start c : ℝ)

theorem start_physical (k : Fin 3) : PhysicalMindState (start k) := by
  constructor <;> intros <;>
    dsimp [start,data,mindActivity,mindTrace,initialActivity] <;>
    split_ifs <;> norm_num

def returned (k : Fin 3) (h : FiniteActionHistory (Fin 2)) (i : Fin 2) : ℝ :=
  (base k i : ℝ) + if (h.val 0).2 = Sum.inr () then 0 else (small : ℝ)

theorem returned_measurable (k : Fin 3) : Measurable (returned k) := by
  apply Measurable.of_eval
  intro i
  apply measurable_const.add
  apply Measurable.ite _ measurable_const measurable_const
  exact (((measurable_pi_apply 0).comp measurable_subtype_coe).snd
    (measurableSet_singleton (Sum.inr ())))

theorem returned_bounds (k : Fin 3) (h : FiniteActionHistory (Fin 2)) (i : Fin 2) :
    (base k i : ℝ) ≤ returned k h i ∧ returned k h i ≤ (base k i : ℝ) + small := by
  unfold returned
  split_ifs <;> norm_num [small]

theorem base_bounds (k : Fin 3) (i : Fin 2) : 0 ≤ base k i ∧ base k i ≤ 100 := by
  fin_cases k <;> fin_cases i <;> norm_num [base]

theorem returned_global (k : Fin 3) (h : FiniteActionHistory (Fin 2)) (i : Fin 2) :
    0 ≤ returned k h i ∧ returned k h i ≤ 101 := by
  have hb := base_bounds k i
  have hr := returned_bounds k h i
  have hb0 : (0 : ℝ) ≤ base k i := by exact_mod_cast hb.1
  have hb1 : (base k i : ℝ) ≤ 100 := by exact_mod_cast hb.2
  norm_num [small] at hr
  constructor <;> linarith

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Unit → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

def world (k : Fin 3) : PrimitiveWorld μ ℱ (fun _ : Unit ↦ (mind k).sensed) where
  emit _ h _ _ := returned k (h ())
  joint := by
    apply Measurable.of_eval
    intro a
    exact ((returned_measurable k).comp actionPast_measurable).comp
      ((measurable_coe_nnreal_real.comp measurable_fst).prodMk
        (measurable_subtype_coe.comp ((measurable_pi_apply ()).comp
          (measurable_fst.comp measurable_snd))))
  progressive := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    apply Measurable.of_eval
    intro a
    exact ((returned_measurable k).comp actionPast_measurable).comp
      ((measurable_coe_nnreal_real.comp
        (measurable_subtype_coe.comp measurable_fst)).prodMk
        (measurable_subtype_coe.comp ((measurable_pi_apply ()).comp
          (measurable_fst.comp measurable_snd))))
  common_bound := .of_forall fun _ _ _ ↦ ⟨101,by norm_num,fun _ _ ↦ by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 101)).mpr
    intro a
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 101)).mpr
    intro i
    rw [Real.norm_eq_abs,abs_of_nonneg (returned_global k _ i).1]
    exact (returned_global k _ i).2⟩
  nonnegative := fun _ _ _ _ i ↦ (returned_global k _ i).1
  off_sensed := by
    intro _ _ _ _ i hi
    exact False.elim (hi (Finset.mem_univ i))

def primitive (k : Fin 3) : PrimitiveGroup μ ℱ Unit (fun _ ↦ 2) (fun _ ↦ 1)
    (fun _ ↦ Unit) (fun _ ↦ Unit) Unit where
  member _ := mind k
  admission _ := hsAdmissionOfConstant (admitted k)
    {matrix := (mind k).amplitude (0,0,0),constant := fun _ ↦ rfl}
  start _ _ := start k
  start_measurable _ := stronglyMeasurable_const
  start_physical _ := .of_forall fun _ ↦ start_physical k
  release _ _ _ := 0
  release_measurable _ := measurable_const
  pulseRemaining _ _ _ := 0
  pulse_measurable _ := measurable_const
  world := world k

abbrev Native (k : Fin 3) (hB : BrownianFiltration μ ℱ B) :=
  (primitive k).NativeContinuation hB

variable {k : Fin 3} {r : Native k hB} (L : r.Regulator)
variable [ℱ.IsRightContinuous]

def complete := A617Judgment.PreparedNative.complete L ⌈‖start k‖⌉₊ 101
  (fun _ ↦ rfl) (fun _ _ ↦ by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 101)).mpr
    intro i
    change ‖returned k _ i‖ ≤ 101
    rw [Real.norm_eq_abs,abs_of_nonneg (returned_global k _ i).1]
    exact (returned_global k _ i).2)

omit [ℱ.IsRightContinuous] in
theorem floor : CountableContinuationRepair.OrdinaryFloor (complete L) () where
  activity _ := rfl
  other c hc := by
    change (if mindFloor c then some 0 else none) = none
    rw [hc]
    rfl
  upper _ := rfl

end
end MindFormal.A678PracticeCounters
