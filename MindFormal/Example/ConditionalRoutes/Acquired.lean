import MindFormal.Example.PageRole
import MindFormal.Example.ConditionalRoutes.Language
import MindFormal.Equations.FinitePulses
import MindFormal.Run.ConditionalRoutes.World

set_option linter.style.header false
set_option linter.style.longLine false

/-! An ordinary member of the admitted page family. The acquisition comparison
uses the actual moving gain, not a zero-innovation full-state reference. -/
namespace MindFormal.ConditionalRoutes.Acquired
noncomputable section
open Set MeasureTheory Page PageFamily
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def parameters : Parameters 11 := {
  PageRole.parameters (Equiv.refl _) with
  a := 1/100000000000000000000
  s := 1/10000000000000000000000
  action := 1/100000000000
  pause := fun _ ↦ 1/10000000
  outputs := fun i ↦ decide (i = endorse ∨ i = decline)
  a_pos := by norm_num
  s_pos := by norm_num
  action_nonneg := by norm_num
  pause_pos := fun _ ↦ by norm_num }

def ready : ℝ≥0 := 7/5
def blank : ℝ≥0 := 13/10
def queryLength : ℝ≥0 := 1/1000000
def deadline : ℝ≥0 := ready+queryLength
def answerStart : ℝ := ready+queryLength/2
def horizon : ℝ≥0 := 2
def relationCap : ℝ := 4/100000000
def queryCap : ℝ := 5/100000000
def noiseLevel : ℝ := 1/10000000000000000
def acquisitionError : ℝ := 2/10000000000000
def readError : ℝ := 3/10000000000000
def learned : ℝ := 17/10000000000

def prepMask (negative : Bool) : Finset Content :=
  if negative then {endorse,negativeAntecedent,negativeConsequent,negativeWord}
  else {endorse,antecedent,consequent}

def queryMask (task : Bool) : Finset Content :=
  if task then {negativeAntecedent,negativeConsequent,negativeWord,queryCue}
  else {antecedent,consequent,queryCue}

def pulseStart : Fin 4 → ℝ := ![0,1,11/10,6/5]
def pulseEnd : Fin 4 → ℝ := ![1,11/10,6/5,13/10]
def mask (negative : Bool) : Fin 4 → Finset Content :=
  ![prepMask negative,{ifWord},{antecedent},{consequent}]
def vector (negative : Bool) (k : Fin 4) (i : Content) : ℝ :=
  if i ∈ mask negative k then 1 else 0
def cut := pulseCut pulseStart pulseEnd
def inputJump (negative : Bool) := pulseJump (vector negative)
def targetJump (negative : Bool) :=
  pulseJump (fun k ↦ normalizedTarget 1 parameters.activity.g (vector negative k))
def display (negative : Bool) (t : ℝ) : Content → ℝ :=
  stepSignal cut (inputJump negative) t
def target (negative : Bool) (t : ℝ) : Content → ℝ :=
  stepSignal cut (targetJump negative) t
def queryVector (task : Bool) (i : Content) : ℝ := if i ∈ queryMask task then 1 else 0
def presentation (negative task : Bool) (t : ℝ) (i : Content) : ℝ :=
  if t ≤ ready then display negative t i
  else if t ≤ deadline then queryVector task i else 0

theorem pulse_order (k : Fin 4) : pulseStart k ≤ pulseEnd k := by
  fin_cases k <;> norm_num [pulseStart,pulseEnd]

theorem pulse_disjoint : Pairwise fun k l ↦
    Disjoint (Ioc (pulseStart k) (pulseEnd k)) (Ioc (pulseStart l) (pulseEnd l)) := by
  have hordered : ∀ k l : Fin 4, k < l → pulseEnd k ≤ pulseStart l := by
    intro k l
    fin_cases k <;> fin_cases l <;> norm_num [pulseStart,pulseEnd]
  intro k l h
  rcases lt_or_gt_of_ne h with h | h
  · exact Set.disjoint_left.mpr fun t ht hl ↦ (not_lt_of_ge (ht.2.trans (hordered k l h))) hl.1
  · exact Set.disjoint_left.mpr fun t ht hl ↦ (not_lt_of_ge (hl.2.trans (hordered l k h))) ht.1

theorem cut_nonneg (k : Fin 4 × Bool) : 0 ≤ cut k := by
  rcases k with ⟨k,b⟩
  cases b <;> fin_cases k <;> norm_num [cut,pulseCut,pulseStart,pulseEnd]

theorem display_bounds (negative : Bool) (t : ℝ) (i : Content) :
    0 ≤ display negative t i ∧ display negative t i ≤ 1 := by
  apply pulse_bounds pulseStart pulseEnd _ (by norm_num) pulse_order pulse_disjoint
  intro k j
  unfold vector
  split_ifs <;> norm_num

theorem display_model (negative : Bool) (t : ℝ) :
    normalizedTarget parameters.activity.σ parameters.activity.g (display negative t) =
      target negative t :=
  pulse_model pulseStart pulseEnd _ parameters.activity.g_pos.le pulse_order pulse_disjoint t

theorem vector_sum (negative : Bool) (k : Fin 4) :
    (∑ i, vector negative k i) = (mask negative k).card := by
  simp [vector]

theorem vector_target (negative : Bool) (k : Fin 4) (i : Content) :
    normalizedTarget 1 parameters.activity.g (vector negative k) i =
      if i ∈ mask negative k then
        max (1/(1+(mask negative k).card)-parameters.activity.g) 0 else 0 := by
  unfold normalizedTarget pool
  rw [vector_sum]
  by_cases hi : i ∈ mask negative k
  · simp [vector,hi]
  · simp [vector,hi,parameters.activity.g_pos.le]

theorem variation_bound (negative : Bool) (t : ℝ) :
    jumpVariation cut (targetJump negative) t ≤ 8 := by
  apply (pulse_variation pulseStart pulseEnd _ (by norm_num : (0 : ℝ) ≤ 1) ?_ t).trans
    (by norm_num)
  intro k
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
  intro i
  have h := normalizedTarget_bounds 1 parameters.activity.g (vector negative k) i
    (by norm_num) parameters.activity.g_pos parameters.activity.g_lt_one
    (fun j ↦ by unfold vector; split_ifs <;> norm_num)
  rw [Real.norm_eq_abs,abs_of_nonneg h.1]
  linarith [parameters.activity.g_pos]

theorem display_blank (negative : Bool) {t : ℝ} (ht : (blank : ℝ) < t) :
    display negative t = 0 := by
  apply pulse_zero pulseStart pulseEnd _ pulse_order
  intro k hk
  have he : pulseEnd k ≤ (blank : ℝ) := by fin_cases k <;> norm_num [pulseEnd,blank]
  linarith [hk.2]

theorem presentation_measurable (negative task : Bool) : Measurable (presentation negative task) := by
  apply Measurable.of_eval
  intro i
  have hm : Measurable fun t ↦ display negative t i := by
    unfold display stepSignal stepJump
    apply Finset.measurable_sum
    intro k _
    exact measurable_const.ite (measurableSet_lt measurable_const measurable_id) measurable_const
  exact hm.ite (measurableSet_le measurable_id measurable_const)
    (measurable_const.ite (measurableSet_le measurable_id measurable_const) measurable_const)

theorem presentation_bounds (negative task : Bool) (t : ℝ) (i : Content) :
    0 ≤ presentation negative task t i ∧ presentation negative task t i ≤ 1 := by
  unfold presentation queryVector
  split_ifs <;> first | exact display_bounds negative t i | norm_num

def world {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω (Coord 11))
    (negative task : Bool) : ConstructedWorld (mind parameters) B :=
  ConditionalRoutes.world (mind parameters) B rfl (presentation negative task)
    (presentation_measurable negative task) answerStart deadline (parameters.a/3) 1
    endorse decline feedback (by exact div_nonneg parameters.a_pos.le (by norm_num))
    (by norm_num) (presentation_bounds negative task)

theorem world_read {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω (Coord 11))
    (negative task : Bool) (t : ℝ) (hist : FiniteActionHistory Content) (ω : Ω) :
    strictPastInput (world B negative task).world t hist ω =
      received (presentation negative task) answerStart deadline (parameters.a/3)
        endorse decline feedback (t,actionPast t hist) := rfl

theorem world_acquisition {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω (Coord 11))
    (negative task : Bool) {t : ℝ} (ht : t ≤ ready)
    (hist : FiniteActionHistory Content) (ω : Ω) (i : Content) :
    0 ≤ strictPastInput (world B negative task).world t hist ω i-display negative t i ∧
    strictPastInput (world B negative task).world t hist ω i-display negative t i ≤ parameters.a := by
  rw [world_read,received_before_deadline _ _ _ _ _ _ _ t
    (ht.trans (by norm_num [deadline,queryLength]))]
  simp [presentation,ht,parameters.a_pos.le]

theorem query_contents (task : Bool) :
    queryVector task (premise task) = 1 ∧ queryVector task (displayedConclusion task) = 1 ∧
    (task = true → queryVector task negativeWord = 1) ∧
    queryVector task endorse = 0 ∧ queryVector task decline = 0 := by
  cases task <;> norm_num [queryVector,queryMask,premise,displayedConclusion,
    antecedent,consequent,negativeAntecedent,negativeConsequent,negativeWord,queryCue,endorse,decline]

end
end MindFormal.ConditionalRoutes.Acquired
