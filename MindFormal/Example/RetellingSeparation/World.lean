import MindFormal.Example.RetellingSeparation.Admission
import MindFormal.Run.HomogeneousActWorld
set_option linter.style.header false

/-! S4: a bounded physical world. It reads calendar time and its received
strict-past action count. An answer terminates its cue and enables the next
prompt, independently of the answer label. Finite caps cover failures too. -/
namespace MindFormal.RetellingSeparation
noncomputable section
open Set MeasureTheory RetainedClock
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

inductive Use where
  | original
  | replacement
  | none
  | switched
  deriving DecidableEq

instance : Fintype Use := ⟨{.original,.replacement,.none,.switched}, by
  intro i
  cases i <;> simp⟩

def level (high : Bool) : ℝ := if high then 2 else 1

def ordinaryInput (use : Use) (t : ℝ) (i : Contents) : ℝ :=
  match use with
  | .original => if i=original then 5 else 0
  | .replacement => if i=replacement then 5 else 0
  | .none => 0
  | .switched => if t<1 then (if i=original then 5 else 0)
      else if i=replacement then 5 else 0

def questionCue (sourceQuery : Bool) : Contents := if sourceQuery then source else cue

def inputRead (use : Use) (sourceQuery high : Bool)
    (t : ℝ) (h : FiniteActionHistory Contents) (i : Contents) : ℝ :=
  if 0 ≤ t ∧ t ≤ horizon ∧ (t=0 ∨ nextIndex h ≠ 0) then
    (if i=event then 20 else 0) +
    (if i=primary then (level high+t/100)/10^6 else 0) +
    (if t<delay then ordinaryInput use t i else 0) +
    (if delay ≤ t ∧ t<100+questionLength ∧ nextIndex h=1 then
      (if i=questionCue sourceQuery then 10 else 0) else 0) +
    (if 200-questionLength ≤ t ∧ t<200+questionLength ∧ nextIndex h=2 then
      (if i=promptOne then 10 else 0) else 0) +
    (if 300-questionLength ≤ t ∧ t<300+questionLength ∧ nextIndex h=3 then
      (if i=promptTwo then 10 else 0) else 0)
  else 0

theorem ordinaryInput_bounds (use : Use) (t : ℝ) (i : Contents) :
    0 ≤ ordinaryInput use t i ∧ ordinaryInput use t i ≤ 5 := by
  cases use with
  | original => dsimp [ordinaryInput]; split_ifs <;> norm_num
  | replacement => dsimp [ordinaryInput]; split_ifs <;> norm_num
  | none => norm_num [ordinaryInput]
  | switched => dsimp [ordinaryInput]; split_ifs <;> norm_num

theorem ordinaryInput_measurable (use : Use) (i : Contents) :
    Measurable (fun t : ℝ ↦ ordinaryInput use t i) := by
  cases use with
  | original => exact measurable_const
  | replacement => exact measurable_const
  | none => exact measurable_const
  | switched =>
    exact measurable_const.ite (measurableSet_lt measurable_id measurable_const) measurable_const

theorem inputRead_measurable (use : Use) (sourceQuery high : Bool) :
    Measurable (fun p : ℝ × FiniteActionHistory Contents ↦
      inputRead use sourceQuery high p.1 p.2) := by
  have hn : Measurable (fun p : ℝ × FiniteActionHistory Contents ↦ nextIndex p.2) :=
    nextIndex_measurable.comp measurable_snd
  apply Measurable.of_eval
  intro i
  have ho := (ordinaryInput_measurable use i).comp
    (measurable_fst : Measurable (fun p : ℝ × FiniteActionHistory Contents ↦ p.1))
  have ht : Measurable (fun p : ℝ × FiniteActionHistory Contents ↦ p.1) := measurable_fst
  have houter : MeasurableSet {p : ℝ × FiniteActionHistory Contents |
      0 ≤ p.1 ∧ p.1 ≤ horizon ∧ (p.1=0 ∨ nextIndex p.2 ≠ 0)} := by
    exact (measurableSet_le measurable_const ht).inter
      ((measurableSet_le ht measurable_const).inter
        ((measurableSet_eq_fun ht measurable_const).union
          (measurableSet_eq_fun hn measurable_const).compl))
  have hq (a b : ℝ) (k : ℕ) : MeasurableSet
      {p : ℝ × FiniteActionHistory Contents | a ≤ p.1 ∧ p.1 < b ∧ nextIndex p.2=k} :=
    (measurableSet_le measurable_const ht).inter
      ((measurableSet_lt ht measurable_const).inter (measurableSet_eq_fun hn measurable_const))
  have hp : Measurable (fun p : ℝ × FiniteActionHistory Contents ↦
      if i=primary then (level high+p.1/100)/10^6 else (0:ℝ)) := by
    by_cases hi : i=primary
    · simp only [hi, ite_true]
      exact (measurable_const.add (ht.div_const 100)).div_const _
    · simp only [hi, ite_false]
      exact measurable_const
  exact (((((measurable_const.add hp).add
    (ho.ite (measurableSet_lt ht measurable_const) measurable_const)).add
      (measurable_const.ite (hq _ _ _) measurable_const)).add
      (measurable_const.ite (hq _ _ _) measurable_const)).add
      (measurable_const.ite (hq _ _ _) measurable_const)).ite houter measurable_const

theorem inputRead_nonnegative (use : Use) (sourceQuery high : Bool)
    (t : ℝ) (h : FiniteActionHistory Contents) : 0 ≤ inputRead use sourceQuery high t h := by
  intro i
  change 0 ≤ inputRead use sourceQuery high t h i
  by_cases ht : 0 ≤ t ∧ t ≤ horizon ∧ (t=0 ∨ nextIndex h ≠ 0)
  · rw [inputRead, ite_eq_left ht]
    have ho := (ordinaryInput_bounds use t i).1
    have hl : 0 < level high := by cases high <;> norm_num [level]
    have ht0 : 0 ≤ t := ht.1
    positivity
  · simp only [inputRead, ite_eq_right ht, le_refl]

theorem inputRead_bound (use : Use) (sourceQuery high : Bool)
    (t : ℝ) (h : FiniteActionHistory Contents) :
    ‖inputRead use sourceQuery high t h‖ ≤ 60 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 60)).mpr
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg (inputRead_nonnegative use sourceQuery high t h i)]
  by_cases ht : 0 ≤ t ∧ t ≤ horizon ∧ (t=0 ∨ nextIndex h ≠ 0)
  · rw [inputRead, ite_eq_left ht]
    have hl : level high ≤ 2 := by cases high <;> norm_num [level]
    have ht1 : t ≤ 301 := ht.2.1
    have ho := (ordinaryInput_bounds use t i).2
    have he : (if i=event then (20:ℝ) else 0) ≤ 20 := by split_ifs <;> norm_num
    have hp : (if i=primary then (level high+t/100)/10^6 else 0) ≤ 1 := by
      split_ifs <;> linarith
    have hd : (if t<delay then ordinaryInput use t i else 0) ≤ 5 := by
      split_ifs <;> linarith
    have hq : (if delay ≤ t ∧ t<100+questionLength ∧ nextIndex h=1 then
        (if i=questionCue sourceQuery then (10:ℝ) else 0) else 0) ≤ 10 := by
      split_ifs <;> norm_num
    have h1 : (if 200-questionLength ≤ t ∧ t<200+questionLength ∧ nextIndex h=2 then
        (if i=promptOne then (10:ℝ) else 0) else 0) ≤ 10 := by split_ifs <;> norm_num
    have h2 : (if 300-questionLength ≤ t ∧ t<300+questionLength ∧ nextIndex h=3 then
        (if i=promptTwo then (10:ℝ) else 0) else 0) ≤ 10 := by split_ifs <;> norm_num
    linarith
  · simp only [inputRead, ite_eq_right ht]
    norm_num

theorem inputRead_supported (use : Use) (sourceQuery high : Bool)
    (t : ℝ) (h : FiniteActionHistory Contents) (i : Contents)
    (hi : i ∉ (mind 1).sensed) : inputRead use sourceQuery high t h i = 0 := by
  have hval : 11 ≤ i.val := by
    simp only [mind, RationalMind.toInstance, data, Finset.mem_filter,
      Finset.mem_univ, true_and, not_lt] at hi
    exact hi
  have he : i ≠ event := by intro h; subst i; norm_num [event] at hval
  have hp : i ≠ primary := by intro h; subst i; norm_num [primary] at hval
  have hd : i ≠ original := by intro h; subst i; norm_num [original] at hval
  have hb : i ≠ replacement := by intro h; subst i; norm_num [replacement] at hval
  have hc : i ≠ questionCue sourceQuery := by
    intro h
    subst i
    cases sourceQuery <;> norm_num [questionCue, cue, source] at hval
  have hh1 : i ≠ promptOne := by intro h; subst i; norm_num [promptOne] at hval
  have hh2 : i ≠ promptTwo := by intro h; subst i; norm_num [promptTwo] at hval
  cases use <;> simp [inputRead, ordinaryInput, he, hp, hd, hb, hc, hh1, hh2]

variable {Ω : Type*} [MeasurableSpace Ω]

def world (s : ℝ) (G : EquationGround Ω Sources) (use : Use) (sourceQuery high : Bool) :
    ConstructedWorld (mind s) G where
  world := fun t h _ ↦ inputRead use sourceQuery high t h
  causal := {
    joint := ((inputRead_measurable use sourceQuery high).comp
      (measurable_fst.prodMk actionPast_measurable)).comp
        ((measurable_coe_nnreal_real.comp measurable_fst.fst).prodMk
          (measurable_subtype_coe.comp measurable_fst.snd))
    history_progressive := fun _ ↦ ((inputRead_measurable use sourceQuery high).comp
      (measurable_fst.prodMk actionPast_measurable)).comp
        ((measurable_coe_nnreal_real.comp
          (measurable_subtype_coe.comp measurable_fst.fst)).prodMk
          (measurable_subtype_coe.comp measurable_fst.snd))
    common_bound := Filter.Eventually.of_forall fun _ h _ _ _ ↦
      ⟨60, by norm_num, fun t _ ↦ inputRead_bound use sourceQuery high t (actionPast t h)⟩ }
  nonnegative := fun _ h _ t _ ↦ inputRead_nonnegative use sourceQuery high t (actionPast t h)
  off_sensed := fun _ h _ t _ i hi ↦
    inputRead_supported use sourceQuery high t (actionPast t h) i hi

end
end MindFormal.RetellingSeparation
