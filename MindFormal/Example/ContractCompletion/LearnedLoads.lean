import MindFormal.Example.ContractCompletion.LearnedStates

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.ContractCompletion
noncomputable section
open Set MeasureTheory ContractPresentation
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]

def column (negative : Bool) (i : Fin 12) : ℝ :=
  if i=0 then (if negative then -1 else 1) else if negative ∧ i=3 then 3 else 0

theorem learned_column (negative : Bool) (z : ℝ) (hz : 0 ≤ z) (i : Fin 12) :
    mindRelation (learnedStart negative z hz).val i 2 = column negative i ∧
    (∑ j, mindRelation (learnedStart negative z hz).val i j*
      mindActivity (learnedStart negative z hz).val j) = column negative i*z := by
  constructor
  · rfl
  · rw [Finset.sum_eq_single (2:Fin 12)]
    · simp [mindRelation,mindActivity,learnedStart,column]
    · intro j _ hj
      simp [mindRelation,learnedStart,hj]
    · simp

def openingSupport (ε : ℝ) (negative : Bool) (z : ℝ) (i : Fin 12) : ℝ :=
  if i=0 then 1+53*ε/60+(if negative then -z else z) else
    if i=1 then 2-ε/5 else if negative ∧ i=3 then 1/4+3*z else 1/4

/-- Exact transformed supports of every content, rather than a selected
column's raw sum. All positive-part branches are checked below. -/
theorem learned_support (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1/10)
    (negative : Bool) (z : ℝ) (hz : 0 ≤ z) (hzsmall : z ≤ 1/10)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω)
    (hu : ((learnedExperiment ε hε negative z hz G hG).supportHistory ω).input 0 =
      presentation false true none) (i : Fin 12) :
    ((learnedExperiment ε hε negative z hz G hG).supportHistory ω).J 0 i =
      openingSupport ε negative z i := by
  let R := (learnedExperiment ε hε negative z hz G hG).supportHistory ω
  change assembledInputs (mind ε).drift (R.input 0) (R.pulse 0) (R.state 0) i = _
  rw [hu,learned_pulse_zero ε hε negative z hz hzsmall,learned_start,input_eq,
    (learned_column negative z hz i).2]
  cases negative <;> fin_cases i <;>
    norm_num [PageFamily.drive,Saturation.magnitude,Saturation.ratio,
      presentation,favored,opposed,mindValue,mindTrace,learnedStart,column,
      openingSupport,Fin.sum_univ_succ]
  all_goals first | linarith | (rw [max_eq_left (by linarith)]; ring)

theorem opening_pool (ε : ℝ) (negative : Bool) (z : ℝ) :
    pool (1/2) (openingSupport ε negative z) =
      6+41*ε/60+(if negative then 2*z else z) := by
  cases negative <;> norm_num [pool,openingSupport,Fin.sum_univ_succ] <;> ring

theorem learned_pool (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1/10)
    (negative : Bool) (z : ℝ) (hz : 0 ≤ z) (hzsmall : z ≤ 1/10)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω)
    (hu : ((learnedExperiment ε hε negative z hz G hG).supportHistory ω).input 0 =
      presentation false true none) :
    (learnedExperiment ε hε negative z hz G hG).supportPool ω 0 =
      6+41*ε/60+(if negative then 2*z else z) := by
  have hJ := funext (learned_support ε hε hsmall negative z hz hzsmall G hG ω hu)
  change pool (((1/2:ℚ):ℝ)) (((learnedExperiment ε hε negative z hz G hG).supportHistory ω).J 0) = _
  norm_num only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
  rw [hJ,opening_pool]

theorem opening_branches (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1/10)
    (negative : Bool) (z : ℝ) (hz : 0 ≤ z) (hzsmall : z ≤ 1/10)
    (i : Fin 12) (hi : i ∈ ({0,1}:Set (Fin 12))) :
    1/20 ≤ openingSupport ε negative z i/
      (6+41*ε/60+(if negative then 2*z else z)) := by
  have hp : 0 < 6+41*ε/60+(if negative then 2*z else z) := by
    cases negative <;> norm_num <;> linarith
  rw [le_div_iff₀ hp]
  rcases hi with rfl | hi
  · cases negative <;> norm_num [openingSupport] <;> linarith
  · have hi1 : i=1 := hi
    subst i
    cases negative <;> norm_num [openingSupport] <;> linarith

end
end MindFormal.ContractCompletion
