import MindFormal.Example.Coholding.CH1.Family
import MindFormal.Run.AccessibleOutcome.Control
import MindFormal.Run.RestartedExcursion
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! CH1.14's second deterministic control. Relations and activities are
held by innovation primitives. The two value elements solve the complete
III equation, with rates one and two; no value control is used. -/
namespace MindFormal.CoholdingCH1.Controls
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def count (joint : Bool) : ℝ := if joint then 3 else 1
def rate (b : Fin 2) : ℝ := if b = 0 then 1 else 2
def delivery (joint : Bool) (b : Fin 2) : ℝ :=
  if joint then (if b = 0 then 2 else 5) else (if b = 0 then 1 else 2)

def learned (joint : Bool) (b : Fin 2) (t : ℝ) : ℝ :=
  10*delivery joint b*(epsilon:ℝ)/count joint *
    (1-Real.exp (-(count joint*rate b/100)*t))

def state (joint : Bool) (t : ℝ) : State := fun c ↦
  match c with
  | .inr (.inr (.inl (i,b,_))) => if joint = true ∨ i = 0 then learned joint b t else 0
  | _ => (start joint epsilon).val c

theorem initial (joint : Bool) : state joint 0 = (start joint epsilon).val := by
  funext c
  rcases c with ij | (i | (⟨i,b,a⟩ | il)) <;>
    simp [state,learned,start,initialQ]

theorem physical (joint : Bool) (t : ℝ) : PhysicalMindState (state joint t) := by
  exact (start joint epsilon).property

theorem smooth (joint : Bool) (c : Coord) : ContDiff ℝ 1 (fun t ↦ state joint t c) := by
  rcases c with ij | (i | (⟨i,b,a⟩ | il))
  all_goals simp only [state]
  all_goals first | exact contDiff_const | skip
  split_ifs
  · unfold learned
    fun_prop
  · exact contDiff_const

theorem ac (joint : Bool) (c : Coord) :
    AbsolutelyContinuousOnInterval (fun t ↦ state joint t c) 0 (finiteHorizon:ℝ) :=
  (smooth joint c).contDiffOn.absolutelyContinuousOnInterval

def path (joint : Bool) : C(HorizonTime (finiteHorizon:ℝ),State) :=
  AccessibleOutcome.proposedPath (state joint) (ac joint)

theorem learned_derivative (joint : Bool) (b : Fin 2) (t : ℝ) :
    HasDerivAt (learned joint b)
      (10*delivery joint b*(epsilon:ℝ)/count joint *
        (count joint*rate b/100)*Real.exp (-(count joint*rate b/100)*t)) t := by
  have h := (((hasDerivAt_id t).const_mul (-(count joint*rate b/100))).exp).const_sub 1
  unfold learned
  convert h.const_mul (10*delivery joint b*(epsilon:ℝ)/count joint) using 1 <;>
    simp only [id_eq]
  ring

/-- Both III equations hold exactly on the constructed path. The gain,
both relation writers and activity dynamics are still in the complete drift. -/
theorem value_equation (joint : Bool) (i : Fin 3) (b : Fin 2) (t : ℝ) :
    deriv (fun s ↦ state joint s (.inr (.inr (.inl (i,b,()))))) t =
      explicitDrift epsilon (rightInput joint epsilon) holdingFocus (state joint t)
        (.inr (.inr (.inl (i,b,())))) := by
  have hv : deriv (fun s ↦ state joint s (.inr (.inr (.inl (i,b,()))))) t =
      if joint = true ∨ i = 0 then
        10*delivery joint b*(epsilon:ℝ)/count joint *
          (count joint*rate b/100)*Real.exp (-(count joint*rate b/100)*t) else 0 := by
    by_cases hi : joint = true ∨ i = 0
    · simpa only [state,ite_eq_left hi] using (learned_derivative joint b t).deriv
    · simp only [state,ite_eq_right hi,deriv_const]
  rw [hv]
  cases joint <;> fin_cases i <;> fin_cases b <;>
    norm_num [state,explicitDrift,explicitResidual,mindValue,mindActivity,mindTrace,
      start,initialQ,rightInput,Fin.sum_univ_succ,learned,count,rate,delivery] <;> ring

theorem trace_equation (joint : Bool) (i : Fin 3) (t : ℝ) :
    deriv (fun s ↦ state joint s (.inr (.inr (.inr (i,()))))) t =
      explicitDrift epsilon (rightInput joint epsilon) holdingFocus (state joint t)
        (.inr (.inr (.inr (i,())))) := by
  simp [state,explicitDrift,mindActivity,mindTrace,start,initialQ]

theorem relations_zero (joint : Bool) (t : ℝ) (i : Fin 3) (hi : i = 0 ∨ i = 1)
    (j : Fin 3) : mindRelation (state joint t) i j = 0 := by
  rcases hi with rfl | rfl <;> simp [state,mindRelation,start,initialQ]

theorem activities (joint : Bool) (t : ℝ) (i : Fin 3) :
    mindActivity (state joint t) i = if joint = true ∨ i = 0 then 1/10 else 0 := by
  simp [state,mindActivity,start,initialQ]
  split_ifs <;> norm_num

theorem learned_bounds (joint : Bool) (b : Fin 2) (t : HorizonTime (finiteHorizon:ℝ)) :
    0 ≤ learned joint b t ∧ learned joint b t ≤ 100*(epsilon:ℝ)^2 := by
  have hn : 0 < count joint := by cases joint <;> norm_num [count]
  have hr : 0 < rate b ∧ rate b ≤ 2 := by fin_cases b <;> norm_num [rate]
  have hd : 0 < delivery joint b ∧ delivery joint b ≤ 5 := by
    cases joint <;> fin_cases b <;> norm_num [delivery]
  have he : (0:ℝ) < epsilon := by norm_num [epsilon]
  have hrp := hr.1
  have hdp := hd.1
  have ht0 : 0 ≤ (t:ℝ) := t.property.1
  have ha : 0 ≤ count joint*rate b/100*(t:ℝ) := by positivity
  have hx : 0 ≤ 1-Real.exp (-(count joint*rate b/100)*t) := by
    have hh := Real.exp_le_one_iff.mpr (show -(count joint*rate b/100)*(t:ℝ) ≤ 0 by nlinarith)
    linarith
  have hy : 1-Real.exp (-(count joint*rate b/100)*t) ≤ count joint*rate b/100*(t:ℝ) := by
    have hh := Real.add_one_le_exp (-(count joint*rate b/100)*(t:ℝ))
    linarith
  constructor
  · change 0 ≤ 10*delivery joint b*(epsilon:ℝ)/count joint * _
    exact mul_nonneg (by positivity) hx
  · calc
      _ ≤ 10*delivery joint b*(epsilon:ℝ)/count joint *
          (count joint*rate b/100*(t:ℝ)) := mul_le_mul_of_nonneg_left hy (by positivity)
      _ = delivery joint b*rate b*(epsilon:ℝ)*(t:ℝ)/10 := by field_simp; ring
      _ ≤ 100*(epsilon:ℝ)^2 := by
        have hm := mul_le_mul hd.2 hr.2 hr.1.le (by norm_num : (0:ℝ) ≤ 5)
        have ht : (t:ℝ) ≤ 40*(epsilon:ℝ) := t.property.2
        nlinarith [mul_le_mul_of_nonneg_right hm (mul_nonneg he.le t.property.1)]

theorem norm_bound (joint : Bool) (t : HorizonTime (finiteHorizon:ℝ)) :
    ‖path joint t‖ ≤ 1/5 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/5)).mpr
  intro c
  rw [Real.norm_eq_abs]
  change |state joint (t:ℝ) c| ≤ 1/5
  rcases c with ⟨i,j⟩ | (i | (⟨i,b,a⟩ | ⟨i,l⟩))
  · fin_cases i <;> fin_cases j <;> norm_num [state,start,initialQ,epsilon]
  · simp only [state,start,initialQ]
    split_ifs <;> norm_num
  · simp only [state]
    split_ifs
    · rw [abs_of_nonneg (learned_bounds joint b t).1]
      exact (learned_bounds joint b t).2.trans (by norm_num [epsilon])
    · norm_num
  · simp only [state,start,initialQ]
    split_ifs <;> norm_num

end
end MindFormal.CoholdingCH1.Controls
