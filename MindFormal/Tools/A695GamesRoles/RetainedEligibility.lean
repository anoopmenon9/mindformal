import MindFormal.Tools.A695GamesRoles.FourComparison

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695GamesRoles.RetainedEligibility
noncomputable section
open Set MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- A retained eligibility preparation, not a frozen native trace. The
native comparison must pay its positive trace rate and all other rows.
The resistant port retains value four; only the yielding port is eligible
in this reference. Both own-action receipts enter the training force. -/
def eligibility : Fin 7 → ℝ := ![1/6,0,0,0,0,0,0]

def trainingReward (focal : Bool) : ℝ := if focal then 1 else 1/2

def value (focal : Bool) (initial rate t : ℝ) : Fin 7 → Fin 2 → ℝ :=
  fun i b ↦ if b=0 then
    (if i=0 then 6*trainingReward focal+
      (initial-6*trainingReward focal)*Real.exp (-rate*t)
     else if i=1 then 4 else 0) else 0

def retainedValue (initial : ℝ) : Fin 7 → Fin 2 → ℝ :=
  fun i b ↦ if b=0 then (if i=0 then initial else if i=1 then 4 else 0) else 0

theorem value_zero (focal : Bool) (initial rate : ℝ) :
    value focal initial rate 0 = retainedValue initial := by
  funext i b
  simp only [value,retainedValue,mul_zero,Real.exp_zero,mul_one]
  split_ifs <;> ring

theorem value_projection (focal : Bool) (initial rate t : ℝ) (b : Fin 2) :
    (∑ i, eligibility i*value focal initial rate t i b) =
      value focal initial rate t 0 b/6 := by
  norm_num [eligibility,Fin.sum_univ_succ]
  ring

/-- All entries solve the complete III comparison, including the second
value kind at twice the strictly positive benefit rate. The zero rate in
the trace equation belongs only to this retained-eligibility reference. -/
theorem value_III (focal : Bool) (initial rate t : ℝ) (i : Fin 7) (b : Fin 2) :
    HasDerivAt (fun s ↦ value focal initial rate s i b)
      ((if b=0 then 36*rate else 72*rate)*eligibility i*
        ((if b=0 then trainingReward focal else 0)-
          ∑ j, eligibility j*value focal initial rate t j b)) t := by
  rw [value_projection]
  by_cases hb : b=0
  · subst b
    fin_cases i
    · have h := (((hasDerivAt_id t).const_mul (-rate)).exp.const_mul
        (initial-6*trainingReward focal)).const_add (6*trainingReward focal)
      convert h using 1
      · funext s
        simp [value]
      · simp [value,eligibility]
        ring
    · convert hasDerivAt_const t (4:ℝ) using 1 <;> norm_num [value,eligibility]
    all_goals
      convert hasDerivAt_const t (0:ℝ) using 1 <;> norm_num [value,eligibility]
  · have hz : ∀ s i, value focal initial rate s i b=0 := by
      intros
      simp [value,hb]
    simp only [hz,hb,ite_false]
    convert hasDerivAt_const t (0:ℝ) using 1
    simp [eligibility]

theorem value_half {rate : ℝ} (hr : 0 < rate) (focal : Bool) (initial : ℝ) :
    value focal initial rate (Real.log 2/rate) 0 0 =
      initial/2+3*trainingReward focal := by
  have he : -rate*(Real.log 2/rate) = -Real.log 2 := by
    field_simp [hr.ne']
  rw [value,ite_eq_left rfl,ite_eq_left rfl,he,Real.exp_neg,
    Real.exp_log (by norm_num : (0:ℝ)<2)]
  ring

theorem contrast_half {rate : ℝ} (hr : 0 < rate) (focal : Bool) (initial : ℝ) :
    value focal initial rate (Real.log 2/rate) 0 0-
        value focal initial rate (Real.log 2/rate) 1 0 =
      (initial-4)/2+(if focal then (2:ℝ) else -1)/2 := by
  rw [value_half hr]
  cases focal <;> norm_num [value,trainingReward] <;> ring

theorem retained_preparation :
    retainedValue 3 0 0-retainedValue 3 1 0 = -1 ∧
      (∀ i,0 ≤ eligibility i) ∧
      (∀ i,eligibility i ≤ 1/6) := by
  refine ⟨by norm_num [retainedValue],?_,?_⟩ <;>
    intro i <;> fin_cases i <;> norm_num [eligibility]

end
end MindFormal.A695GamesRoles.RetainedEligibility
