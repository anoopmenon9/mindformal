import MindFormal.Tools.A695LogicPaper.FadingDisplay

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.Natural
noncomputable section
open Set
open scoped BigOperators

def recoveryTime (H : ℝ) (r : Fin 2) : ℝ := if r.val=0 then H-1/2 else H

def recoveryComp (H t : ℝ) : ℝ := Real.exp (-10*max (t-(H-1/2)) 0)

def recoveryLevel (r : Fin 2) : ℝ := if r.val=0 then 1 else Real.exp (-5)

def recoveryDose (H t : ℝ) : Port → ℝ := ![1,recoveryComp H t,0,0]

def recoveryTarget (r : Fin 2) : Port → ℝ := ![1,recoveryLevel r,0,0]

theorem recovery_comp_bounds (H t : ℝ) : 0 < recoveryComp H t ∧ recoveryComp H t ≤ 1 := by
  refine ⟨Real.exp_pos _,?_⟩
  exact Real.exp_le_one_iff.mpr (by nlinarith [le_max_right (t-(H-1/2)) (0:ℝ)])

theorem recovery_level_bounds (r : Fin 2) : 0 < recoveryLevel r ∧ recoveryLevel r ≤ 1 := by
  fin_cases r
  · norm_num [recoveryLevel]
  · change 0 < Real.exp (-5:ℝ) ∧ Real.exp (-5:ℝ) ≤ 1
    exact ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (by norm_num)⟩

theorem recovery_measurable (H : ℝ) (i : Port) :
    Measurable (fun t ↦ recoveryDose H t i) := by
  fin_cases i <;> dsimp [recoveryDose,recoveryComp]
  all_goals fun_prop

theorem recovery_bounds (H t : ℝ) (i : Port) :
    0 ≤ recoveryDose H t i ∧ recoveryDose H t i ≤ 1 := by
  have hh := recovery_comp_bounds H t
  fin_cases i <;> norm_num [recoveryDose]
  exact ⟨hh.1.le,hh.2⟩

theorem recovery_target_bounds (r : Fin 2) :
    (∀ i,0 ≤ recoveryTarget r i) ∧ ∑ i,recoveryTarget r i ≤ 2 := by
  have hh := recovery_level_bounds r
  constructor
  · intro i
    fin_cases i <;> simp [recoveryTarget,hh.1.le]
  · norm_num [recoveryTarget,Fin.sum_univ_succ]
    linarith [hh.2]

theorem exp_neg_five : Real.exp (-5:ℝ) < 1/8 := by
  have hh := Real.add_one_le_exp (5/2:ℝ)
  have he : Real.exp (5:ℝ)=(Real.exp (5/2:ℝ))^2 := by
    rw [pow_two,← Real.exp_add]
    norm_num
  have hbig : 8 < Real.exp (5:ℝ) := by nlinarith [Real.exp_pos (5/2:ℝ)]
  rw [Real.exp_neg]
  exact (inv_lt_iff_one_lt_mul₀ (Real.exp_pos (5:ℝ))).mpr (by nlinarith)

/-- A sustained cue remains present while the unrelated competitor fades.
Both read windows pay the complete primitive input variation. -/
theorem recovery_settling (H : ℝ) (r : Fin 2) {t : ℝ}
    (ht : t ∈ Icc (recoveryTime H r-readWindow) (recoveryTime H r)) (i : Port) :
    |recoveryDose H t i-recoveryTarget r i| ≤ 3/10^28 := by
  have hc : |recoveryComp H t-recoveryLevel r| ≤ 1/10^28 := by
    fin_cases r
    · change |recoveryComp H t-1| ≤ 1/10^28
      change t ∈ Icc (H-1/2-readWindow) (H-1/2) at ht
      have hh : t-(H-1/2) ≤ 0 := by linarith [ht.2]
      norm_num [recoveryComp,max_eq_right hh]
    · change |recoveryComp H t-Real.exp (-5)| ≤ 1/10^28
      change t ∈ Icc (H-readWindow) H at ht
      have hlow : 0 ≤ t-(H-1/2) := by
        have hw : readWindow < 1/2 := by norm_num [readWindow]
        linarith [ht.1]
      have htop : t ≤ H := ht.2
      have hwindow : H-t ≤ readWindow := by linarith [ht.1]
      have he0 : 0 ≤ Real.exp (10*(H-t))-1 := by
        have hh : 1 ≤ Real.exp (10*(H-t)) := Real.one_le_exp_iff.mpr (by linarith)
        linarith
      have he1 : Real.exp (10*(H-t))-1 ≤ 1/10^28 := by
        have hh := Real.exp_le_exp.mpr (show 10*(H-t) ≤ 10*readWindow by linarith)
        linarith [exp_window]
      have hl0 := (recovery_level_bounds 1).1
      have hl1 := (recovery_level_bounds 1).2
      change 0 < Real.exp (-5:ℝ) at hl0
      change Real.exp (-5:ℝ) ≤ 1 at hl1
      have hid : recoveryComp H t-Real.exp (-5)=
          Real.exp (-5)*(Real.exp (10*(H-t))-1) := by
        unfold recoveryComp
        rw [max_eq_left hlow]
        rw [show -10*(t-(H-1/2))=(-5)+10*(H-t) by ring,Real.exp_add]
        ring
      rw [hid,abs_of_nonneg (mul_nonneg hl0.le he0)]
      exact (mul_le_mul_of_nonneg_right hl1 he0).trans (by simpa using he1)
  fin_cases i <;> simp [recoveryDose,recoveryTarget] <;> linarith

end
end MindFormal.A695LogicPaper.Natural
