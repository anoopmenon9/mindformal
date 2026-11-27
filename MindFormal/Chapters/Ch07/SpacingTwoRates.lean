import MindFormal.Chapters.Ch07.SpacingPeak
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! SP12's evaluated quadratic root, and its strict global optimality. -/
namespace MindFormal
noncomputable section
open Set
open scoped BigOperators
namespace SpacingTwoRates

def peak (A1 A2 C : ℝ) :=
  3*Real.log ((-2*A2+Real.sqrt (4*A2^2+12*A1*C))/(2*A1))

theorem explicit {A1 A2 C K0 p P : ℝ} (h1 : 0 < A1) (h2 : 0 < A2)
    (interior : A1/3+2*A2/3 < C) :
    let rate : Fin 2 → ℝ := ![1/3,2/3]
    let A : Fin 2 → ℝ := ![A1,A2]
    0 < peak A1 A2 C ∧ SpacingPeak.balance (C+P) P rate A (peak A1 A2 C)=0 ∧
    ∀ x, 0 ≤ x → x ≠ peak A1 A2 C →
      SpacingPeak.score K0 p (C+P) P rate A x <
        SpacingPeak.score K0 p (C+P) P rate A (peak A1 A2 C) := by
  intro rate A
  let disc := 4*A2^2+12*A1*C
  have hC : 0 < C := by linarith
  have hdisc : 0 < disc := by dsimp only [disc]; positivity
  have hs := Real.sq_sqrt hdisc.le
  have hs0 := Real.sqrt_nonneg disc
  have hslarge : 2*A2+2*A1 < Real.sqrt disc := by
    have hgap : (2*A2+2*A1)^2 < disc := by
      dsimp only [disc]
      nlinarith [mul_pos h1 (show 0 < 3*C-A1-2*A2 by linarith)]
    nlinarith
  let q := (-2*A2+Real.sqrt disc)/(2*A1)
  have hq : 1 < q := by
    dsimp only [q]
    apply (lt_div_iff₀ (by positivity : 0 < 2*A1)).mpr
    linarith
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hquadratic : A1*q^2+2*A2*q-3*C=0 := by
    dsimp only [q]
    field_simp
    dsimp only [disc] at hs
    nlinarith
  have he1 : Real.exp (peak A1 A2 C/3)=q := by
    change Real.exp (3*Real.log q/3)=q
    rw [mul_div_cancel_left₀ _ (by norm_num : (3:ℝ) ≠ 0),Real.exp_log hq0]
  have he2 : Real.exp ((2/3:ℝ)*peak A1 A2 C)=q^2 := by
    rw [show (2/3:ℝ)*peak A1 A2 C=peak A1 A2 C/3+peak A1 A2 C/3 by ring,
      Real.exp_add,he1,pow_two]
  have hpeak : 0 < peak A1 A2 C := by
    change 0 < 3*Real.log q
    exact mul_pos (by norm_num) (Real.log_pos hq)
  have hr : SpacingPeak.balance (C+P) P rate A (peak A1 A2 C)=0 := by
    simp only [SpacingPeak.balance,Fin.sum_univ_two,rate,A,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_fin_one]
    norm_num
    rw [he2,show (1/3:ℝ)*peak A1 A2 C=peak A1 A2 C/3 by ring,he1]
    linarith
  refine ⟨hpeak,hr,?_⟩
  exact SpacingPeak.global_peak rate A (by intro l;fin_cases l <;> norm_num [rate])
    (by intro l;fin_cases l <;> simpa [A]) hpeak hr

end SpacingTwoRates
end
end MindFormal
