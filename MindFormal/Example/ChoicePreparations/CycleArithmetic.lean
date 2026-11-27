import MindFormal.Example.ChoicePreparations.CycleLoads

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ChoicePreparations.Cycle
noncomputable section

/-- The upper side of the invariant region points strictly inward. -/
theorem upper_edge {a b A B R : ℝ}
    (ha : 189/1000 ≤ a ∧ a ≤ 19/100) (hb : b ≤ 9/10)
    (hab : a-b ≤ 2/25) (hA0 : 0 ≤ A) (hR : 0 ≤ R)
    (hA : A ≤ max (upperA a b) 0) (hB : lowerB a b ≤ B) :
    max (A/(1+A+B+R)-1/10) 0 ≤ 9/50 := by
  have hAu : upperA a b ≤ 74/125 := by
    unfold upperA activityError
    linarith [le_max_left (b-6/10000000) 0]
  have hAA : A ≤ 74/125 := hA.trans (max_le hAu (by norm_num))
  have hBB : 299/500 ≤ B := by
    unfold lowerB activityError at hB
    linarith
  have hP : 0 < 1+A+B+R := by linarith
  have hf : A/(1+A+B+R) ≤ 7/25 := by
    apply (div_le_iff₀ hP).mpr
    linarith
  apply max_le <;> linarith

/-- The sloping side also points inward. Both target branches are
proved positive here, before their common denominator is cancelled. -/
theorem difference_edge {a b A B R : ℝ}
    (ha : a ≤ 19/100) (hb : 0 ≤ b)
    (hab : 79/1000 ≤ a-b ∧ a-b ≤ 2/25)
    (hR : 0 ≤ R ∧ R ≤ 3/250)
    (hA : lowerA a b ≤ A ∧ A ≤ max (upperA a b) 0)
    (hB : lowerB a b ≤ B ∧ B ≤ max (upperB a b) 0) :
    max (A/(1+A+B+R)-1/10) 0 - max (B/(1+A+B+R)-1/10) 0 ≤ 79/1000 := by
  have hb1 : b ≤ 111/1000 := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hmB : max (b-activityError) 0 ≤ b := max_le (by norm_num [activityError]) hb
  have hmA : max (a-activityError) 0 ≤ a := max_le (by norm_num [activityError]) ha0
  have hAu0 : 0 ≤ upperA a b := by
    unfold upperA activityError at *
    linarith
  have hBu0 : 0 ≤ upperB a b := by
    unfold upperB activityError at *
    linarith
  rw [max_eq_left hAu0] at hA
  rw [max_eq_left hBu0] at hB
  have hAl : 27/50 ≤ A := by unfold lowerA activityError at hA; linarith
  have hBl : 61/100 ≤ B := by unfold lowerB activityError at hB; linarith
  have hAu : A ≤ 41/40 := by
    unfold upperA activityError at hA
    linarith [le_max_right (b-6/10000000) 0]
  have hBu : B ≤ 128/125 := by
    unfold upperB activityError at hB
    linarith [le_max_right (a-6/10000000) 0]
  have hP : 0 < 1+A+B+R := by linarith
  have hAP : 0 ≤ A/(1+A+B+R)-1/10 := by
    have h := (le_div_iff₀ hP).mpr (show (1/10)*(1+A+B+R) ≤ A by linarith)
    linarith
  have hBP : 0 ≤ B/(1+A+B+R)-1/10 := by
    have h := (le_div_iff₀ hP).mpr (show (1/10)*(1+A+B+R) ≤ B by linarith)
    linarith
  have hdiff : A-B ≤ (79/1000)*(1+A+B+R) := by
    dsimp only [upperA, lowerB, activityError] at hA hB
    linarith [le_max_left (b-6/10000000) 0]
  rw [max_eq_left hAP, max_eq_left hBP]
  have h := (div_le_iff₀ hP).mpr hdiff
  calc
    _ = (A-B)/(1+A+B+R) := by ring
    _ ≤ _ := h

/-- Uniform progress of the selected target filter until .265.
The quadratic branch is checked by completing its square; the clipped
branch uses its endpoint minimum. The full unoffered pool R is retained. -/
theorem winner_growth {a b A B R : ℝ}
    (ha : a ≤ 19/100) (hb : 0 ≤ b ∧ b ≤ 53/200)
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hR : 0 ≤ R ∧ R ≤ 3/250)
    (hA : A ≤ max (upperA a b) 0) (hB : lowerB a b ≤ B) :
    b+11/1000 ≤ max (B/(1+A+B+R)-1/10) 0 := by
  let U : ℝ := 128100431/125000000-199*b/50
  let V : ℝ := 77024541/125000000-b/50
  have hAU : A ≤ max U 0 := by
    apply hA.trans
    apply max_le_max_right
    unfold upperA activityError U
    linarith [le_max_left (b-6/10000000) 0]
  have hBV : V ≤ B := by unfold lowerB activityError V at *; linarith
  have hk : 0 ≤ b+111/1000 := by linarith
  have hk1 : 0 ≤ 1-(b+111/1000) := by linarith
  have hpoly : 0 ≤ V-(b+111/1000)*(1+V+max U 0+3/250) := by
    by_cases hU : 0 ≤ U
    · rw [max_eq_left hU]
      dsimp [U,V]
      nlinarith [sq_nonneg (b-69656243/250000000)]
    · rw [max_eq_right (le_of_not_ge hU)]
      dsimp [V]
      nlinarith [sq_nonneg (b-53/200)]
  have h1 := mul_le_mul_of_nonneg_left hAU hk
  have h2 := mul_le_mul_of_nonneg_left hR.2 hk
  have h3 := mul_le_mul_of_nonneg_left hBV hk1
  have hP : 0 < 1+A+B+R := by linarith
  have hf : b+111/1000 ≤ B/(1+A+B+R) := by
    apply (le_div_iff₀ hP).mpr
    nlinarith
  apply le_trans ?_ (le_max_left _ _)
  linarith

/-- Above the selected .265 level, the losing raw support is negative. -/
theorem loser_zero {a b A : ℝ} (ha : a ≤ 19/100) (hb : 53/200 ≤ b)
    (hA0 : 0 ≤ A) (hA : A ≤ max (upperA a b) 0) : A=0 := by
  have hu : upperA a b ≤ 0 := by
    unfold upperA activityError
    linarith [le_max_left (b-6/10000000) 0]
  rw [max_eq_right hu] at hA
  linarith

/-- After the losing activity decays below .01, the winning target is
at least .38, including all remaining pool contributors. -/
theorem late_winner {a b B R : ℝ} (ha : a ≤ 1/100) (hb : b ≤ 901/1000)
    (hB : lowerB a b ≤ B) (hR : 0 ≤ R ∧ R ≤ 3/250) :
    19/50 ≤ max (B/(1+B+R)-1/10) 0 := by
  have hBl : 24/25 ≤ B := by unfold lowerB activityError at hB; linarith
  have hP : 0 < 1+B+R := by linarith
  have hf : 12/25 ≤ B/(1+B+R) := by
    apply (le_div_iff₀ hP).mpr
    linarith
  apply le_trans ?_ (le_max_left _ _)
  linarith

end
end MindFormal.ChoicePreparations.Cycle
