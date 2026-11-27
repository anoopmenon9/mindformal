import MindFormal.Example.A695LearningValue.LargePair

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Large
noncomputable section
open Set MeasureTheory Filter ValueWitnesses.NeutralFocus
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

def tailError (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (t : ℝ) : ℝ :=
  (1/2)*|bankSum eps winner a settledAt-10| * Real.exp (-(t-settledAt)/500000)

def limitBank (eps : ℝ) (winner other : Fin 2) (a : ℝ≥0) (i : Fin 2) : ℝ :=
  if i=winner then 5+contrast eps winner other a settledAt/2
    else 5-contrast eps winner other a settledAt/2

theorem value_error (eps : ℝ) (winner other : Fin 2) (a : ℝ≥0)
    (ha : (a : ℝ) ≤ 1) (hne : other ≠ winner) {t : ℝ} (ht : settledAt ≤ t) (i : Fin 2) :
    |v eps winner a i t-limitBank eps winner other a i| = tailError eps winner a t := by
  have hc := contrast_settled eps winner other a ha ht
  have hb := bankSum_pair eps winner other a hne t
  have hs := bankSum_solution eps winner a ha ht
  have he : v eps winner a i t-limitBank eps winner other a i =
      ((bankSum eps winner a settledAt-10)*Real.exp (-(t-settledAt)/500000))/2 := by
    rcases eq_winner_or_other winner other i hne with hi | hi
    · subst i
      rw [limitBank,ite_eq_left rfl]
      dsimp only [contrast] at hc ⊢
      linarith
    · subst i
      rw [limitBank,ite_eq_right hne]
      dsimp only [contrast] at hc ⊢
      linarith
  rw [he,abs_div,abs_mul,abs_of_pos (Real.exp_pos _)]
  rw [show |(2:ℝ)|=2 by norm_num]
  dsimp only [tailError]
  ring

theorem swapped_sum (eps : ℝ) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1) (hapos : 0 < a)
    {t : ℝ} (ht : 0 ≤ t) : bankSum eps 1 a t = bankSum eps 0 a t := by
  simp only [bankSum,swapped_value eps a ha hapos ht,
    Equiv.swap_apply_left,Equiv.swap_apply_right]
  ring

theorem swapped_tail (eps : ℝ) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1) (hapos : 0 < a) (t : ℝ) :
    tailError eps 1 a t = tailError eps 0 a t := by
  rw [tailError,tailError,swapped_sum eps a ha hapos settledAt_pos.le]

theorem pair_limit_gap (eps : ℝ) (i : Fin 2) :
    |limitBank eps 0 1 Neutral.pairStart i-limitBank eps 1 0 Neutral.pairStart i| =
      largeDelta eps := by
  have he := swapped_contrast eps Neutral.pairStart
    (Neutral.pairStart_bound.trans (by norm_num)) Neutral.pairStart_pos settledAt_pos.le
  have hd := (largeDelta_bounds eps).1
  fin_cases i
  · norm_num only [limitBank,Fin.reduceEq,ite_true,ite_false,he]
    change |5+largeDelta eps/2-(5-largeDelta eps/2)| = largeDelta eps
    rw [show 5+largeDelta eps/2-(5-largeDelta eps/2)=largeDelta eps by ring,
      abs_of_pos (by linarith)]
  · norm_num only [limitBank,Fin.reduceEq,ite_true,ite_false,he]
    change |5-largeDelta eps/2-(5+largeDelta eps/2)| = largeDelta eps
    rw [show 5-largeDelta eps/2-(5+largeDelta eps/2)= -largeDelta eps by ring,
      abs_neg,abs_of_pos (by linarith)]

end
end MindFormal.A695LearningValue.Large
