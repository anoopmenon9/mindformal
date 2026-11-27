import MindFormal.Example.A617Choice.TrainingChoiceEvent

set_option linter.style.header false

namespace MindFormal.A617Choice.TrainingFamily.General
noncomputable section
open Set
open scoped BigOperators

def reversalZ : Unit → Fin 2 → ℝ := fun _ ↦ ![8 / 5, 1]
def pairNeed : Unit → Fin 2 → ℝ := fun _ ↦ ![1 / 5, 1 / 10]
def reversalBackground : Fin 2 → ℝ := ![1 / 10, 8 / 5]
def reversalWinner : Fin 2 → Fin 2 := ![1, 0]
def sellingZ : Unit → Fin 2 → ℝ := fun _ ↦ ![2, 1]
def compromiseZ : Unit → Fin 4 → ℝ := fun _ ↦ ![1 / 10, 1, 8 / 5, 8 / 5]
def compromiseNeed : Unit → Fin 4 → ℝ := fun _ ↦ ![1, 1 / 10, 1 / 5, 1]
def compromiseMenu (m : Fin 2) (i : Fin 4) : Bool :=
  if m = 0 then decide (i ≠ 3) else decide (i ≠ 0)
def compromiseWinner : Fin 2 → Fin 4 := ![1, 2]

theorem exp_neg_three_lt : Real.exp (-3) < 1 / 5 := by
  have hh := Real.add_one_le_exp (3 / 2 : ℝ)
  have he : 5 < Real.exp 3 := by
    rw [show (3 : ℝ) = 3 / 2 + 3 / 2 by norm_num, Real.exp_add]
    nlinarith
  rw [Real.exp_neg]
  simpa only [one_div] using
    one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 5) he

theorem reversal_margins (m : Fin 2) :
    pairNeed () (reversalWinner m) + 1 / 400 <
      held 1 (menuTarget (9 / 10) (3 / 10) (reversalZ ())
        (reversalBackground m) (fun _ ↦ true) (reversalWinner m)) 3 ∧
    ∀ i : Fin 2, i ≠ reversalWinner m →
      0 < menuTarget (9 / 10) (3 / 10) (reversalZ ())
        (reversalBackground m) (fun _ ↦ true) i →
      (pairNeed () (reversalWinner m) + 1 / 400) *
          menuTarget (9 / 10) (3 / 10) (reversalZ ())
            (reversalBackground m) (fun _ ↦ true) i <
        (pairNeed () i - 1 / 400) *
          menuTarget (9 / 10) (3 / 10) (reversalZ ())
            (reversalBackground m) (fun _ ↦ true) (reversalWinner m) := by
  constructor
  · fin_cases m <;>
      norm_num [pairNeed, reversalWinner, menuTarget, reversalZ, reversalBackground,
        Fin.sum_univ_succ, held] <;> linarith [exp_neg_three_lt]
  · intro i hi htarget
    fin_cases m <;> fin_cases i <;>
      norm_num [pairNeed, reversalWinner, menuTarget, reversalZ, reversalBackground,
        Fin.sum_univ_succ] at *

theorem selling_margins :
    pairNeed () 0 + 1 / 400 <
      held 1 (menuTarget (9 / 10) 1 (sellingZ ()) 0 (fun _ ↦ true) 0) 3 ∧
    ∀ i : Fin 2, i ≠ 0 →
      0 < menuTarget (9 / 10) 1 (sellingZ ()) 0 (fun _ ↦ true) i →
      (pairNeed () 0 + 1 / 400) * menuTarget (9 / 10) 1 (sellingZ ()) 0 (fun _ ↦ true) i <
        (pairNeed () i - 1 / 400) *
          menuTarget (9 / 10) 1 (sellingZ ()) 0 (fun _ ↦ true) 0 := by
  constructor
  · norm_num [pairNeed, menuTarget, sellingZ, Fin.sum_univ_succ, held]
    linarith [exp_neg_three_lt]
  · intro i hi ht
    fin_cases i <;> norm_num [pairNeed, menuTarget, sellingZ, Fin.sum_univ_succ] at *

theorem compromise_margins (m : Fin 2) :
    compromiseNeed () (compromiseWinner m) + 1 / 400 <
      held 1 (menuTarget (9 / 10) (3 / 10) (compromiseZ ()) 0
        (compromiseMenu m) (compromiseWinner m)) 3 ∧
    ∀ i : Fin 4, i ≠ compromiseWinner m →
      0 < menuTarget (9 / 10) (3 / 10) (compromiseZ ()) 0 (compromiseMenu m) i →
      (compromiseNeed () (compromiseWinner m) + 1 / 400) *
          menuTarget (9 / 10) (3 / 10) (compromiseZ ()) 0 (compromiseMenu m) i <
        (compromiseNeed () i - 1 / 400) *
          menuTarget (9 / 10) (3 / 10) (compromiseZ ()) 0
            (compromiseMenu m) (compromiseWinner m) := by
  constructor
  · fin_cases m <;>
      norm_num [compromiseNeed, compromiseWinner, menuTarget, compromiseZ, compromiseMenu,
        Fin.sum_univ_succ, held] <;> linarith [exp_neg_three_lt]
  · intro i hi ht
    fin_cases m <;> fin_cases i <;>
      norm_num [compromiseNeed, compromiseWinner, menuTarget, compromiseZ, compromiseMenu,
        Fin.sum_univ_succ] at *

end
end MindFormal.A617Choice.TrainingFamily.General
