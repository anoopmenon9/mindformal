import MindFormal.Example.ChoicePreparations.CycleSharpRows

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ChoicePreparations.Cycle
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

def left (m : Fin 3) : Fin 6 := if m=0 then 0 else if m=1 then 1 else 2
def right (m : Fin 3) : Fin 6 := if m=0 then 1 else if m=1 then 2 else 0
def absent (m : Fin 3) : Fin 6 := if m=0 then 2 else if m=1 then 0 else 1

theorem menu_indices (m : Fin 3) :
    left m ∈ offered m ∧ right m ∈ offered m ∧ absent m ∉ offered m ∧ (absent m).val < 3 := by
  fin_cases m <;> norm_num [left, right, absent, offered]

theorem menu_rows (m : Fin 3) (x : Fin 6 → ℝ) :
    (∑ j, (initialLink (left m) j:ℝ)*x j) = -4*x (right m)-2*x (absent m) ∧
    (∑ j, (initialLink (right m) j:ℝ)*x j) = -2*x (left m)-4*x (absent m) := by
  fin_cases m <;> norm_num [left, right, absent, initialLink, Fin.sum_univ_succ] <;>
    constructor <;> ring

def rest (m : Fin 3) (J : Fin 6 → ℝ) : ℝ := ∑ i, if i ∈ offered m then 0 else J i

theorem pool_menu (m : Fin 3) (J : Fin 6 → ℝ) :
    pool 1 J = 1+J (left m)+J (right m)+rest m J := by
  fin_cases m <;> norm_num [pool, rest, offered, left, right, Fin.sum_univ_succ] <;> ring

theorem rest_nonneg (m : Fin 3) (J : Fin 6 → ℝ) (hJ : ∀ i, 0 ≤ J i) : 0 ≤ rest m J := by
  apply Finset.sum_nonneg
  intro i _
  split_ifs
  · rfl
  · exact hJ i

theorem sum_activity (m : Fin 3) (x : Fin 6 → ℝ) {d : ℝ}
    (hs : ∀ i, i ∉ offered m → x i ≤ d) : (∑ i, x i) ≤ x (left m)+x (right m)+4*d := by
  have h0 := hs 0
  have h1 := hs 1
  have h2 := hs 2
  have h3 := hs 3
  have h4 := hs 4
  have h5 := hs 5
  fin_cases m <;> norm_num [offered, left, right, Fin.sum_univ_succ] at h0 h1 h2 h3 h4 h5 ⊢ <;>
    linarith

variable {Ω : Type*} [MeasurableSpace Ω]

theorem rest_bound (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (m : Fin 3)
    {z : Ω} (hz : (experiment G hG m).own.data.toPhysicalNoiseData.Good z)
    (hb : ∀ t ∈ Icc (0:ℝ) (3/10), InBox (((experiment G hG m).supportHistory z).state t))
    (hn : ∀ t ∈ Icc (0:ℝ) (3/10), ∀ c,
      |((experiment G hG m).supportHistory z).driver t.toNNReal c| < allowance c)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) (3/10)) :
    rest m (((experiment G hG m).supportHistory z).J t) ≤ 3/250 := by
  have h3 := other_support G hG m hz hb hn ht 3 (by decide)
  have h4 := other_support G hG m hz hb hn ht 4 (by decide)
  have h5 := other_support G hG m hz hb hn ht 5 (by decide)
  have ha := absent_support G hG m hz hb hn ht (absent m)
    (menu_indices m).2.2.2 (menu_indices m).2.2.1
  fin_cases m <;>
    norm_num [rest, offered, absent, Fin.sum_univ_succ] at ha h3 h4 h5 ⊢ <;> linarith

end
end MindFormal.ChoicePreparations.Cycle
