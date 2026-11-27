import MindFormal.Example.ChoicePreparations.CycleInactiveTargets

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ChoicePreparations.Cycle
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

theorem other_unoffered (m : Fin 3) (i : Fin 6) (hi : 3 ≤ i.val) : i ∉ offered m := by
  fin_cases m <;> fin_cases i <;> norm_num [offered] at *

theorem initial_nonpos (i j : Fin 6) : (initialLink i j : ℝ) ≤ 0 := by
  unfold initialLink
  split_ifs <;> norm_num

theorem unoffered_inhibits (m : Fin 3) (i j : Fin 6) (hi : i.val < 3)
    (him : i ∉ offered m) (hj : j ∈ offered m) : (initialLink i j : ℝ)+1/50 ≤ 0 := by
  fin_cases m <;> fin_cases i <;> fin_cases j <;> norm_num [offered, initialLink] at *

variable {Ω : Type*} [MeasurableSpace Ω]
variable (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (m : Fin 3)
variable {z : Ω} (hz : (experiment G hG m).own.data.toPhysicalNoiseData.Good z)
variable (hb : ∀ t ∈ Icc (0:ℝ) (3/10), InBox (((experiment G hG m).supportHistory z).state t))
variable (hn : ∀ t ∈ Icc (0:ℝ) (3/10), ∀ c,
      |((experiment G hG m).supportHistory z).driver t.toNNReal c| < allowance c)
include hz hb hn

/-- Once inactivity is derived, zero native focus and zero offered input
sharpen every P/N/Z row, with the same full II equation and innovations. -/
theorem sharp_other_row {t : ℝ} (ht : t ∈ Icc (0:ℝ) (3/10)) (i j : Fin 6)
    (hi : 3 ≤ i.val) :
    |mindRelation (((experiment G hG m).supportHistory z).state t) i j| < 501/1000000 := by
  let D := (experiment G hG m).supportHistory z
  have he := D.coord_bound (.inl (i,j)) rfl ht.1 (K := 1/500000) (by
    intro s hs
    have hsH : s ∈ Icc (0:ℝ) (3/10) := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have hr (k : Fin 6) := (other_row_bound G hG m hz hb hn hsH i k hi).le
    have hx := inactive_activity G hG m hz hb hn hsH i (other_unoffered m i hi)
    have hd : |drive (input m i) (D.pulse s i) (mindValue (D.state s) i)| ≤ 0 := by
      rw [other_input m i hi, inactive_focus G hG m hz hb hn hsH i (other_unoffered m i hi),
        drive_zero, abs_zero]
    have h := row_budget (hb s hsH) (input m) (D.pulse s) i j
      (by norm_num) (by norm_num) hr hd hx
    change |assembledDrift mind.drift (D.input s) (D.pulse s) (D.state s) (.inl (i,j))| ≤ _
    rw [run_input G hG m hz]
    norm_num at h ⊢
    linarith)
  rw [physicalGlobal_state_zero D] at he
  change |mindRelation (D.state t) i j - mindRelation start.val i j| ≤ _ at he
  rw [start_arrays.2.2.2, other_initial i j hi] at he
  norm_num at he
  have hnoise := hn t ht (.inl (i,j))
  change |D.driver t.toNNReal (.inl (i,j))| < 1/2000 at hnoise
  change |mindRelation (D.state t) i j| < _
  linarith [ht.2]

theorem other_support {t : ℝ} (ht : t ∈ Icc (0:ℝ) (3/10)) (i : Fin 6) (hi : 3 ≤ i.val) :
    ((experiment G hG m).supportHistory z).J t i ≤ 361/100000 := by
  let D := (experiment G hG m).supportHistory z
  have hp : (∑ j, mindRelation (D.state t) i j * mindActivity (D.state t) j) ≤
      6*(501/1000000)*(901/1000) := by
    calc
      _ ≤ ∑ _j : Fin 6, (501/1000000:ℝ)*(901/1000) := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul ((le_abs_self _).trans
          (sharp_other_row G hG m hz hb hn ht i j hi).le) ((hb t ht).1 j).2
          ((hb t ht).1 j).1 (by norm_num)
      _ = _ := by norm_num
  change assembledInputs mind.drift (D.input t) (D.pulse t) (D.state t) i ≤ _
  rw [run_input G hG m hz, inputs_eq, other_input m i hi,
    inactive_focus G hG m hz hb hn ht i (other_unoffered m i hi), drive_zero]
  have hr := ((hb t ht).2.1 i ()).2
  apply max_le
  · linarith
  · norm_num

theorem absent_support {t : ℝ} (ht : t ∈ Icc (0:ℝ) (3/10)) (i : Fin 6)
    (hi : i.val < 3) (him : i ∉ offered m) :
    ((experiment G hG m).supportHistory z).J t i ≤ 1/1000 := by
  let D := (experiment G hG m).supportHistory z
  have hp : (∑ j, mindRelation (D.state t) i j * mindActivity (D.state t) j) ≤
      6*(1/50)*(6/10000000) := by
    calc
      _ ≤ ∑ _j : Fin 6, (1/50:ℝ)*(6/10000000) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : j ∈ offered m
        · have hw := (relation_upper (hb t ht) i j).trans (unoffered_inhibits m i j hi him hj)
          have hprod := mul_nonpos_of_nonpos_of_nonneg hw ((hb t ht).1 j).1
          linarith
        · have hw : mindRelation (D.state t) i j ≤ 1/50 := by
            linarith [relation_upper (hb t ht) i j, initial_nonpos i j]
          exact mul_le_mul hw (inactive_activity G hG m hz hb hn ht j hj)
            ((hb t ht).1 j).1 (by norm_num)
      _ = _ := by norm_num
  have hu : input m i = 0 := by simp [input, him]
  change assembledInputs mind.drift (D.input t) (D.pulse t) (D.state t) i ≤ _
  rw [run_input G hG m hz, inputs_eq, hu, inactive_focus G hG m hz hb hn ht i him, drive_zero]
  have hr := ((hb t ht).2.1 i ()).2
  apply max_le
  · linarith
  · norm_num

end
end MindFormal.ChoicePreparations.Cycle
