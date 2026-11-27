import MindFormal.Example.ChoicePreparations.CycleBox

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ChoicePreparations.Cycle
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

theorem other_initial (i j : Fin 6) (hi : 3 ≤ i.val) : initialLink i j = 0 := by
  fin_cases i <;> norm_num [initialLink] at *

theorem other_input (m : Fin 3) (i : Fin 6) (hi : 3 ≤ i.val) : input m i = 0 := by
  fin_cases m <;> fin_cases i <;> norm_num [input, offered] at *

/-- A sharper whole-II bound for a row whose entries are small.
The predictive and binding writers are both charged. -/
theorem row_budget {s : MindState (Fin 6) 2 Unit Unit} (hs : InBox s)
    (u q : Fin 6 → ℝ) (i j : Fin 6) {w d x : ℝ}
    (hw : 0 ≤ w) (hx : 0 ≤ x)
    (hrow : ∀ k, |mindRelation s i k| ≤ w)
    (hdrive : |drive (u i) (q i) (mindValue s i)| ≤ d)
    (hxi : mindActivity s i ≤ x) :
    |assembledDrift mind.drift u q s (.inl (i,j))| ≤
      (1/10000)*(901/1000)*(d+6*w*(901/1000)) +
        (99/10000)*x*(901/1000+w) := by
  have hp : |∑ k, mindRelation s i k * mindActivity s k| ≤ 6*w*(901/1000) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _k : Fin 6, w*(901/1000) := by
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul, abs_of_nonneg (hs.1 k).1]
        exact mul_le_mul (hrow k) (hs.1 k).2 (hs.1 k).1 hw
      _ = _ := by norm_num; ring
  have ha := abs_sub_le (drive (u i) (q i) (mindValue s i)) 0
    (∑ k, mindRelation s i k * mindActivity s k)
  have hb := abs_sub_le (mindTrace s j ()) 0 (mindRelation s i j)
  simp only [sub_zero, zero_sub, abs_neg] at ha hb
  rw [abs_of_nonneg (hs.2.1 j ()).1] at hb
  have ha' := ha.trans (add_le_add hdrive hp)
  have hb' := hb.trans (add_le_add (hs.2.1 j ()).2 (hrow j))
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (hs.2.1 j ()).2
      (by norm_num : (0:ℝ)≤1/100)) ha' (abs_nonneg _) (by norm_num : (0:ℝ)≤(1/100)*(901/1000))
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hxi
      (by norm_num : (0:ℝ)≤99/100)) hb' (abs_nonneg _) (mul_nonneg (by norm_num) hx)
  rw [relation_drift, abs_div, abs_of_pos (by norm_num : (0:ℝ)<100)]
  apply (div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)).trans
  simp only [abs_mul, abs_of_nonneg (hs.2.1 j ()).1, abs_of_nonneg (hs.1 i).1,
    abs_of_pos (by norm_num : (0:ℝ)<1/100), abs_of_pos (by norm_num : (0:ℝ)<99/100)]
  linarith

theorem other_row_cap {s : MindState (Fin 6) 2 Unit Unit} (hs : InBox s)
    (m : Fin 3) (q : Fin 6 → ℝ) (hq : ∀ i, q i ∈ ({0,1}:Set ℝ))
    (i j : Fin 6) (hi : 3 ≤ i.val) :
    |assembledDrift mind.drift (input m) q s (.inl (i,j))| ≤ 1/120 := by
  have hr (k : Fin 6) : |mindRelation s i k| ≤ 1/50 := by
    have h := hs.2.2.1 i k
    rw [start_arrays.2.2.2, other_initial i k hi] at h
    simpa using h
  have hd : |drive (input m i) (q i) (mindValue s i)| ≤ 201/10000 := by
    rw [other_input m i hi]
    have h := drive_bounds (u := 0) (hq i) (mindValue s i)
    rw [abs_of_nonneg h.1]
    linarith
  have h := row_budget hs (input m) q i j (by norm_num) (by norm_num) hr hd (hs.1 i).2
  norm_num at h ⊢
  linarith

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Integrating the derived smaller II cap keeps each initially zero
P/N/Z row within .003 on the same box/noise event. -/
theorem other_row_bound (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (m : Fin 3)
    {z : Ω} (hz : (experiment G hG m).own.data.toPhysicalNoiseData.Good z)
    (hb : ∀ t ∈ Icc (0:ℝ) (3/10), InBox (((experiment G hG m).supportHistory z).state t))
    (hn : ∀ t ∈ Icc (0:ℝ) (3/10), ∀ c,
      |((experiment G hG m).supportHistory z).driver t.toNNReal c| < allowance c)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) (3/10)) (i j : Fin 6) (hi : 3 ≤ i.val) :
    |mindRelation (((experiment G hG m).supportHistory z).state t) i j| < 3/1000 := by
  let D := (experiment G hG m).supportHistory z
  have he := D.coord_bound (.inl (i,j)) rfl ht.1 (K := 1/120) (by
    intro s hs
    have hsH : s ∈ Icc (0:ℝ) (3/10) := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    change |assembledDrift mind.drift (D.input s) (D.pulse s) (D.state s) (.inl (i,j))| ≤ _
    rw [run_input G hG m hz]
    exact other_row_cap (hb s hsH) m (D.pulse s) (D.pulse_mem s) i j hi)
  rw [physicalGlobal_state_zero D] at he
  change |mindRelation (D.state t) i j - mindRelation start.val i j| ≤ _ at he
  rw [start_arrays.2.2.2, other_initial i j hi] at he
  norm_num at he
  have hnoise := hn t ht (.inl (i,j))
  change |D.driver t.toNNReal (.inl (i,j))| < 1/2000 at hnoise
  change |mindRelation (D.state t) i j| < _
  linarith [ht.2]

end
end MindFormal.ChoicePreparations.Cycle
