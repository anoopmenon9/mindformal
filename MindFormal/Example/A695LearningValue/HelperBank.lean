import MindFormal.Example.A695LearningValue.OverlapLottery

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory OverlapSource
open scoped BigOperators

def helperWeight (k : Fin 324) : ℚ :=
  if (receiver k).val < 2 ∧ 2 ≤ (sender k).val ∧ (sender k).val < 4 then 2 else 0

private theorem helper_nonnegative : ∀ k, (0 : ℚ) ≤ helperWeight k := by decide +kernel
private theorem helper_capped : ∀ k, helperWeight k ≤ 2 := by decide +kernel
private theorem helper_sparse : (Finset.univ.filter (fun k ↦ (0 : ℚ) < helperWeight k)).card = 4 := by decide +kernel
private theorem helper_primary : ∀ k, receiver k = 16 ∨ sender k = 16 → helperWeight k = 0 := by decide +kernel

/-- The source's W_(T,D0)=4 has four lifted entries of weight TWO. -/
def helperBank : Bank where
  weight := fun k ↦ (helperWeight k : ℝ)
  nonnegative := fun k ↦ by exact_mod_cast helper_nonnegative k
  capped := fun k ↦ by exact_mod_cast helper_capped k
  sparse := by
    have he : (Finset.univ.filter (fun k ↦ (0 : ℝ) < (helperWeight k : ℝ))) =
        Finset.univ.filter (fun k ↦ (0 : ℚ) < helperWeight k) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Rat.cast_pos]
    rw [he, helper_sparse]
    decide
  no_primary := fun k hk ↦ by exact_mod_cast helper_primary k hk

theorem helper_bank_matrix (i j : Fin 18) :
    helperBank.matrix i j = if i.val < 2 ∧ 2 ≤ j.val ∧ j.val < 4 then 2 else 0 := by
  simp only [Bank.matrix, helperBank, helperWeight, (edge_decode i j).1, (edge_decode i j).2]
  split_ifs <;> norm_num

theorem helper_bank_lift (a b : Fin 2) :
    helperBank.matrix (named 0 a) (named 1 b) = 2 := by
  rw [helper_bank_matrix]
  have ha := a.isLt
  have hb := b.isLt
  rw [ite_eq_left (show (named 0 a).val < 2 ∧ 2 ≤ (named 1 b).val ∧
    (named 1 b).val < 4 from by dsimp [named]; omega)]

/-- The two-unit cue and five-unit retention read are initial segments of
this prescribed 202-unit tail. Inputs beyond the read do not affect it. -/
def helperCue (i : Fin 18) : ℝ := if i.val < 2 then 1 else 0
def helperRetention (dual : Bool) (i : Fin 18) : ℝ :=
  if dual = true ∧ 2 ≤ i.val ∧ i.val < 4 then 1 / 2 else 0

def helperTail (dual : Bool) : List Stage := [⟨2, helperCue⟩, ⟨200, helperRetention dual⟩]
def helperInput (dual : Bool) (t : ℝ) : Fin 18 → ℝ :=
  if t ≤ 0 then 0 else calendarInput (helperTail dual) t

theorem helper_input_measurable (dual : Bool) : Measurable (helperInput dual) :=
  Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
    (calendar_measurable _)

theorem helper_cue_bounds (i : Fin 18) : helperCue i ∈ Icc (0 : ℝ) 1 := by
  unfold helperCue
  split_ifs <;> norm_num

theorem helper_retention_bounds (dual : Bool) (i : Fin 18) :
    helperRetention dual i ∈ Icc (0 : ℝ) 1 := by
  unfold helperRetention
  split_ifs <;> norm_num

theorem helper_tail_bounds (dual : Bool) :
    ∀ s ∈ helperTail dual, ∀ i, s.input i ∈ Icc (0 : ℝ) 1 := by
  intro s hs i
  simp only [helperTail, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact helper_cue_bounds i
  · exact helper_retention_bounds dual i

theorem helper_tail_nonnegative (dual : Bool) :
    ∀ s ∈ helperTail dual, ∀ i, 0 ≤ s.input i :=
  fun s hs i ↦ (helper_tail_bounds dual s hs i).1

theorem helper_input_bounds (dual : Bool) (t : ℝ) (i : Fin 18) :
    helperInput dual t i ∈ Icc (0 : ℝ) 1 := by
  unfold helperInput
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact calendar_unit _ (helper_tail_bounds dual) t i

theorem helper_input_cue (dual : Bool) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 2) :
    helperInput dual t = helperCue := by
  simp [helperInput, helperTail, calendarInput, not_le.mpr ht.1, ht.2.le]

theorem helper_input_retention (dual : Bool) {t : ℝ} (ht : t ∈ Ioo (2 : ℝ) H) :
    helperInput dual t = helperRetention dual := by
  have ht0 : ¬t ≤ 0 := by linarith [ht.1]
  have ht2 : ¬t ≤ 2 := not_le.mpr ht.1
  have ht200 : t - 2 ≤ 200 := by norm_num [H] at ht; linarith [ht.2]
  simp [helperInput, helperTail, calendarInput, ht0, ht2, ht200]

theorem helper_raw (u x : Fin 18 → ℝ) (i : Fin 18) :
    heldRaw helperBank u x i = u i + if i.val < 2 then 2 * (x 2 + x 3) else 0 := by
  unfold heldRaw
  simp_rw [helper_bank_matrix]
  by_cases hi : i.val < 2
  · simp [hi, Fin.sum_univ_succ]
    ring
  · simp [hi]

end
end MindFormal.A695LearningValue
