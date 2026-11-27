import MindFormal.Run.A910SearchReturns.ScanBlank
set_option linter.style.header false
set_option linter.style.longLine false

/-! The scan family's cross-block links. The second block (1 and 3) is quiet
before 240 and the first (0 and 2) from 240 until the target appears at T₁
(the world presents only the distractor feature on [440,T₁)). A quiet
content's own input is at most 4/10⁷ + 1/1000 of its block's activity, below
g once three passes have cleared it, so its target is exactly zero; its
activity and trace then stay below 10⁻⁷. Every writer of a cross-block link
is then at most 10⁻¹², and every cross-block link stays below 1/10⁸ + 10⁻⁹. -/

namespace MindFormal.A910SearchReturns
noncomputable section
open Set MeasureTheory MindFormal.CompanionNoisePilot
open scoped NNReal

/-- The second block: the distractor feature 1 and the next act 3. -/
def blk2 (i : Fin 4) : Bool := decide (i = 1 ∨ i = 3)

/-- Quiet at time s: the second block before 240, the first from 240. -/
def quietAt (s : ℝ) (i : Fin 4) : Prop := if s < 240 then blk2 i = true else blk2 i = false

/-- The distractor-only input. -/
def dOnly (k : Fin 4) : ℝ := if k = 1 then 1 else 0

variable {G : PhysicalGlobalData 4 1 Unit Unit} {n K : ℕ} {b T₁ : ℝ}

/-- The quiet contents' input is zero up to T₁. -/
theorem ScanSetup.quiet_input (S : ScanSetup G n K) (hT : T₁ ≤ 780)
    (hd : ∀ s ∈ Icc (440 : ℝ) T₁, G.input s = dOnly) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T₁)
    {i : Fin 4} (hq : quietAt s i) : G.input s i = 0 := by
  have hs' : s ∈ Icc (0 : ℝ) 780 := ⟨hs.1, hs.2.trans hT⟩
  unfold quietAt at hq
  by_cases h440 : 440 ≤ s
  · rw [hd s ⟨h440, hs.2⟩]
    simp only [show ¬ s < 240 by linarith, ite_false] at hq
    fin_cases i <;> simp_all [blk2, dOnly]
  · rw [S.input_train hs' (lt_of_not_ge h440)]
    unfold trainSched
    by_cases h240 : s < 240
    · simp only [h240, ite_true] at hq
      by_cases h200 : s < 200
      · fin_cases i <;> simp_all [blk2]
      · simp [h200, h240]
    · simp only [h240, ite_false] at hq
      simp only [show ¬ s < 200 by linarith, h240, ite_false]
      fin_cases i <;> simp_all [blk2]

/-- The input of a quiet content is at most 4·(4/10⁷ + X/1000). -/
theorem quiet_pred_le {s : ScanState} {i : Fin 4} {X : ℝ}
    (hW : ∀ j, blk2 j ≠ blk2 i → |mindRelation s i j| ≤ 4 / 10 ^ 7)
    (hWin : ∀ j, |mindRelation s i j| ≤ 1 / 1000)
    (hx : ∀ j, 0 ≤ mindActivity s j ∧ mindActivity s j < 1)
    (hq : ∀ j, blk2 j = blk2 i → mindActivity s j ≤ X) :
    |scanPred s i| ≤ 4 * (4 / 10 ^ 7 + 1 / 1000 * X) := by
  unfold scanPred
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _j : Fin 4, (4 / 10 ^ 7 + 1 / 1000 * X) := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, abs_of_nonneg (hx j).1]
          by_cases hj : blk2 j = blk2 i
          · have h1 := mul_le_mul (hWin j) (hq j hj) (hx j).1 (by norm_num)
            have : 0 ≤ X := (hx j).1.trans (hq j hj)
            nlinarith
          · have h1 := mul_le_mul (hW j hj) (hx j).2.le (hx j).1 (by norm_num)
            have : 0 ≤ X := by
              have := hq i rfl; linarith [(hx i).1]
            nlinarith
    _ = _ := by simp; ring

variable (S : ScanSetup G n K) (hn : ScanNoise G b) (hb : b ≤ 1 / 10 ^ 8)
  (hT : T₁ ∈ Icc (440 : ℝ) 780)
  (hd : ∀ s ∈ Icc (440 : ℝ) T₁, G.input s = dOnly)
include S hn hb hT hd

/-- A quiet content's target is at most 4·(4/10⁷ + X/1000). -/
theorem ScanSetup.quiet_target {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T₁)
    {i : Fin 4} (hqi : quietAt s i) {X : ℝ}
    (hW : ∀ j, blk2 j ≠ blk2 i → |mindRelation (G.state s) i j| ≤ 4 / 10 ^ 7)
    (hq : ∀ j, blk2 j = blk2 i → mindActivity (G.state s) j ≤ X) :
    G.target i s ≤ 4 * (4 / 10 ^ 7 + 1 / 1000 * X) ∧
      (4 * (4 / 10 ^ 7 + 1 / 1000 * X) < 1 / 500000 → G.target i s = 0) := by
  have hs' : s ∈ Icc (0 : ℝ) 780 := ⟨hs.1, hs.2.trans hT.2⟩
  obtain ⟨hWin, hx, -⟩ := S.box_at hn hb hs'
  have hp := abs_le.mp (quiet_pred_le hW (hWin i) hx hq)
  have hJ : scanJ G s i ≤ 4 * (4 / 10 ^ 7 + 1 / 1000 * X) := by
    unfold scanJ
    rw [S.quiet_input hT.2 hd hs hqi, zero_add]
    exact max_le hp.2 (by linarith [abs_nonneg (scanPred (G.state s) i)])
  rw [S.target_J hn hb i hs']
  exact ⟨(tgt4_le_own (by norm_num) (scanJ_nonneg s)).trans hJ,
    fun h ↦ tgt4_zero (scanJ_nonneg s) (lt_of_le_of_lt hJ h)⟩

end
end MindFormal.A910SearchReturns
