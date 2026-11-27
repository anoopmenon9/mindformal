import MindFormal.Chapters.Ch20.OmissionTests.L84.NativeQuench

set_option linter.style.header false

/-! The complete pool after the initial quench. Incoming instruction
columns are bounded by their carried perturbations, rather than charged
as if they had the large entering cue weight. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

def instructionTail : ℝ := 1 / 10 ^ 25

theorem instruction_tail_order : 0 < instructionWindow ∧
    instructionWindow < instructionTail ∧ instructionTail < 3 := by
  norm_num [instructionWindow,instructionTail,maskRate]

theorem instruction_tail_load {t : ℝ} (ht : instructionTail ≤ t) :
    maskedQuestion t ≤ 1 := by
  have harg : (10 ^ 5 : ℝ) ≤ maskRate * t := by
    norm_num [instructionTail,maskRate] at ht ⊢
    linarith
  have he : (10 ^ 12 : ℝ) ≤ Real.exp (maskRate*t) := by
    have harg3 : 3 * (maskRate*t/3) = maskRate*t := by ring
    have hthird : (10 ^ 4 : ℝ) ≤ Real.exp (maskRate*t/3) := by
      linarith [Real.add_one_le_exp (maskRate*t/3)]
    have hp3 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10 ^ 4) hthird 3
    rw [←Real.exp_nat_mul] at hp3
    norm_num only [Nat.cast_ofNat] at hp3
    rw [harg3] at hp3
    norm_num at hp3 ⊢
    exact hp3
  have hinv : (Real.exp (maskRate*t))⁻¹ ≤ 1 / 10 ^ 12 := by
    simpa only [one_div] using
      (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 10 ^ 12) he)
  change maskPeak * Real.exp (-maskRate*t) ≤ 1
  rw [neg_mul,Real.exp_neg]
  norm_num [maskPeak] at hinv ⊢
  linarith

theorem omission_start_instruction_column (i : Fin 6) :
    mindRelation omissionStart i 4 = 0 := by
  fin_cases i <;> norm_num [omissionStart,exposureState,mindRelation]

/-- With all five noninstruction activities small, the complete signed
prediction row remains below three. The sixth column is paid separately. -/
theorem rest_prediction_bound (s : MindState (Fin 6) 1 Unit Unit)
    (hW : ∀ i j, |mindRelation s i j - mindRelation omissionStart i j| ≤ 1)
    (hx : ∀ j, 0 ≤ mindActivity s j ∧ mindActivity s j ≤ 2)
    (hsmall : ∀ j : Fin 6, j ≠ 4 → mindActivity s j ≤ 1/100000) (i : Fin 6) :
    ∑ j, mindRelation s i j * mindActivity s j ≤ 3 := by
  have hw (j : Fin 6) : mindRelation s i j ≤ if j = 4 then 1 else 10001 := by
    have hd := (abs_le.mp (hW i j)).2
    by_cases hj : j = 4
    · subst j
      simpa only [omission_start_instruction_column,sub_zero,ite_true] using hd
    · simp only [hj,ite_false]
      linarith [(abs_le.mp (omission_start_relation i j)).2]
  have hs : (∑ j, mindRelation s i j * mindActivity s j) ≤
      ∑ j : Fin 6, if j = 4 then (2:ℝ) else 10001/100000 := by
    apply Finset.sum_le_sum
    intro j _
    have hm := mul_le_mul_of_nonneg_right (hw j) (hx j).1
    by_cases hj : j = 4
    · simp only [hj,ite_true,one_mul] at hm ⊢
      exact hm.trans (hx 4).2
    · simp only [hj,ite_false] at hm ⊢
      have hxs := hsmall j hj
      linarith
  have hsum : (∑ j : Fin 6, if j = 4 then (2:ℝ) else 10001/100000) ≤ 3 := by
    norm_num [Fin.sum_univ_succ]
  exact hs.trans hsum

theorem target_zero_of_sigma_load (J : Fin 6 → ℝ) (i : Fin 6)
    (hJ : ∀ j, 0 ≤ J j) (hi : J i ≤ 10) : normalizedTarget 100 (1/10) J i = 0 := by
  have hP : 0 < pool 100 J := pool_pos _ _ (by norm_num) hJ
  have hσ : (100:ℝ) ≤ pool 100 J := by
    dsimp [pool]
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ ↦ hJ j))
  rw [normalizedTarget]
  apply max_eq_right
  apply sub_nonpos.mpr
  apply (div_le_iff₀ hP).mpr
  linarith

variable {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam) (noise : ℝ)

/-- The floor target vanishes after bounding the actual transformed
load, including residue and an arbitrary allowed native focus pulse. -/
theorem rest_target_zero (s : MindState (Fin 6) 1 Unit Unit)
    (hW : ∀ i j, |mindRelation s i j - mindRelation omissionStart i j| ≤ 1)
    (hx : ∀ j, 0 ≤ mindActivity s j ∧ mindActivity s j ≤ 2)
    (hr : ∀ j, 0 ≤ mindTrace s j () ∧ mindTrace s j () ≤ 2)
    (hsmall : ∀ j : Fin 6, j ≠ 4 → mindActivity s j ≤ 1/100000)
    (u q : Fin 6 → ℝ) (hq : ∀ j, q j ∈ ({0,1} : Set ℝ))
    (i : Fin 6) (hu : u i ≤ 1) :
    normalizedTarget (exposureInstance hν hlam noise).drift.activity.σ
      (exposureInstance hν hlam noise).drift.activity.g
      (assembledInputs (exposureInstance hν hlam noise).drift u q s) i = 0 := by
  have hq1 : q i ≤ 1 := by
    rcases hq i with h | h
    · rw [h]; norm_num
    · simp only [Set.mem_singleton_iff] at h
      rw [h]
  have hpred := rest_prediction_bound s hW hx hsmall i
  have hload : max (u i + q i + (1/100000) * mindTrace s i () +
      ∑ j, mindRelation s i j * mindActivity s j) 0 ≤ 10 := by
    apply max_le _ (by norm_num)
    linarith [(hr i).2]
  rw [omission_inputs]
  have hσ : (exposureInstance hν hlam noise).drift.activity.σ = 100 := by
    norm_num [exposureInstance,exposureData,omissionData,RationalMind.toInstance,
      EquationInstance.drift]
  have hg : (exposureInstance hν hlam noise).drift.activity.g = 1/10 := by
    norm_num [exposureInstance,exposureData,omissionData,RationalMind.toInstance,
      EquationInstance.drift]
  rw [hσ,hg]
  exact target_zero_of_sigma_load _ i (fun _ ↦ le_max_right _ _) hload

end
end MindFormal.OmissionTests.L84
