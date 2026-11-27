import MindFormal.Chapters.Ch20.OmissionTests.L84.RestPool

set_option linter.style.header false

/-! The common instruction uses the carried relation bank of either
member. These bounds charge every column; they do not identify that bank
with the original preparation or with a prescribed rest trajectory. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

variable {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam) (noise : ℝ)

theorem quench_writer_bound (s : MindState (Fin 6) 1 Unit Unit)
    (hW : ∀ i j, |mindRelation s i j| ≤ 10001)
    (hx : ∀ i, 0 ≤ mindActivity s i ∧ mindActivity s i ≤ 2)
    (hr : ∀ i, 0 ≤ mindTrace s i () ∧ mindTrace s i () ≤ 2)
    (u q : Fin 6 → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 10 ^ 12)
    (hq : ∀ i, q i ∈ ({0,1} : Set ℝ)) (i j : Fin 6) :
    |assembledDrift (exposureInstance hν hlam noise).drift u q s (.inl (i,j))| ≤ 10^15 := by
  have hd (k : Fin 6) : |u k+q k| ≤ (10^12 : ℝ)+1 := by
    rcases hq k with h | h
    · rw [h,add_zero,abs_of_nonneg (hu k).1]
      linarith [(hu k).2]
    · simp only [Set.mem_singleton_iff] at h
      rw [h,abs_of_nonneg (by linarith [(hu k).1] : 0 ≤ u k+1)]
      linarith [(hu k).2]
  have hS : ∑ k, mindActivity s k ≤ 12 := by
    calc
      _ ≤ ∑ _ : Fin 6, (2 : ℝ) := Finset.sum_le_sum (fun k _ ↦ (hx k).2)
      _ = _ := by norm_num
  have he := full_error_abs_bill (fun k ↦ mindRelation s i k) (mindActivity s)
    (by norm_num : (0 : ℝ) ≤ 10001) (hW i) (fun k ↦ (hx k).1) hS (hd i)
  have hw := writer_abs_bill
    (β := exposureBeta) (m := 100000) (pr := mindTrace s j ())
    (xi := mindActivity s i) (error := u i+q i-∑ k, mindRelation s i k*mindActivity s k)
    (w := mindRelation s i j) (K := (10^12 : ℝ)+1+10001*12) (P := 2) (M := 10001)
    (by norm_num [exposureBeta]) (by norm_num) (hr j).1 (hx i).1
    (hr j).2 he (hW i j)
  simp only [assembledDrift,Sum.elim_inl,omission_presence,omission_drive,
    omission_beta,omission_gain]
  have hp := (hr j).2
  have ha := (hx i).2
  norm_num [writerFactor,exposureBeta] at hw ⊢
  nlinarith

theorem quench_initial_target (s : MindState (Fin 6) 1 Unit Unit)
    (hW : ∀ i j, |mindRelation s i j| ≤ 10001)
    (hx : ∀ i, 0 ≤ mindActivity s i ∧ mindActivity s i ≤ 2)
    (hr : ∀ i, 0 ≤ mindTrace s i () ∧ mindTrace s i () ≤ 2)
    (q : Fin 6 → ℝ) (hq : ∀ i, q i ∈ ({0,1} : Set ℝ))
    {t : ℝ} (ht : t ∈ Icc 0 instructionWindow) (i : Fin 6) (hi : i ≠ 4) :
    normalizedTarget (exposureInstance hν hlam noise).drift.activity.σ
      (exposureInstance hν hlam noise).drift.activity.g
      (assembledInputs (exposureInstance hν hlam noise).drift (instructionOnly t) q s) i = 0 := by
  have hS : ∑ k, mindActivity s k ≤ 12 := by
    calc
      _ ≤ ∑ _ : Fin 6, (2 : ℝ) := Finset.sum_le_sum (fun k _ ↦ (hx k).2)
      _ = _ := by norm_num
  have hq01 (j : Fin 6) : 0 ≤ q j ∧ q j ≤ 1 := by
    rcases hq j with h | h
    · rw [h]; norm_num
    · simp only [Set.mem_singleton_iff] at h
      rw [h]; norm_num
  have he4 : instructionOnly t 4+q 4 = maskedQuestion t+q 4 := by simp [instructionOnly]
  have he : instructionOnly t i+q i ≤ 1 := by
    simpa only [instructionOnly,hi,ite_false,zero_add] using (hq01 i).2
  have hri : (1/100000 : ℝ)*mindTrace s i () ≤ 1 := by linarith [(hr i).2]
  have hQ : 2000000 ≤ maskedQuestion t+q 4 := by
    linarith [instruction_window_load ht,(hq01 4).1]
  rw [omission_inputs]
  have hσ : (exposureInstance hν hlam noise).drift.activity.σ = 100 := by
    norm_num [exposureInstance,exposureData,omissionData,RationalMind.toInstance,
      EquationInstance.drift]
  have hg : (exposureInstance hν hlam noise).drift.activity.g = 1/10 := by
    norm_num [exposureInstance,exposureData,omissionData,RationalMind.toInstance,
      EquationInstance.drift]
  rw [hσ,hg]
  apply instruction_quench_from_rows (mindRelation s) (mindActivity s)
    (fun j ↦ instructionOnly t j+q j) (fun j ↦ (1/100000 : ℝ)*mindTrace s j ()) i
    (M := 10001) (S := 12) (E := 1) (R := 1) (Q := maskedQuestion t+q 4)
    (by norm_num) (by norm_num) (by norm_num) hW (fun j ↦ (hx j).1) hS he4
    (mul_nonneg (by norm_num) (hr 4).1) he hri (by norm_num)
  exact instruction_initial_margin hQ

theorem quench_quiet_prediction (s : MindState (Fin 6) 1 Unit Unit)
    (hW : ∀ i j, |mindRelation s i j| ≤ 10001)
    (hcol : ∀ i, mindRelation s i 4 ≤ 1)
    (hx : ∀ i, 0 ≤ mindActivity s i ∧ mindActivity s i ≤ 2)
    (hsmall : ∀ j : Fin 6, j ≠ 4 → mindActivity s j ≤ 1/100000) (i : Fin 6) :
    ∑ j, mindRelation s i j*mindActivity s j ≤ 3 := by
  have hs : (∑ j, mindRelation s i j*mindActivity s j) ≤
      ∑ j : Fin 6, if j = 4 then (2 : ℝ) else 10001/100000 := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j = 4
    · subst j
      simp only [ite_true]
      exact (mul_le_mul_of_nonneg_right (hcol i) (hx 4).1).trans
        (by simpa using (hx 4).2)
    · simp only [hj,ite_false]
      have hm := mul_le_mul_of_nonneg_right (abs_le.mp (hW i j)).2 (hx j).1
      linarith [hsmall j hj]
  exact hs.trans (by norm_num [Fin.sum_univ_succ])

theorem quench_quiet_target (s : MindState (Fin 6) 1 Unit Unit)
    (hW : ∀ i j, |mindRelation s i j| ≤ 10001)
    (hcol : ∀ i, mindRelation s i 4 ≤ 1)
    (hx : ∀ i, 0 ≤ mindActivity s i ∧ mindActivity s i ≤ 2)
    (hr : ∀ i, 0 ≤ mindTrace s i () ∧ mindTrace s i () ≤ 2)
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
      exact h.le
  have hp := quench_quiet_prediction s hW hcol hx hsmall i
  have hload : max (u i+q i+(1/100000)*mindTrace s i ()+
      ∑ j, mindRelation s i j*mindActivity s j) 0 ≤ 10 := by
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
