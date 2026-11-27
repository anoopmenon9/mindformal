import MindFormal.Example.A630MenuSearch.LaunchInvariant
set_option linter.style.header false

namespace MindFormal.A630MenuSearch.Launch
noncomputable section
open Set
open scoped BigOperators
variable {noise : ℝ}

theorem exp_negative_bounds : Real.exp (-1 : ℝ) ≤ 3 / 8 ∧
    Real.exp (-5 : ℝ) ≤ 1 / 100 ∧ Real.exp (-3 : ℝ) ≤ 1 / 5 := by
  have h1 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
  have h5 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5) 7
  have h3 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at h1 h5 h3
  simp only [Real.exp_neg]
  exact ⟨by simpa using
    one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 8 / 3) h1,
    by have hh : (100 : ℝ) ≤ Real.exp 5 := by linarith
       simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) hh,
    by have hh : (5 : ℝ) ≤ Real.exp 3 := by linarith
       simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) hh⟩

theorem Path.one_returns (P : Path noise false) (i : Fin 7) (hi : i.val < 5) :
    mindActivity (P.G.state 1) i < 1 / 100 := by
  have hc := (P.zero_bounds i (t := 1) (by norm_num) (lo := 0) (hi := 1 / 300)
    (by norm_num) (by norm_num) (by norm_num) (fun s hs ↦
      ⟨(P.G.target_bounds i s).1,
        P.new_target_low ⟨hs.1.le, by linarith [hs.2]⟩
          (P.one_invariant s ⟨hs.1.le, by linarith [hs.2]⟩).le i hi⟩)).2
  have hs : mindActivity (P.G.state 0) i ≤ 1 / 50 := by
    rw [P.start_eq, initial_x, ite_eq_left hi]
    split_ifs <;> norm_num
  have he := exp_negative_bounds.1
  dsimp only [referenceActivity] at hc
  norm_num [allowance] at hc
  have hh := mul_le_mul_of_nonneg_right hs (Real.exp_pos (-1)).le
  nlinarith

theorem Path.two_sustains (P : Path noise true) (t : ℝ) (ht : t ∈ Icc (5 : ℝ) 8)
    (i : Fin 7) (hi : i.val < 5) : 1 / 50 < mindActivity (P.G.state t) i := by
  have hc := (P.zero_bounds i ⟨by linarith [ht.1], ht.2⟩ (lo := 41 / 2000) (hi := 1)
    (by norm_num) (by norm_num) (by norm_num) (fun s hs ↦
      ⟨P.new_target_high ⟨hs.1.le, hs.2.trans ht.2⟩
        (P.two_invariant s ⟨hs.1.le, hs.2.trans ht.2⟩).le
        (P.old_total s ⟨hs.1.le, hs.2.trans ht.2⟩) i hi,
        (P.G.target_bounds i s).2.le.trans (by linarith [P.G.data.activity.g_pos])⟩)).1
  have hs : 0 ≤ mindActivity (P.G.state 0) i := (P.G.realPath 0).property.1 i
  have he : Real.exp (-t) ≤ 1 / 100 :=
    (Real.exp_le_exp.mpr (by linarith [ht.1])).trans exp_negative_bounds.2.1
  have hh := mul_nonneg hs (Real.exp_pos (-t)).le
  dsimp only [referenceActivity] at hc
  norm_num [allowance] at hc
  nlinarith

theorem Path.two_old_loss (P : Path noise true) (i : Fin 7) (hi : 5 ≤ i.val) :
    mindActivity (P.G.state 8) i < 1 / 5 := by
  have hS (s : ℝ) (hs : s ∈ Icc (5 : ℝ) 8) : 1 / 10 ≤ newTotal (P.G.state s) := by
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun (k : Fin 5) _ ↦
      (P.two_sustains s hs (Fin.castLE (by decide) k) k.isLt).le)
    change ∑ _ : Fin 5, (1 / 50 : ℝ) ≤ newTotal (P.G.state s) at hh
    norm_num at hh
    exact hh
  have hc := (P.G.activity_from_bounds i (a := 5) (t := 8)
    (lo := 0) (hi := 3 / 20) (b := 2*allowance) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [allowance])
    (fun s hs ↦ ⟨(P.G.target_bounds i s).1,
      P.old_target_after ⟨by linarith [hs.1], hs.2⟩ (hS s ⟨hs.1.le, hs.2⟩)
        (P.old_total s ⟨by linarith [hs.1], hs.2⟩) i hi⟩)
    (fun s hs ↦ by
      simpa only [two_mul] using (abs_sub _ _).trans (add_le_add
        (P.driver s ⟨by linarith [hs.1], hs.2⟩ (.inr (.inl i)))
        (P.driver 5 (by norm_num) (.inr (.inl i)))))).2
  rw [P.nu] at hc
  have hs := (P.old_invariant 5 (by norm_num) i hi).le
  have he := exp_negative_bounds.2.2
  have hh := mul_le_mul_of_nonneg_right hs (Real.exp_pos (-3)).le
  dsimp only [referenceActivity] at hc
  norm_num [allowance] at hc
  nlinarith

/-- The finite strict outcomes, with all pulses and complete writers still
operating, follow from one bound on the original coordinate innovations. -/
def Outcome (two : Bool) (G : PhysicalGlobalData 7 1 Unit Unit) : Prop :=
  if two then (∀ t ∈ Icc (5 : ℝ) 8, ∀ i : Fin 7, i.val < 5 →
      1 / 50 < mindActivity (G.state t) i) ∧
      (∀ i : Fin 7, 5 ≤ i.val → mindActivity (G.state 8) i < 1 / 5)
  else (∀ t ∈ Icc (0 : ℝ) 8, newTotal (G.state t) < 201 / 10000) ∧
      (∀ i : Fin 7, i.val < 5 → mindActivity (G.state 1) i < 1 / 100)

theorem Path.outcome {two : Bool} (P : Path noise two) : Outcome two P.G := by
  cases two
  · exact ⟨P.one_invariant, P.one_returns⟩
  · exact ⟨P.two_sustains, P.two_old_loss⟩

end
end MindFormal.A630MenuSearch.Launch
