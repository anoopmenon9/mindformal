import MindFormal.Example.AstraCarried.BlockIdentification
import MindFormal.Example.AstraCarried.CalendarMeasurable
import MindFormal.Tools.AstraCarried.Display

set_option linter.style.header false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
variable {N : ℕ}

def blockTime (d : ℕ → ℝ) (k : ℕ) : ℝ := ∑ j ∈ Finset.range k, d j

@[simp] theorem blockTime_zero (d : ℕ → ℝ) : blockTime d 0 = 0 := by simp [blockTime]

@[simp] theorem blockTime_succ (d : ℕ → ℝ) (k : ℕ) :
    blockTime d (k + 1) = blockTime d k + d k := Finset.sum_range_succ _ _

theorem blockTime_mono (d : ℕ → ℝ) (hd : ∀ k, 0 ≤ d k) : Monotone (blockTime d) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [blockTime_succ]
  exact le_add_of_nonneg_right (hd k)

theorem blockTime_nonneg (d : ℕ → ℝ) (hd : ∀ k, 0 ≤ d k) (k : ℕ) :
    0 ≤ blockTime d k := by simpa using blockTime_mono d hd (Nat.zero_le k)

def blockDisplay (M : ℕ) (a : ℕ → Fin N → ℝ) (d : ℕ → ℝ)
    (ha : ∀ k i, 0 ≤ a k i) (hd : ∀ k, 0 ≤ d k) : Display (Fin M) N where
  start := fun k ↦ blockTime d k
  finish := fun k ↦ blockTime d (k + 1)
  level := fun k ↦ a k
  nonnegative_start := fun k ↦ by
    simpa using blockTime_mono d hd (show 0 ≤ (k : ℕ) from Nat.zero_le _)
  ordered := fun k ↦ blockTime_mono d hd (Nat.le_succ k)
  nonnegative_level := fun k i ↦ ha k i

def blockBank (P : Parameters) (a : ℕ → Fin N → ℝ) (d : ℕ → ℝ)
    (W₀ : RelationBank N) : ℕ → RelationBank N
  | 0 => W₀
  | k + 1 => heldBank P (a k) (blockBank P a d W₀ k) (d k)

theorem blockDisplay_at (M : ℕ) (a : ℕ → Fin N → ℝ) (d : ℕ → ℝ)
    (ha : ∀ k i, 0 ≤ a k i) (hd : ∀ k, 0 ≤ d k) (k : Fin M)
    {t : ℝ} (ht : t ∈ Ioc (blockTime d k) (blockTime d (k + 1))) :
    (blockDisplay M a d ha hd).signal t = a k := by
  apply Display.signal_at (blockDisplay M a d ha hd) k ht
  intro j hj hh
  rcases lt_or_gt_of_ne (show (j : ℕ) ≠ k from fun he ↦ hj (Fin.ext he)) with h | h
  · have hl := blockTime_mono d hd (Nat.succ_le_of_lt h)
    exact (not_lt_of_ge (hh.2.trans hl)) ht.1
  · have hl := blockTime_mono d hd (Nat.succ_le_of_lt h)
    exact (not_lt_of_ge (ht.2.trans hl)) hh.1

theorem blockDisplay_after (M : ℕ) (a : ℕ → Fin N → ℝ) (d : ℕ → ℝ)
    (ha : ∀ k i, 0 ≤ a k i) (hd : ∀ k, 0 ≤ d k)
    {t : ℝ} (ht : blockTime d M < t) :
    (blockDisplay M a d ha hd).signal t = 0 := by
  ext i
  apply Finset.sum_eq_zero
  intro k _
  have hh := blockTime_mono d hd (Nat.succ_le_of_lt k.2)
  exact ite_eq_right (by rintro ⟨_, hk⟩; exact (not_lt_of_ge (hk.trans hh)) ht)

/-- The finite display constructs the complete step bank from its
starting bank, identifies every block with its full affine map, and
carries that bank unchanged through the final unit blank. -/
theorem block_calendar_exists (P : Parameters) (M : ℕ)
    (a : ℕ → Fin N → ℝ) (d : ℕ → ℝ)
    (ha : ∀ k i, 0 ≤ a k i) (hd : ∀ k, 0 ≤ d k)
    (ha2 : ∀ k < M, 0 < ∑ i, a k i ^ 2) {X : ℝ} (hX : 0 ≤ X)
    (hlevels : ∀ i, (∑ k : Fin M, a k i) ≤ X) (W₀ : RelationBank N) :
    let D := blockDisplay M a d ha hd
    let T := blockTime d M + 1
    ∃ W : ℝ → RelationBank N, Continuous W ∧ W 0 = W₀ ∧
      (∀ t ∈ Icc 0 T, W t = W₀ + ∫ s in (0 : ℝ)..t,
        calendarRelation P D.signal D.signal (fun _ ↦ 0) s (W s)) ∧
      IntervalIntegrable (fun s ↦ calendarRelation P D.signal D.signal (fun _ ↦ 0) s (W s))
        volume 0 T ∧
      (∀ k ≤ M, W (blockTime d k) = blockBank P a d W₀ k) ∧
      W T = blockBank P a d W₀ M := by
  let D := blockDisplay M a d ha hd
  let T := blockTime d M + 1
  have htime (k : ℕ) : 0 ≤ blockTime d k := by
    simpa using blockTime_mono d hd (Nat.zero_le k)
  have hT : 0 ≤ T := by dsimp [T]; linarith [htime M]
  have habs (t : ℝ) (_ : t ∈ Icc 0 T) (i : Fin N) : |D.signal t i| ≤ X := by
    have h := D.signal_bounds hlevels t i
    rw [abs_of_nonneg h.1]
    exact h.2
  obtain ⟨W, hW, hW0, hWe, hWI⟩ := measurable_bank_exists P hT hX hX
    (le_rfl : (0 : ℝ) ≤ 0) D.signal D.signal (fun _ ↦ 0)
    D.signal_measurable D.signal_measurable measurable_const habs habs
    (by intro t ht i; simp) W₀
  have hprefix : ∀ k ≤ M, W (blockTime d k) = blockBank P a d W₀ k := by
    intro k
    induction k with
    | zero => intro _; simpa [blockBank] using hW0
    | succ k ih =>
      intro hk
      have hkM : k < M := by omega
      have hh := bank_block_identification P (htime k) (hd k)
        (show blockTime d k + d k ≤ T by
          rw [← blockTime_succ]
          exact (blockTime_mono d hd hk).trans (le_add_of_nonneg_right (by norm_num)))
        D.signal W hW hWI (by intro t ht; rw [hW0]; exact hWe t ht)
        (a k) (ha k) (ha2 k hkM) (by
          intro t ht
          exact blockDisplay_at M a d ha hd ⟨k, hkM⟩ (by simpa using ht))
        (d k) ⟨hd k, le_rfl⟩
      rw [blockTime_succ, hh, ih (by omega)]
      rfl
  refine ⟨W, hW, hW0, hWe, hWI, hprefix, ?_⟩
  have hh := integral_window (htime M) (by norm_num : (0 : ℝ) ≤ 1)
    (le_rfl : blockTime d M + 1 ≤ T) W _ hWI
    (by intro t ht; rw [hW0]; exact hWe t ht) 1 ⟨by norm_num, le_rfl⟩
  have hi : (∫ s in (0 : ℝ)..1,
      calendarRelation P D.signal D.signal (fun _ ↦ 0) (blockTime d M + s)
        (W (blockTime d M + s))) = 0 := by
    calc
      _ = ∫ s in (0 : ℝ)..1, (0 : RelationBank N) := by
        apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)
        intro s hs
        have he := blockDisplay_after M a d ha hd
          (show blockTime d M < blockTime d M + s by linarith [hs.1])
        change D.signal (blockTime d M + s) = 0 at he
        funext ij
        simp only [calendarRelation, he, Pi.zero_apply, mul_zero, zero_mul, add_zero]
      _ = 0 := intervalIntegral.integral_zero
  rw [hi, add_zero, hprefix M le_rfl] at hh
  exact hh

end
end MindFormal.AstraCarried
