import Mathlib
set_option linter.style.header false

/-! Pure scalar PC1 calculations. The chapter bridge identifies these
expressions with the historical reference definitions by definitional equality. -/
namespace MindFormal.ChanceControls.Arithmetic
noncomputable section

def winner : Fin 3 → Fin 2 := ![0, 0, 1]

def contrastEquilibrium (pool₀ cutoff coupling support : ℝ) : ℝ :=
  if support ≤ cutoff * pool₀ then 0 else
    (-(pool₀ + cutoff * coupling) +
      Real.sqrt ((pool₀ - cutoff * coupling)^2 + 4 * coupling * support)) /
        (2 * coupling)

def responseTargets (baseline prize coupling cutoff total high low contrast : ℝ) : Fin 2 → ℝ :=
  ![max ((baseline + prize * high) / total - cutoff) 0,
    max ((baseline + prize * low + coupling * contrast) / total - cutoff) 0]

def queryTargets (baseline prize coupling cutoff : ℝ) (total contrast : Fin 3 → ℝ)
    (q : Fin 3) : Fin 2 → ℝ :=
  responseTargets baseline prize coupling cutoff (total q)
    (![5, 9 / 2, 5] q) (![9 / 2, 4, 4] q) (contrast q)

def controlPool : Fin 3 → ℝ := ![239 / 200, 237 / 200, 129 / 100]

def controlContrast (χ : ℝ) (q : Fin 3) : ℝ :=
  contrastEquilibrium (controlPool q) (1 / 10) χ
    ((6 / 5) * (![1 / 12, 1 / 12, 1 / 6] q))

def curve (ν target start t : ℝ) : ℝ :=
  target + (start - target) * Real.exp (-ν * t)

theorem target_difference (baseline prize coupling cutoff total high low contrast : ℝ)
    (hpool : 0 < total)
    (hhigh : 0 < (baseline + prize * high) / total - cutoff)
    (hlow : 0 < (baseline + prize * low + coupling * contrast) / total - cutoff) :
    responseTargets baseline prize coupling cutoff total high low contrast 0 -
      responseTargets baseline prize coupling cutoff total high low contrast 1 =
        (prize * (high - low) - coupling * contrast) / total := by
  simp only [responseTargets, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, max_eq_left hhigh.le, max_eq_left hlow.le]
  field_simp
  ring

def coupling : Fin 2 → ℝ := ![1 / 2, 1 / 10]
def contrast (z : Fin 2) : Fin 3 → ℝ := controlContrast (coupling z)
def total (z : Fin 2) (q : Fin 3) : ℝ := controlPool q + coupling z * contrast z q
def target (z : Fin 2) : Fin 3 → Fin 2 → ℝ :=
  queryTargets (1 / 5) (1 / 100) (coupling z) (1 / 10) (total z) (contrast z)
def controlWinner (z : Fin 2) (q : Fin 3) : Fin 2 := if z = 0 then winner q else 0
def scoreAllowance : ℝ := 1 / 100000

theorem contrast_bounds (z : Fin 2) :
    contrast z 0 = 0 ∧ contrast z 1 = 0 ∧
      1 / 20 < contrast z 2 ∧ contrast z 2 < 3 / 50 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 1211 by norm_num)
  have hn := Real.sqrt_nonneg (1211 : ℝ)
  have hs' := Real.sq_sqrt (show (0 : ℝ) ≤ 1074 by norm_num)
  have hn' := Real.sqrt_nonneg (1074 : ℝ)
  fin_cases z <;>
    norm_num [contrast, coupling, controlContrast, controlPool, contrastEquilibrium] <;>
    constructor <;> nlinarith

theorem contrast_nonnegative (z : Fin 2) (q : Fin 3) : 0 ≤ contrast z q := by
  obtain ⟨h0, h1, h2, _⟩ := contrast_bounds z
  fin_cases q
  · exact h0.symm.le
  · exact h1.symm.le
  · exact (by norm_num : (0 : ℝ) < 1 / 20).le.trans h2.le

theorem total_positive (z : Fin 2) (q : Fin 3) : 0 < total z q := by
  have hp : 0 < controlPool q := by fin_cases q <;> norm_num [controlPool]
  have hc : 0 ≤ coupling z := by fin_cases z <;> norm_num [coupling]
  exact add_pos_of_pos_of_nonneg hp (mul_nonneg hc (contrast_nonnegative z q))

theorem target_bounds (z : Fin 2) (q : Fin 3) (i : Fin 2) :
    2 / 25 < target z q i ∧ target z q i < 3 / 25 := by
  obtain ⟨h0, h1, h2, h3⟩ := contrast_bounds z
  have hp := total_positive z q
  fin_cases z <;> fin_cases q <;> fin_cases i <;>
    dsimp only [target, queryTargets, responseTargets] <;>
    constructor
  all_goals
    first
    | apply lt_max_of_lt_left
    | apply max_lt _ (by norm_num)
  all_goals
    dsimp only at *
    norm_num at h0 h1 h2 h3
    simp only [total, coupling, controlPool] at hp ⊢
    try simp only [h0, h1] at hp ⊢
    norm_num at hp ⊢
    first
    | rw [lt_sub_iff_add_lt, lt_div_iff₀ hp]
    | rw [sub_lt_iff_lt_add, div_lt_iff₀ hp]
  all_goals nlinarith

theorem winner_lower (z : Fin 2) (q : Fin 3) :
    9 / 100 < target z q (controlWinner z q) := by
  obtain ⟨h0, h1, h2, h3⟩ := contrast_bounds z
  have hp := total_positive z q
  fin_cases z <;> fin_cases q <;>
    dsimp only [controlWinner, winner, target, queryTargets, responseTargets] <;>
    apply lt_max_of_lt_left
  all_goals
    dsimp only at *
    norm_num at h0 h1 h2 h3
    simp only [total, coupling, controlPool] at hp ⊢
    try simp only [h0, h1] at hp ⊢
    norm_num at hp ⊢
    rw [lt_sub_iff_add_lt, lt_div_iff₀ hp]
    nlinarith

theorem strict_gap (z : Fin 2) (q : Fin 3) (j : Fin 2)
    (hj : j ≠ controlWinner z q) :
    1 / 1000 < target z q (controlWinner z q) - target z q j := by
  obtain ⟨h0, h1, h2, h3⟩ := contrast_bounds z
  have hp := total_positive z q
  have hh := target_bounds z q 0
  have hl := target_bounds z q 1
  have hd := target_difference (1 / 5) (1 / 100) (coupling z) (1 / 10)
    (total z q) (![5, 9 / 2, 5] q) (![9 / 2, 4, 4] q) (contrast z q) hp
    (by simpa [target, queryTargets, responseTargets, lt_max_iff] using
      lt_trans (by norm_num : (0 : ℝ) < 2 / 25) hh.1)
    (by simpa [target, queryTargets, responseTargets, lt_max_iff] using
      lt_trans (by norm_num : (0 : ℝ) < 2 / 25) hl.1)
  change target z q 0 - target z q 1 = _ at hd
  fin_cases z <;> fin_cases q <;> fin_cases j <;>
    dsimp only [controlWinner, winner] at hj ⊢ <;>
    try contradiction
  all_goals
    dsimp only at *
    norm_num at h0 h1 h2 h3
    simp only [total, coupling, controlPool] at hp hd ⊢
    try simp only [h0, h1] at hp hd ⊢
    norm_num at hp hd ⊢
    first
    | rw [hd, lt_div_iff₀ hp]
    | have he : target 0 2 1 - target 0 2 0 = -((1 / 100 - 1 / 2 * contrast 0 2) /
          (129 / 100 + 1 / 2 * contrast 0 2)) := by linarith [hd]
      rw [he, ← neg_div, lt_div_iff₀ hp]
  all_goals nlinarith

theorem exp_one_bound : Real.exp (-1 : ℝ) < 2 / 5 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
  norm_num [Finset.sum_range_succ] at h
  rw [Real.exp_neg]
  simpa only [one_div] using
    (one_div_lt (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 2 / 5)).mpr (by linarith)

/-- The same positive allowance fits both raised/lowered PC1.7 margins
for every query of either control, with b=1/20, rate=1 and deadline=1. -/
theorem race_margins (z : Fin 2) (q : Fin 3) :
    0 < scoreAllowance ∧ scoreAllowance < 1 / 20 ∧
    1 / 20 + scoreAllowance <
      curve 1 (target z q (controlWinner z q)) 0 1 ∧
    ∀ j, j ≠ controlWinner z q →
      (1 / 20 + scoreAllowance) * target z q j <
        (1 / 20 - scoreAllowance) * target z q (controlWinner z q) := by
  have hw := winner_lower z q
  have hu := (target_bounds z q (controlWinner z q)).2
  refine ⟨by norm_num [scoreAllowance], by norm_num [scoreAllowance], ?_, ?_⟩
  · dsimp only [curve]
    norm_num only [mul_zero, zero_mul, sub_zero, mul_one, neg_one_mul]
    have he := exp_one_bound
    dsimp only [scoreAllowance]
    nlinarith
  · intro j hj
    have hg := strict_gap z q j hj
    have hb := (target_bounds z q j).2
    dsimp only [scoreAllowance]
    nlinarith


end
end MindFormal.ChanceControls.Arithmetic
