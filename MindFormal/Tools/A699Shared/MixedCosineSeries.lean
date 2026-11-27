import MindFormal.Tools.BrownianAbsorption.Series
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Filter Topology BrownianAbsorption
open scoped BigOperators

def mixedCosineTerm (a θ : ℝ) (j : ℕ) : ℝ :=
  (-1 : ℝ) ^ j * magnitude a j * Real.cos ((2 * (j : ℝ) + 1) * θ)

/-- The Neumann-at-zero, Dirichlet-at-length series, allowing every
entering position. Its identification with reflected passage is separate;
this module proves convergence and the printed numerical error bounds. -/
def mixedCosineSeries (a θ : ℝ) : ℝ := (4 / Real.pi) * ∑' j, mixedCosineTerm a θ j

theorem mixedCosineTerm_norm_le (a θ : ℝ) (j : ℕ) :
    ‖mixedCosineTerm a θ j‖ ≤ magnitude a j := by
  simp only [mixedCosineTerm, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul, Real.norm_eq_abs, abs_of_pos (magnitude_pos a j)]
  exact mul_le_of_le_one_right (magnitude_pos a j).le (Real.abs_cos_le_one _)

/-- Absolute convergence at every positive time, uniformly in the
entering position through an explicit position-independent majorant. -/
theorem summable_mixedCosine {a : ℝ} (ha : 0 < a) (θ : ℝ) :
    Summable (mixedCosineTerm a θ) :=
  (summable_magnitude ha).of_norm_bounded (mixedCosineTerm_norm_le a θ)

theorem mixedCosineSeries_zero (a : ℝ) : mixedCosineSeries a 0 = survivalSeries a := by
  simp [mixedCosineSeries, mixedCosineTerm, survivalSeries]

theorem magnitude_step (a : ℝ) (j : ℕ) :
    magnitude a (j + 1) ≤ magnitude a j * Real.exp (-8 * a * ((j : ℝ) + 1)) := by
  have hj : 0 < 2 * (j : ℝ) + 1 := by positivity
  have hd : 2 * (j : ℝ) + 1 ≤ 2 * ((j + 1 : ℕ) : ℝ) + 1 := by norm_num
  unfold magnitude
  calc
    _ ≤ Real.exp (-((2 * ((j + 1 : ℕ) : ℝ) + 1) ^ 2) * a) /
        (2 * (j : ℝ) + 1) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le hj hd
    _ = _ := by
      rw [div_mul_eq_mul_div, ← Real.exp_add]
      congr 2
      push_cast
      ring

/-- The tail from J has the geometric ratio printed in RC7.6. -/
theorem magnitude_tail_le {a : ℝ} (ha : 0 ≤ a) (J n : ℕ) :
    magnitude a (n + J) ≤
      magnitude a J * Real.exp (-8 * a * ((J : ℝ) + 1)) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hq : Real.exp (-8 * a * (((n + J : ℕ) : ℝ) + 1)) ≤
        Real.exp (-8 * a * ((J : ℝ) + 1)) := by
      apply Real.exp_le_exp.2
      push_cast
      nlinarith [mul_nonneg ha (Nat.cast_nonneg (α := ℝ) n)]
    calc
      _ = magnitude a (n + J + 1) := by congr 1; omega
      _ ≤ magnitude a (n + J) * Real.exp (-8 * a * (((n + J : ℕ) : ℝ) + 1)) :=
        magnitude_step a _
      _ ≤ (magnitude a J * Real.exp (-8 * a * ((J : ℝ) + 1)) ^ n) *
          Real.exp (-8 * a * ((J : ℝ) + 1)) :=
        mul_le_mul ih hq (Real.exp_pos _).le
          (mul_nonneg (magnitude_pos a J).le (pow_nonneg (Real.exp_pos _).le _))
      _ = _ := by rw [pow_succ]; ring

/-- Absolute truncation error for the full entering-position series.
The bound is RC7's evaluated geometric tail, with no root-finding or
unevaluated integral. The index J is the first omitted term, including J=0. -/
theorem mixedCosine_truncation {a : ℝ} (ha : 0 < a) (θ : ℝ) (J : ℕ) :
    |mixedCosineSeries a θ - (4 / Real.pi) *
        ∑ j ∈ Finset.range J, mixedCosineTerm a θ j| ≤
      (4 / Real.pi) * magnitude a J /
        (1 - Real.exp (-8 * a * ((J : ℝ) + 1))) := by
  let q := Real.exp (-8 * a * ((J : ℝ) + 1))
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by
    have hp : 0 < 8 * a * ((J : ℝ) + 1) := by positivity
    linarith)
  have hsum := summable_mixedCosine ha θ
  have ht : Summable (fun n ↦ mixedCosineTerm a θ (n + J)) :=
    (summable_nat_add_iff J).2 hsum
  have hbound : ‖∑' n, mixedCosineTerm a θ (n + J)‖ ≤ magnitude a J / (1 - q) := by
    calc
      _ ≤ ∑' n, magnitude a J * q ^ n :=
        (norm_tsum_le_tsum_norm ht.norm).trans (ht.norm.tsum_le_tsum
          (fun n ↦ (mixedCosineTerm_norm_le a θ (n + J)).trans (magnitude_tail_le ha.le J n))
          ((summable_geometric_of_lt_one hq0 hq1).mul_left _))
      _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]; ring
  have he := hsum.sum_add_tsum_nat_add J
  unfold mixedCosineSeries
  rw [← he, mul_add, add_sub_cancel_left, abs_mul, abs_of_pos (by positivity : 0 < 4 / Real.pi)]
  exact (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq (by dsimp [q]; ring)

/-- At zero start the alternating remainder has the sharper first-omitted
term bound, valid for every truncation parity. -/
theorem mixedCosine_zero_truncation {a : ℝ} (ha : 0 < a) (J : ℕ) :
    |mixedCosineSeries a 0 - (4 / Real.pi) *
        ∑ j ∈ Finset.range J, mixedCosineTerm a 0 j| ≤ (4 / Real.pi) * magnitude a J := by
  simp only [mixedCosineSeries, mixedCosineTerm, mul_zero, Real.cos_zero, mul_one]
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 4 / Real.pi)]
  exact mul_le_mul_of_nonneg_left
    (alternating_series_error_bound _ (magnitude_antitone ha.le) (summable_magnitude ha) J)
    (by positivity)

end
end MindFormal.A699Shared
