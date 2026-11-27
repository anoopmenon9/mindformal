import MindFormal.Tools.A881NativeBudgets.Convolution
import MindFormal.Tools.A595Carried.ConvolutionRestart
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Ring

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A881NativeBudgets
noncomputable section
open Set MeasureTheory Filter Topology

/-- Here τ = νρ. A complete visit followed by n-1 refractory slots. -/
def roundMap (τ b : ℝ) (n : ℕ) (l : ℝ) : ℝ :=
  (b + (l - b) * Real.exp (-τ)) * Real.exp (-((n : ℝ) - 1) * τ)

def roundMinimum (τ b : ℝ) (n : ℕ) : ℝ :=
  b * (Real.exp τ - 1) / (Real.exp ((n : ℝ) * τ) - 1)

def roundMultiplier (τ : ℝ) (n : ℕ) : ℝ := Real.exp (-(n : ℝ) * τ)

def roundSequence (τ b : ℝ) (n : ℕ) (l : ℝ) (k : ℕ) : ℝ :=
  roundMinimum τ b n + roundMultiplier τ n ^ k * (l - roundMinimum τ b n)

theorem round_multiplier_bounds {τ : ℝ} {n : ℕ} (hτ : 0 < τ) (hn : 0 < n) :
    0 < roundMultiplier τ n ∧ roundMultiplier τ n < 1 := by
  refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  nlinarith

/-- The source fixed point and affine multiplier are obtained from the
complete visit/wait map, not from a cap on the number of focus events. -/
theorem round_affine {τ b : ℝ} {n : ℕ} (hτ : 0 < τ) (hn : 0 < n) (l : ℝ) :
    roundMap τ b n l = roundMinimum τ b n +
      roundMultiplier τ n * (l - roundMinimum τ b n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hE : Real.exp ((n : ℝ) * τ) - 1 ≠ 0 := by
    exact ne_of_gt (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hn' hτ)))
  have hw : Real.exp (-((n : ℝ) - 1) * τ) =
      Real.exp τ / Real.exp ((n : ℝ) * τ) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  have hq : Real.exp (-(n : ℝ) * τ) = (Real.exp ((n : ℝ) * τ))⁻¹ := by
    rw [neg_mul, Real.exp_neg]
  dsimp [roundMap, roundMinimum, roundMultiplier]
  rw [hw, hq, Real.exp_neg]
  field_simp
  ring

theorem round_sequence_initial (τ b : ℝ) (n : ℕ) (l : ℝ) :
    roundSequence τ b n l 0 = l := by simp [roundSequence]

theorem round_sequence_succ {τ b : ℝ} {n : ℕ} (hτ : 0 < τ) (hn : 0 < n)
    (l : ℝ) (k : ℕ) :
    roundSequence τ b n l (k + 1) = roundMap τ b n (roundSequence τ b n l k) := by
  rw [round_affine hτ hn]
  simp only [roundSequence, pow_succ]
  ring

theorem round_sequence_limit {τ b : ℝ} {n : ℕ} (hτ : 0 < τ) (hn : 0 < n) (l : ℝ) :
    Tendsto (roundSequence τ b n l) atTop (𝓝 (roundMinimum τ b n)) := by
  have hq := round_multiplier_bounds hτ hn
  have hh := (tendsto_const_nhds (x := roundMinimum τ b n)).add
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hq.1.le hq.2).mul_const (l - roundMinimum τ b n))
  change Tendsto (fun k ↦ roundMinimum τ b n +
    roundMultiplier τ n ^ k * (l - roundMinimum τ b n)) atTop (𝓝 (roundMinimum τ b n))
  simpa only [zero_mul, add_zero] using hh

theorem round_sequence_monotone {τ b : ℝ} {n : ℕ} (hτ : 0 < τ) (hn : 0 < n) (l : ℝ) :
    (l ≤ roundMinimum τ b n → Monotone (roundSequence τ b n l)) ∧
      (roundMinimum τ b n ≤ l → Antitone (roundSequence τ b n l)) := by
  have hq := round_multiplier_bounds hτ hn
  constructor
  · intro hl
    apply monotone_nat_of_le_succ
    intro k
    dsimp [roundSequence]
    rw [pow_succ]
    have hp := pow_nonneg hq.1.le k
    nlinarith [mul_nonneg hp (sub_nonneg.mpr hq.2.le),
      mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hq.2.le)) (sub_nonneg.mpr hl)]
  · intro hl
    apply antitone_nat_of_succ_le
    intro k
    dsimp [roundSequence]
    rw [pow_succ]
    have hp := pow_nonneg hq.1.le k
    nlinarith [mul_nonneg hp (sub_nonneg.mpr hq.2.le),
      mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hq.2.le)) (sub_nonneg.mpr hl)]

/-- Repeated pre-visit maintenance is equivalent to BOTH initial preparation
and the stationary round minimum. Equality at the threshold is included. -/
theorem round_maintenance_iff {τ b a l : ℝ} {n : ℕ} (hτ : 0 < τ) (hn : 0 < n) :
    (∀ k, a ≤ roundSequence τ b n l k) ↔ a ≤ l ∧ a ≤ roundMinimum τ b n := by
  constructor
  · intro hh
    refine ⟨by simpa only [round_sequence_initial] using hh 0, ?_⟩
    exact ge_of_tendsto (round_sequence_limit hτ hn l) (Eventually.of_forall hh)
  · rintro ⟨hl, hm⟩ k
    have hq := round_multiplier_bounds hτ hn
    have hp : 0 ≤ roundMultiplier τ n ^ k := pow_nonneg hq.1.le k
    have hp1 : roundMultiplier τ n ^ k ≤ 1 := pow_le_one₀ hq.1.le hq.2.le
    dsimp [roundSequence]
    nlinarith [mul_nonneg hp (sub_nonneg.mpr hl),
      mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hm)]

def roundResourceBound (τ b a : ℝ) : ℝ :=
  Real.log (1 + (b / a) * (Real.exp τ - 1)) / τ

def roundPreparationBound (τ a xₑ : ℝ) : ℝ := 1 + Real.log (xₑ / a) / τ

/-- Natural floor is exactly max(0, integer floor), the source convention. -/
def roundMaximum (τ b a xₑ : ℝ) : ℕ :=
  ⌊min (roundResourceBound τ b a) (roundPreparationBound τ a xₑ)⌋₊

theorem round_minimum_iff_log {τ b a : ℝ} {n : ℕ}
    (hτ : 0 < τ) (hb : 0 < b) (ha : 0 < a) (hn : 0 < n) :
    a ≤ roundMinimum τ b n ↔ (n : ℝ) ≤ roundResourceBound τ b a := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hden : 0 < Real.exp ((n : ℝ) * τ) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hn' hτ))
  have hres : 0 < 1 + b / a * (Real.exp τ - 1) := by
    have ht := sub_pos.mpr (Real.one_lt_exp_iff.mpr hτ)
    positivity
  rw [roundMinimum, le_div_iff₀ hden, roundResourceBound, le_div_iff₀ hτ,
    Real.le_log_iff_exp_le hres]
  have hcancel : a * (b / a) = b := by field_simp
  have hc : a * (1 + b / a * (Real.exp τ - 1)) = a + b * (Real.exp τ - 1) := by
    calc
      _ = a + (a * (b / a)) * (Real.exp τ - 1) := by ring
      _ = _ := by rw [hcancel]
  constructor
  · intro hh
    apply (mul_le_mul_iff_right₀ ha).mp
    nlinarith only [hh, hc]
  · intro hh
    have hmul := mul_le_mul_of_nonneg_left hh ha.le
    rw [hc] at hmul
    linarith

theorem round_wait_iff_log {τ a xₑ : ℝ} (n : ℕ)
    (hτ : 0 < τ) (ha : 0 < a) (hx : a ≤ xₑ) :
    a ≤ xₑ * Real.exp (-((n : ℝ) - 1) * τ) ↔
      (n : ℝ) ≤ roundPreparationBound τ a xₑ := by
  have hx0 : 0 < xₑ / a := div_pos (ha.trans_le hx) ha
  have he : Real.exp (-((n : ℝ) - 1) * τ) =
      (Real.exp (((n : ℝ) - 1) * τ))⁻¹ := by rw [neg_mul, Real.exp_neg]
  rw [he, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  have hlog : (n : ℝ) ≤ roundPreparationBound τ a xₑ ↔
      Real.exp (((n : ℝ) - 1) * τ) ≤ xₑ / a := by
    rw [roundPreparationBound, ← sub_le_iff_le_add', le_div_iff₀ hτ,
      Real.le_log_iff_exp_le hx0]
  rw [hlog, le_div_iff₀ ha]
  ring_nf

theorem round_bound_nonnegative {τ b a xₑ : ℝ}
    (hτ : 0 < τ) (hb : 0 < b) (ha : 0 < a) (hx : a ≤ xₑ) :
    0 ≤ min (roundResourceBound τ b a) (roundPreparationBound τ a xₑ) := by
  have hres : 1 ≤ 1 + b / a * (Real.exp τ - 1) := by
    have ht := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hτ.le)
    linarith [mul_nonneg (div_nonneg hb.le ha.le) ht]
  have hprep : 1 ≤ xₑ / a := (le_div_iff₀ ha).mpr (by simpa using hx)
  apply le_min
  · exact div_nonneg (Real.log_nonneg hres) hτ.le
  · exact add_nonneg zero_le_one (div_nonneg (Real.log_nonneg hprep) hτ.le)

/-- (20.4) is the exact largest integer satisfying both resource and initial
wait inequalities; it does not assert that a native policy maximizes it. -/
theorem round_maximum_iff {τ b a xₑ : ℝ} {n : ℕ}
    (hτ : 0 < τ) (hb : 0 < b) (ha : 0 < a) (hx : a ≤ xₑ) (hn : 0 < n) :
    n ≤ roundMaximum τ b a xₑ ↔
      a ≤ roundMinimum τ b n ∧ a ≤ xₑ * Real.exp (-((n : ℝ) - 1) * τ) := by
  rw [roundMaximum, Nat.le_floor_iff (round_bound_nonnegative hτ hb ha hx), le_min_iff,
    ← round_minimum_iff_log hτ hb ha hn, ← round_wait_iff_log n hτ ha hx]

theorem round_maximum_integer (τ b a xₑ : ℝ) :
    (roundMaximum τ b a xₑ : ℤ) = max 0
      ⌊min (roundResourceBound τ b a) (roundPreparationBound τ a xₑ)⌋ := by
  rw [roundMaximum, ← Int.floor_toNat]
  by_cases h : 0 ≤ ⌊min (roundResourceBound τ b a) (roundPreparationBound τ a xₑ)⌋
  · rw [Int.toNat_of_nonneg h, max_eq_right h]
  · have hh := (lt_of_not_ge h).le
    rw [Int.toNat_of_nonpos hh, Int.natCast_zero, max_eq_left hh]

end
end MindFormal.A881NativeBudgets
