import MindFormal.Tools.PiecewiseComparison
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
set_option linter.style.header false

/-! Scalar integrations and the telescoping finite comparison. These prove
the evaluated curves from differential equations rather than assuming them. -/
namespace MindFormal.ConditionalNewsChain
noncomputable section
open Set
open scoped BigOperators

theorem constant_of_zero_derivative {f : ℝ → ℝ} {H : ℝ} (hH : 0 ≤ H)
    (hf : ∀ t ∈ Icc 0 H, HasDerivAt f 0 t) : f H = f 0 := by
  have hb := (convex_Icc (0 : ℝ) H).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hf t ht).hasDerivWithinAt)
    (fun _ _ ↦ by simp : ∀ t ∈ Icc 0 H, ‖(0 : ℝ)‖ ≤ 0)
    (show 0 ∈ Icc (0 : ℝ) H from ⟨le_rfl, hH⟩)
    (show H ∈ Icc (0 : ℝ) H from ⟨hH, le_rfl⟩)
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using hb

theorem solve_decay {x : ℝ → ℝ} {Ω b H : ℝ} (hΩ : Ω ≠ 0) (hH : 0 ≤ H)
    (hx : ∀ t ∈ Icc 0 H, HasDerivAt x (-Ω * x t + b) t) :
    x H = x 0 * Real.exp (-Ω * H) + (b / Ω) * (1 - Real.exp (-Ω * H)) := by
  let f := fun t ↦ Real.exp (Ω * t) * (x t - b / Ω)
  have hf : ∀ t ∈ Icc 0 H, HasDerivAt f 0 t := by
    intro t ht
    have hd := (((hasDerivAt_id t).const_mul Ω).exp).mul ((hx t ht).sub_const (b / Ω))
    convert! hd using 1
    dsimp
    field_simp
    ring
  have hc := constant_of_zero_derivative hH hf
  have he : Real.exp (-Ω * H) * Real.exp (Ω * H) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  have hs : x H - b / Ω = (x 0 - b / Ω) * Real.exp (-Ω * H) := by
    calc
      x H - b / Ω = Real.exp (-Ω * H) * f H := by
        dsimp [f]
        rw [← mul_assoc, he, one_mul]
      _ = Real.exp (-Ω * H) * f 0 := by rw [hc]
      _ = (x 0 - b / Ω) * Real.exp (-Ω * H) := by simp [f, mul_comm]
  linarith

theorem sum_successive_differences (f : ℕ → ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range K, (f (k + 1) - f k)) = f K - f 0 := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, ih]; ring

theorem piecewise_constant (ν start target H t : ℝ) (ht : t ∈ Icc 0 H)
    (a : ℕ → ℝ) (K : ℕ) (ha0 : a 0 = 0) (haK : a K = H) (v : ℕ → ℝ)
    (hv : ∀ k < K, v k = target) :
    piecewiseComparison ν start a v K t = target + (start - target) * Real.exp (-ν * t) := by
  have hs : (∑ k ∈ Finset.range K, comparisonWeight ν t (a k) (a (k + 1))) =
      1 - Real.exp (-ν * t) := by
    change (∑ k ∈ Finset.range K, (Real.exp (-ν * (t - min t (a (k + 1)))) -
      Real.exp (-ν * (t - min t (a k))))) = _
    rw [sum_successive_differences (fun k ↦ Real.exp (-ν * (t - min t (a k)))) K]
    simp only [ha0, haK, min_eq_left ht.2, min_eq_right ht.1, sub_self,
      mul_zero, Real.exp_zero, sub_zero]
  unfold piecewiseComparison
  have hc : (∑ k ∈ Finset.range K, comparisonWeight ν t (a k) (a (k + 1)) * v k) =
      (∑ k ∈ Finset.range K, comparisonWeight ν t (a k) (a (k + 1))) * target := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hv k (Finset.mem_range.mp hk)]
  rw [hc, hs]
  ring

theorem decay_below {C k ε d : ℝ} (hC : 0 < C) (hk : 0 < k) (hε : 0 < ε)
    (hd : Real.log (C / ε) / k < d) : C * Real.exp (-k * d) < ε := by
  have hl : Real.log C - Real.log ε < k * d := by
    rw [Real.log_div hC.ne' hε.ne'] at hd
    have := (div_lt_iff₀ hk).mp hd
    nlinarith
  calc
    C * Real.exp (-k * d) = Real.exp (Real.log C - k * d) := by
      rw [Real.exp_sub, Real.exp_log hC, show -k * d = -(k * d) by ring, Real.exp_neg]
      rfl
    _ < Real.exp (Real.log ε) := Real.exp_lt_exp.mpr (by linarith)
    _ = ε := Real.exp_log hε

end
end MindFormal.ConditionalNewsChain
