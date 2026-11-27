import Mathlib.Analysis.InnerProductSpace.PiL2
set_option linter.style.header false

/-! Converting a whole-path scalar budget into the Euclidean row budgets
used by CT1 C4. Interval-start increments pay both endpoints. -/

namespace MindFormal.BrownianAbsorption
noncomputable section
open scoped BigOperators

theorem euclidean_row_budget {N : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (v : Fin N → ℝ) (hv : ∀ j, |v j| ≤ b) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin N))‖ ≤ Real.sqrt N * b := by
  have hs : ∑ j, (v j) ^ 2 ≤ (N : ℝ) * b ^ 2 := by
    calc
      _ ≤ ∑ _ : Fin N, b ^ 2 := Finset.sum_le_sum fun j _ ↦ by
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hb).mpr (hv j)
      _ = _ := by simp
  have hn := EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 v)
  have hroot : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hpos : 0 ≤ Real.sqrt (N : ℝ) * b := mul_nonneg (Real.sqrt_nonneg _) hb
  have hnorm := norm_nonneg (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin N))
  change ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin N))‖ ^ 2 = ∑ j, (v j) ^ 2 at hn
  nlinarith

theorem interval_row_budget {N : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (v : ℝ → Fin N → ℝ) (a t : ℝ)
    (ha : ∀ j, |v a j| ≤ b) (ht : ∀ j, |v t j| ≤ b) :
    ‖(WithLp.toLp 2 (fun j ↦ v t j - v a j) : EuclideanSpace ℝ (Fin N))‖ ≤
      2 * Real.sqrt N * b := by
  have h := euclidean_row_budget (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hb)
    (fun j ↦ v t j - v a j) (fun j ↦ by
      have hh := (abs_sub (v t j) (v a j)).trans (add_le_add (ht j) (ha j))
      linarith)
  convert h using 1
  ring

end
end MindFormal.BrownianAbsorption
