import MindFormal.Equations.A881AcquiredRoutes.QueryBounds
import Mathlib.Topology.MetricSpace.Contracting
set_option linter.style.header false

/-! The algebraic rest is constructed on the complete maximum norm
space, with the full normalized, clipped and self-including target. -/
namespace MindFormal.A881MovingReturn
noncomputable section
open Set A881AcquiredRoutes
open scoped BigOperators

variable {N : ℕ}

def bankL (p : ActivityParameters) (G : Fin N → Fin N → ℝ) : ℝ :=
  (N + 1) * rowSumNorm G / p.σ

theorem bankL_nonnegative (p : ActivityParameters) (G : Fin N → Fin N → ℝ) :
    0 ≤ bankL p G := div_nonneg (mul_nonneg (by positivity) (norm_nonneg _)) p.σ_pos.le

theorem target_contracting (p : ActivityParameters) (G : Fin N → Fin N → ℝ)
    (hL : bankL p G < 1) (e : Fin N → ℝ) :
    ContractingWith ⟨bankL p G, bankL_nonnegative p G⟩ (queryTarget p.σ p.g G e) := by
  refine ⟨hL, LipschitzWith.of_dist_le_mul (fun x y => ?_)⟩
  rw [dist_eq_norm, dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (bankL_nonnegative p G) (norm_nonneg _))).mpr
  intro i
  exact queryTarget_contraction p.σ_pos (norm_nonneg (x - y)) G e x y
    (fun j => norm_le_pi_norm (x - y) j) i

def rest (p : ActivityParameters) (G : Fin N → Fin N → ℝ)
    (hL : bankL p G < 1) (e : Fin N → ℝ) : Fin N → ℝ :=
  (target_contracting p G hL e).fixedPoint _

theorem rest_equation (p : ActivityParameters) (G : Fin N → Fin N → ℝ)
    (hL : bankL p G < 1) (e : Fin N → ℝ) :
    queryTarget p.σ p.g G e (rest p G hL e) = rest p G hL e :=
  (target_contracting p G hL e).fixedPoint_isFixedPt

theorem rest_unique (p : ActivityParameters) (G : Fin N → Fin N → ℝ)
    (hL : bankL p G < 1) (e r : Fin N → ℝ)
    (hr : queryTarget p.σ p.g G e r = r) : r = rest p G hL e :=
  (target_contracting p G hL e).fixedPoint_unique hr

theorem target_input_error (p : ActivityParameters) (G : Fin N → Fin N → ℝ)
    (e f x : Fin N → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (he : ∀ i, |e i - f i| ≤ D) (i : Fin N) :
    |queryTarget p.σ p.g G e x i - queryTarget p.σ p.g G f x i| ≤ (N + 1) * D / p.σ := by
  apply queryTarget_raw_bound p.σ_pos hD
  intro j
  simpa only [add_sub_add_right_eq_sub] using he j

theorem rest_input_lipschitz (p : ActivityParameters) (G : Fin N → Fin N → ℝ)
    (hL : bankL p G < 1) (e f : Fin N → ℝ) :
    ‖rest p G hL e - rest p G hL f‖ ≤
      ((N + 1) * ‖e - f‖ / p.σ) / (1 - bankL p G) := by
  have hh := (target_contracting p G hL e).dist_fixedPoint_fixedPoint_of_dist_le'
    (queryTarget p.σ p.g G f) (rest_equation p G hL e) (rest_equation p G hL f)
    (C := (N + 1) * ‖e - f‖ / p.σ) (by
      intro x
      rw [dist_eq_norm]
      apply (pi_norm_le_iff_of_nonneg
        (div_nonneg (mul_nonneg (by positivity) (norm_nonneg _)) p.σ_pos.le)).mpr
      intro i
      exact target_input_error p G e f x (norm_nonneg _)
        (fun j => norm_le_pi_norm (e - f) j) i)
  exact hh

theorem rest_zero_input (p : ActivityParameters) (G : Fin N → Fin N → ℝ)
    (hL : bankL p G < 1) : rest p G hL 0 = 0 := by
  apply (rest_unique p G hL 0 0 ?_).symm
  ext i
  simp [queryTarget, normalizedTarget, pool, max_eq_right (neg_nonpos.mpr p.g_pos.le)]

end
end MindFormal.A881MovingReturn
