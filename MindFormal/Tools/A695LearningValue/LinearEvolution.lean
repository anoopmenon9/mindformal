import MindFormal.Tools.A695LearningValue.Stable

set_option linter.style.header false
set_option linter.unusedFintypeInType false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set NormedSpace Filter
open scoped Topology

variable {I : Type*} [Fintype I]

local instance : NormedAlgebra ℝ ((I → ℂ) →L[ℂ] (I → ℂ)) :=
  NormedAlgebra.restrictScalars ℝ ℂ _

/-- The reference linear evolution has the actual affine derivative. -/
theorem affine_evolution_deriv (T : (I → ℂ) →L[ℂ] (I → ℂ)) (b y u : I → ℂ)
    (hy : T y = b) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ y + exp (s • (-T)) u)
      (b - T (y + exp (t • (-T)) u)) t := by
  have he := (hasDerivAt_exp_smul_const' (-T) t)
  have ha := ((ContinuousLinearMap.apply ℂ (I → ℂ) u).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t he
  have hh := ha.const_add y
  convert hh using 1
  · rfl
  · change b - T (y + exp (t • (-T)) u) = ((-T) * exp (t • (-T))) u
    simp only [mul_apply_eq_comp, neg_apply, map_add, hy]
    abel

/-- Uniqueness against the explicit affine evolution on every finite
interval. Only the ordinary ODE is an input to this analytic helper. Native
consumers must derive that equation from their own full writer. -/
theorem affine_evolution_unique (T : (I → ℂ) →L[ℂ] (I → ℂ)) (b y : I → ℂ)
    (hy : T y = b) (H : ℝ) (hH : 0 ≤ H) (x : ℝ → I → ℂ)
    (hc : ContinuousOn x (Icc 0 H))
    (hd : ∀ t ∈ Ico (0 : ℝ) H,
      HasDerivWithinAt x (b - T (x t)) (Ici t) t) :
    x H = y + exp ((-H : ℂ) • T) (x 0 - y) := by
  let z := fun t : ℝ ↦ y + exp (t • (-T)) (x 0 - y)
  have hz (t : ℝ) : HasDerivAt z (b - T (z t)) t :=
    affine_evolution_deriv T b y (x 0 - y) hy t
  have hz0 : z 0 = x 0 := by simp [z]
  have hbound := dist_le_of_trajectories_ODE
    (K := ‖T‖₊) (δ := 0) (v := fun (_ : ℝ) w ↦ b - T w)
    (fun _ ↦ by
      apply LipschitzWith.of_dist_le_mul
      intro u v
      simpa only [dist_sub_left] using T.lipschitzWith.dist_le_mul u v) hc hd
    (fun t _ ↦ (hz t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hz t).hasDerivWithinAt) (by rw [hz0]; simp)
    H ⟨hH, le_rfl⟩
  have hx : x H = z H := dist_le_zero.mp (by simpa only [zero_mul] using hbound)
  rw [hx]
  dsimp [z]
  have heq : (H : ℂ) • T = H • T := by
    ext v i
    simp only [smul_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [smul_neg, neg_smul, heq]

end
end MindFormal.A695LearningValue
