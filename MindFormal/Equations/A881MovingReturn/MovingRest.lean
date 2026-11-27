import MindFormal.Equations.A881MovingReturn.RestPoint
import MindFormal.Tools.A881MovingReturn.LipschitzDerivative
set_option linter.style.header false

namespace MindFormal.A881MovingReturn
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal
variable {N : ℕ}

def restSensitivity (p : ActivityParameters) (G : Fin N → Fin N → ℝ) : ℝ :=
  ((N + 1) / p.σ) / (1 - bankL p G)

theorem restSensitivity_nonnegative (p : ActivityParameters) (G : Fin N → Fin N → ℝ)
    (hL : bankL p G < 1) : 0 ≤ restSensitivity p G :=
  div_nonneg (div_nonneg (by positivity) p.σ_pos.le) (sub_pos.mpr hL).le

theorem rest_lipschitz (p : ActivityParameters) (G : Fin N → Fin N → ℝ)
    (hL : bankL p G < 1) : LipschitzWith
      ⟨restSensitivity p G, restSensitivity_nonnegative p G hL⟩ (rest p G hL) := by
  apply LipschitzWith.of_dist_le_mul
  intro e f
  rw [dist_eq_norm, dist_eq_norm]
  apply (rest_input_lipschitz p G hL e f).trans_eq
  change (N + 1) * ‖e - f‖ / p.σ / (1 - bankL p G) = restSensitivity p G * ‖e - f‖
  dsimp [restSensitivity]
  ring

theorem rest_coordinate_lipschitz (p : ActivityParameters) (G : Fin N → Fin N → ℝ)
    (hL : bankL p G < 1) (i : Fin N) : LipschitzWith
      ⟨restSensitivity p G, restSensitivity_nonnegative p G hL⟩
      (fun e => rest p G hL e i) := by
  apply LipschitzWith.of_dist_le_mul
  intro e f
  rw [Real.dist_eq, dist_eq_norm]
  exact (norm_le_pi_norm (rest p G hL e - rest p G hL f) i).trans
    (by simpa only [dist_eq_norm] using (rest_lipschitz p G hL).dist_le_mul e f)

theorem moving_rest_ac (p : ActivityParameters) (G : Fin N → Fin N → ℝ)
    (hL : bankL p G < 1) {e : ℝ → Fin N → ℝ} {H : ℝ}
    (he : AbsolutelyContinuousOnInterval e 0 H) (i : Fin N) :
    AbsolutelyContinuousOnInterval (fun t => rest p G hL (e t) i) 0 H :=
  (rest_coordinate_lipschitz p G hL i).comp_absolutelyContinuousOnInterval he

/-- The rest derivative is derived a.e. from input regularity and the
fixed-point Lipschitz estimate, including branch changes of either clip. -/
theorem moving_rest_derivative (p : ActivityParameters) (G : Fin N → Fin N → ℝ)
    (hL : bankL p G < 1) {e e' : ℝ → Fin N → ℝ} {H δ D : ℝ}
    (he : AbsolutelyContinuousOnInterval e 0 H)
    (hd : ∀ᵐ t ∂volume, t ∈ uIcc 0 H → HasDerivAt e (e' t) t ∧
      ‖e' t‖ ≤ p.σ * δ * D * Real.exp (-δ * t)) (i : Fin N) :
    ∀ᵐ t ∂volume, t ∈ uIcc 0 H →
      |deriv (fun s => rest p G hL (e s) i) t| ≤
        ((N + 1) * δ * D / (1 - bankL p G)) * Real.exp (-δ * t) := by
  filter_upwards [(moving_rest_ac p G hL he i).ae_differentiableAt, hd] with t hr he' ht
  have hh := lipschitz_derivative_bound (rest_coordinate_lipschitz p G hL i)
    (he' ht).1 (hr ht).hasDerivAt
  have hb := mul_le_mul_of_nonneg_left (he' ht).2 (restSensitivity_nonnegative p G hL)
  exact hh.trans (hb.trans_eq (by dsimp [restSensitivity]; field_simp [p.σ_pos.ne']))

end
end MindFormal.A881MovingReturn
