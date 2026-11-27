import MindFormal.Tools.A617Judgment.EpisodeResolventAlgebra
import Mathlib
set_option linter.style.header false

/-! The fast-activity limit used only for choosing finite averaged
parameters. It is never substituted for an actual noisy state. -/
namespace MindFormal.A617Judgment.Episodes.Generator
noncomputable section
open Matrix Filter
open scoped Topology
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem resolvent_scaled (G : Generator I) {z : ℝ} (hz : 0 < z) :
    G.resolvent z = (1-z⁻¹ • G.Q)⁻¹ := by
  have hz' := ne_of_gt hz
  let : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz')
  have he : (1 : Matrix I I ℝ)-z⁻¹ • G.Q = z⁻¹ • G.shifted z := by
    rw [G.shifted_eq_smul,smul_sub,smul_smul,inv_mul_cancel₀ hz',one_smul]
  rw [he,Matrix.inv_smul (G.shifted z) z⁻¹
    (isUnit_iff_ne_zero.mpr (G.shifted_det_ne_zero hz))]
  simp only [invOf_eq_inv,inv_inv,resolvent]

theorem tendsto_resolvent_fast (G : Generator I) :
    Tendsto G.resolvent atTop (𝓝 (1 : Matrix I I ℝ)) := by
  have hzero : Tendsto (fun z : ℝ ↦ 1-z⁻¹ • G.Q) atTop (𝓝 (1 : Matrix I I ℝ)) := by
    simpa only [zero_smul,sub_zero] using
      ((tendsto_const_nhds (x := (1 : Matrix I I ℝ))).sub
        ((tendsto_inv_atTop_zero : Tendsto (fun z : ℝ ↦ z⁻¹) atTop (𝓝 0)).smul_const G.Q))
  have hi : ContinuousAt (Inv.inv : Matrix I I ℝ → Matrix I I ℝ) 1 := by
    apply continuousAt_matrix_inv
    simp only [Matrix.det_one]
    simpa only [Ring.inverse_eq_inv'] using
      (continuousAt_inv₀ (show (1 : ℝ) ≠ 0 by norm_num))
  have ht := hi.tendsto.comp hzero
  simp only [inv_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  exact (G.resolvent_scaled hz).symm

end
end MindFormal.A617Judgment.Episodes.Generator
