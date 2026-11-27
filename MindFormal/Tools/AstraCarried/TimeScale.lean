import MindFormal.Tools.AstraCarried.SmoothCalendar

set_option linter.style.header false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
open scoped BigOperators

theorem stepSignal_rescale {K : Type*} [Fintype K] {N : ℕ} {m : ℝ}
    (hm : 0 < m) (cut : K → ℝ) (jump : K → Fin N → ℝ) (t : ℝ) :
    Page.stepSignal (fun k ↦ cut k / m) jump t = Page.stepSignal cut jump (m * t) := by
  ext i
  unfold Page.stepSignal Page.stepJump
  apply Finset.sum_congr rfl
  intro k _
  simp only [div_lt_iff₀ hm, mul_comm t m]

theorem jumpVariation_rescale {K : Type*} [Fintype K] {N : ℕ} {m : ℝ}
    (hm : 0 < m) (cut : K → ℝ) (jump : K → Fin N → ℝ) (H : ℝ) :
    Page.jumpVariation (fun k ↦ cut k / m) jump (H / m) =
      Page.jumpVariation cut jump H := by
  simp only [Page.jumpVariation, div_lt_div_iff_of_pos_right hm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem scaled_integrable {f : ℝ → E} {H m : ℝ}
    (hi : IntervalIntegrable f volume 0 H) :
    IntervalIntegrable (fun t ↦ m • f (m * t)) volume 0 (H / m) := by
  convert (hi.comp_mul_left (c := m)).smul m using 1
  exact (zero_div m).symm

theorem scaled_integral (f : ℝ → E) (m t : ℝ) :
    (∫ s in (0 : ℝ)..t, m • f (m * s)) = ∫ s in (0 : ℝ)..(m * t), f s := by
  rw [intervalIntegral.integral_smul, intervalIntegral.smul_integral_comp_mul_left]
  simp only [mul_zero]

end
end MindFormal.AstraCarried
