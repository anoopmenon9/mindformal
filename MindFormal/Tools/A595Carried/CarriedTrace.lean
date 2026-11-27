import MindFormal.Tools.ActivityConvolution

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried.CT1
noncomputable section
open Set MeasureTheory

theorem filtered_derivative {x : ℝ → ℝ} (hx : Continuous x) (ρ r₀ t : ℝ) :
    HasDerivAt (expConv ρ r₀ x) (ρ*(x t-expConv ρ r₀ x t)) t := by
  have hg : Continuous (fun s ↦ Real.exp (ρ*s)*x s) := by fun_prop
  have hI := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hE := (((hasDerivAt_id t).const_mul (-ρ)).exp).mul
    ((hI.const_mul ρ).const_add r₀)
  convert hE using 1
  · rfl
  · simp only [expConv,id_eq]
    have he : Real.exp (-ρ*t)*Real.exp (ρ*t)=1 := by
      rw [← Real.exp_add]
      ring_nf
      simp
    linear_combination -(ρ*x t)*he

theorem filtered_continuous {x : ℝ → ℝ} (hx : Continuous x) (ρ r₀ : ℝ) :
    Continuous (expConv ρ r₀ x) :=
  continuous_iff_continuousAt.mpr fun t ↦ (filtered_derivative hx ρ r₀ t).continuousAt

theorem filtered_equation {x : ℝ → ℝ} (hx : Continuous x) (ρ r₀ t : ℝ) :
    expConv ρ r₀ x t = r₀+∫ s in (0 : ℝ)..t,ρ*(x s-expConv ρ r₀ x s) := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s (_ : s ∈ uIcc (0 : ℝ) t) ↦ filtered_derivative hx ρ r₀ s)
    ((continuous_const.mul (hx.sub (filtered_continuous hx ρ r₀))).intervalIntegrable 0 t)
  rw [expConv_zero] at he
  linarith

end
end MindFormal.A595Carried.CT1
