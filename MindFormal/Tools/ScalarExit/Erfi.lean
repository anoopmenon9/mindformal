import MindFormal.Tools.ScalarExit.Scale
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.ScalarExit
noncomputable section
open Set MeasureTheory

/-- The source defines erfi by this real integral; no complex branch is used. -/
def erfi (z : ℝ) : ℝ := 2/Real.sqrt Real.pi * ∫ s in (0:ℝ)..z,Real.exp (s^2)

/-- OC1.7's printed primitive. -/
def scalePrimitive (K d z : ℝ) : ℝ :=
  Real.sqrt Real.pi/(2*Real.sqrt K)*Real.exp (-K*d^2)*erfi (Real.sqrt K*(z-d))

theorem erfi_derivative (z : ℝ) :
    HasDerivAt erfi (2/Real.sqrt Real.pi*Real.exp (z^2)) z := by
  have hc : Continuous (fun s : ℝ ↦ Real.exp (s^2)) := by fun_prop
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 z)
    (hc.stronglyMeasurableAtFilter volume (nhds z)) hc.continuousAt).const_mul _

theorem scalePrimitive_derivative {K : ℝ} (hK : 0<K) (d z : ℝ) :
    HasDerivAt (scalePrimitive K d) (density K d z) z := by
  have h := ((erfi_derivative (Real.sqrt K*(z-d))).comp z
    (((hasDerivAt_id z).sub_const d).const_mul (Real.sqrt K))).const_mul
      (Real.sqrt Real.pi/(2*Real.sqrt K)*Real.exp (-K*d^2))
  convert h using 1
  · rfl
  · dsimp only [density]
    have hπ := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hk := (Real.sqrt_pos.mpr hK).ne'
    have he : Real.exp (-K*d^2)*Real.exp ((Real.sqrt K*(z-d))^2)=
        Real.exp (K*(z^2-2*d*z)) := by
      rw [← Real.exp_add,mul_pow,Real.sq_sqrt hK.le]
      congr 1
      ring
    rw [← he]
    field_simp

/-- The explicit erfi primitive and the positive scale integral agree in
all differences, so they give exactly the same absorbing probability. -/
theorem scale_eq_primitive {K : ℝ} (hK : 0<K) (d a b : ℝ) :
    scale K d a b=scalePrimitive K d b-scalePrimitive K d a := by
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ scalePrimitive_derivative hK d x) ((density_continuous K d).intervalIntegrable a b)

theorem probability_erfi {K : ℝ} (hK : 0<K) (d a b z : ℝ) :
    probability K d a b z=(scalePrimitive K d z-scalePrimitive K d a)/
      (scalePrimitive K d b-scalePrimitive K d a) := by
  simp only [probability,scale_eq_primitive hK]

end
end MindFormal.ScalarExit
