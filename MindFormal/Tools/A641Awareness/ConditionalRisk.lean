import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Independence.Integration

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Awareness.ConditionalRisk
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

def posterior (hm : m ≤ mΩ) (Y : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  condExpL2 ℝ ℝ hm Y

/-- The actual read's loss splits into information deficit and its distance
from the posterior of its complete retained usable record. Any extra private
target information or informative randomization must be included in `m`. -/
theorem decomposition (hm : m ≤ mΩ) (Y A : Lp ℝ 2 μ)
    (hA : AEStronglyMeasurable[m] A μ) :
    ‖Y-A‖^2=‖Y-posterior hm Y‖^2+‖A-posterior hm Y‖^2 := by
  let P := posterior hm Y
  have hP : AEStronglyMeasurable[m] P μ := aestronglyMeasurable_condExpL2 hm Y
  have horth : inner ℝ (Y-P) (P-A)=0 := by
    rw [inner_sub_left]
    have hmPA : AEStronglyMeasurable[m] (P-A : Lp ℝ 2 μ) μ :=
      (hP.sub hA).congr (Lp.coeFn_sub P A).symm
    have hh := inner_condExpL2_eq_inner_fun (𝕜:=ℝ) hm Y (P-A) hmPA
    exact sub_eq_zero.mpr hh.symm
  have hh := norm_add_sq_eq_norm_sq_add_norm_sq_real horth
  rw [sub_add_sub_cancel] at hh
  rw [norm_sub_rev P A] at hh
  simpa only [pow_two] using hh

theorem information (hm : m ≤ mΩ) (Y : Lp ℝ 2 μ) :
    ‖Y-posterior hm Y‖^2=‖Y‖^2-‖posterior hm Y‖^2 := by
  have hh := decomposition hm Y 0
    (aestronglyMeasurable_const.congr (Lp.coeFn_zero ℝ 2 μ).symm)
  simpa only [sub_zero,zero_sub,norm_neg] using (eq_sub_iff_add_eq.mpr hh.symm)

theorem norm_sq (f : Lp ℝ 2 μ) : ‖f‖^2=∫ ω,(f ω)^2 ∂μ := by
  simpa only [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs] using
    L2.inner_def (𝕜:=ℝ) f f

theorem integral_decomposition (hm : m ≤ mΩ) (Y A : Lp ℝ 2 μ)
    (hA : AEStronglyMeasurable[m] A μ) :
    (∫ ω,((Y-A) ω)^2 ∂μ)=
      (∫ ω,((Y-posterior hm Y) ω)^2 ∂μ)+
      (∫ ω,((A-posterior hm Y) ω)^2 ∂μ) := by
  simpa only [← norm_sq] using decomposition hm Y A hA

/-- Independent posterior qualities multiply. The channels may include
all repetitions for a factor, and need not be finite observation spaces. -/
theorem posterior_product_moment {D : Type*} [Fintype D]
    (q : D → Ω → ℝ) (hq : ∀ d,Measurable (q d)) (hi : iIndepFun q μ) :
    (∫ ω,(∏ d,q d ω)^2 ∂μ)=∏ d,∫ ω,(q d ω)^2 ∂μ := by
  have hind := hi.comp (fun _ (x:ℝ) ↦ x^2) (fun _ ↦ by fun_prop)
  have hh := hind.integral_fun_prod_eq_prod_integral (fun d ↦ ((hq d).pow_const 2).aestronglyMeasurable)
  simpa only [Function.comp_def,Finset.prod_pow] using hh

/-- Once posterior qualities are computed, improvement has exactly this
information-versus-execution boundary; equality gives equal total loss. -/
theorem comparison (base quality₀ quality₁ exec₀ exec₁ : ℝ) :
    base-quality₁+exec₁ < base-quality₀+exec₀ ↔
      exec₁-exec₀ < quality₁-quality₀ := by constructor <;> intro h <;> linarith

end
end MindFormal.A641Awareness.ConditionalRisk
