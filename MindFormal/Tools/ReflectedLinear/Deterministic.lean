import MindFormal.Tools.ScalarComparison
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! A continuous nonnegative target and zero driver give the ordinary
rate-one response, including at an entering physical floor. -/
namespace MindFormal.ReflectedLinear
noncomputable section
open Set MeasureTheory

def response (q : ℝ → ℝ) (start t : ℝ) : ℝ :=
  Real.exp (-t)*(start+∫ s in (0 : ℝ)..t, Real.exp s*q s)

theorem response_zero (q : ℝ → ℝ) (start : ℝ) : response q start 0 = start := by
  simp [response]

theorem response_derivative {q : ℝ → ℝ} (hq : Continuous q) (start t : ℝ) :
    HasDerivAt (response q start) (q t-response q start t) t := by
  have hc : Continuous (fun s ↦ Real.exp s*q s) := Real.continuous_exp.mul hq
  have hi := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hh := ((hasDerivAt_neg t).exp).mul (hi.const_add start)
  apply hh.congr_deriv
  have he : Real.exp (-t)*Real.exp t = 1 := by rw [← Real.exp_add]; simp
  dsimp only [response]
  calc
    _ = -(Real.exp (-t)*(start+∫ s in (0 : ℝ)..t, Real.exp s*q s))+
      (Real.exp (-t)*Real.exp t)*q t := by ring
    _ = _ := by rw [he]; ring

theorem response_continuous {q : ℝ → ℝ} (hq : Continuous q) (start : ℝ) :
    Continuous (response q start) :=
  continuous_iff_continuousAt.mpr fun t ↦ (response_derivative hq start t).continuousAt

theorem response_nonnegative {q : ℝ → ℝ} {start t : ℝ} (hs : 0 ≤ start) (ht : 0 ≤ t)
    (hq : ∀ s ∈ Icc 0 t, 0 ≤ q s) : 0 ≤ response q start t := by
  apply mul_nonneg (Real.exp_pos _).le
  exact add_nonneg hs (intervalIntegral.integral_nonneg ht fun s hs ↦
    mul_nonneg (Real.exp_pos _).le (hq s hs))

def responsePath {H : ℝ} {q : ℝ → ℝ} (hq : Continuous q) (start : ℝ) :
    C(HorizonTime H, ℝ) :=
  ⟨fun t ↦ response q start t,(response_continuous hq start).comp continuous_subtype_val⟩

theorem response_dynamics {H : ℝ} (hH : 0 ≤ H) {q : ℝ → ℝ} (hq : Continuous q)
    {start : ℝ} (hs : 0 ≤ start) (hq0 : ∀ t ∈ Icc 0 H, 0 ≤ q t) :
    ScalarDynamics hH (responsePath (H := H) hq start) 0
      (fun s ↦ q s-(responsePath (H := H) hq start).IccExtend hH s) := by
  let y := responsePath (H := H) hq start
  have hyc : Continuous (fun s ↦ q s-y.IccExtend hH s) := hq.sub (y.IccExtend hH).continuous
  refine ⟨hyc.intervalIntegrable 0 H,⟨0,by simp,monotone_const,by simp,?_⟩,?_⟩
  · intro t
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ response_derivative hq start s)
      ((hq.sub (response_continuous hq start)).intervalIntegrable 0 (t : ℝ))
    have he : (∫ s in (0 : ℝ)..(t : ℝ), q s-y.IccExtend hH s) =
        ∫ s in (0 : ℝ)..(t : ℝ), q s-response q start s := by
      apply intervalIntegral.integral_congr
      intro s hs'
      dsimp only
      rw [uIcc_of_le t.property.1] at hs'
      let τ : HorizonTime H := ⟨s,hs'.1,hs'.2.trans t.property.2⟩
      rw [show y.IccExtend hH s = y τ from Set.IccExtend_val hH y τ]
      rfl
    rw [response_zero] at hi
    change response q start t = response q start 0+_+(0-0)+0
    rw [response_zero,he]
    linarith
  · intro t
    exact response_nonnegative hs t.property.1 (fun s hs' ↦ hq0 s ⟨hs'.1,hs'.2.trans t.property.2⟩)

/-- The floor contributes no hidden motion when the deterministic target
is nonnegative. This follows from the two scalar order comparisons. -/
theorem deterministic_identity {H : ℝ} (hH : 0 ≤ H) {q : ℝ → ℝ} (hq : Continuous q)
    (hq0 : ∀ t ∈ Icc 0 H, 0 ≤ q t) (x : C(HorizonTime H, ℝ))
    (hx : ScalarDynamics hH x 0 (fun s ↦ q s-x.IccExtend hH s)) :
    ∀ t, x t = response q (x ⟨0,le_rfl,hH⟩) t := by
  let y := responsePath (H := H) hq (x ⟨0,le_rfl,hH⟩)
  have hy := response_dynamics hH hq (hx.nonnegative ⟨0,le_rfl,hH⟩) hq0
  have hstart : x ⟨0,le_rfl,hH⟩ = y ⟨0,le_rfl,hH⟩ := (response_zero _ _).symm
  intro t
  have hxy := scalar_same_innovation_order hH x y 0 _ _ hx hy t hstart.le (by
    intro s _ hs
    change q s-x.IccExtend hH s ≤ q s-y.IccExtend hH s
    rw [show x.IccExtend hH s = x s from Set.IccExtend_val hH x s,
      show y.IccExtend hH s = y s from Set.IccExtend_val hH y s]
    linarith)
  have hyx := scalar_same_innovation_order hH y x 0 _ _ hy hx t hstart.symm.le (by
    intro s _ hs
    change q s-y.IccExtend hH s ≤ q s-x.IccExtend hH s
    rw [show x.IccExtend hH s = x s from Set.IccExtend_val hH x s,
      show y.IccExtend hH s = y s from Set.IccExtend_val hH y s]
    linarith)
  exact le_antisymm hxy hyx

end
end MindFormal.ReflectedLinear
