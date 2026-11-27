import MindFormal.Tools.A699Shared.InitialLift
import MindFormal.Tools.A630TwoRaces.Moving
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ReflectedOU

def linearPath (H c : ℝ) : C(HorizonTime H, ℝ) := ⟨fun t ↦ c * t, by fun_prop⟩

theorem lift_linearPath {H : ℝ} (hH : 0 ≤ H) {ν : ℝ} (hν : ν ≠ 0)
    (c : ℝ) (t : HorizonTime H) :
    lift hH ν (linearPath H c) t = c / ν * (Real.exp (ν * t) - 1) := by
  let F : ℝ → ℝ := fun s ↦ c * s * Real.exp (ν * s) - c / ν * (Real.exp (ν * s) - 1)
  have hd (s : ℝ) : HasDerivAt F (ν * Real.exp (ν * s) * (c * s)) s := by
    have he := ((hasDerivAt_id s).const_mul ν).exp
    apply ((((hasDerivAt_id s).const_mul c).mul he).sub
      ((he.sub_const 1).const_mul (c / ν))).congr_deriv
    dsimp only [id_eq]
    field_simp
    ring
  have hc : Continuous (fun s : ℝ ↦ ν * Real.exp (ν * s) * (c * s)) := by fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    (hc.intervalIntegrable 0 (t : ℝ))
  have he : (∫ s in (0 : ℝ)..(t : ℝ), ν * Real.exp (ν * s) *
      (linearPath H c).IccExtend hH s) =
      ∫ s in (0 : ℝ)..(t : ℝ), ν * Real.exp (ν * s) * (c * s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le t.property.1] at hs
    let r : HorizonTime H := ⟨s, hs.1, hs.2.trans t.property.2⟩
    dsimp only
    rw [show (linearPath H c).IccExtend hH s = linearPath H c r from
      Set.IccExtend_val hH (linearPath H c) r]
    rfl
  change Real.exp (ν * t) * (c * t) - _ = _
  rw [he, hi]
  dsimp only [F]
  simp only [mul_zero, Real.exp_zero, sub_self, sub_zero]
  ring

end
end MindFormal.A699Shared
