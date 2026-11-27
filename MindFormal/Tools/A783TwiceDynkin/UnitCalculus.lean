import MindFormal.Tools.GroupsWorld.FiniteCalculus
import MindFormal.Tools.GroupsWorld.SecondTaylor
set_option linter.style.header false

/-! The coordinate derivatives of a power of a scalar coordinate, `x ↦ x()ᵐ` on `Unit → ℝ`. -/

namespace MindFormal.A783TwiceDynkin
noncomputable section
open GroupsWorld

theorem unit_hasFDerivAt (m : ℕ) (x : Unit → ℝ) :
    HasFDerivAt (fun y : Unit → ℝ ↦ y () ^ m)
      (((m : ℝ) * x () ^ (m - 1)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit ↦ ℝ) ()) x :=
  (hasDerivAt_pow m (x ())).comp_hasFDerivAt x (hasFDerivAt_apply (𝕜 := ℝ) () x)

theorem unit_fderiv (m : ℕ) :
    fderiv ℝ (fun y : Unit → ℝ ↦ y () ^ m) =
      fun x ↦ ((m : ℝ) * x () ^ (m - 1)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit ↦ ℝ) () :=
  funext fun x ↦ (unit_hasFDerivAt m x).fderiv

theorem unit_basis : stateBasis () = (fun _ : Unit ↦ (1 : ℝ)) := by
  funext u
  simp [stateBasis]

theorem unit_first (m : ℕ) (x : Unit → ℝ) :
    stateFirst (fun y : Unit → ℝ ↦ y () ^ m) x () = (m : ℝ) * x () ^ (m - 1) := by
  simp only [stateFirst, unit_fderiv, unit_basis, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, mul_one]

theorem unit_second (m : ℕ) (x : Unit → ℝ) :
    stateSecond (fun y : Unit → ℝ ↦ y () ^ m) x () () =
      (m : ℝ) * ((m - 1 : ℕ) : ℝ) * x () ^ (m - 2) := by
  have hc : HasFDerivAt (fun y : Unit → ℝ ↦ (m : ℝ) * y () ^ (m - 1))
      ((m : ℝ) • ((((m - 1 : ℕ) : ℝ) * x () ^ (m - 1 - 1)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit ↦ ℝ) ())) x :=
    (unit_hasFDerivAt (m - 1) x).const_mul (m : ℝ)
  have h2 := hc.smul_const (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit ↦ ℝ) ())
  simp only [stateSecond, secondFDeriv, unit_fderiv, h2.fderiv, unit_basis,
    ContinuousLinearMap.smulRight_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, mul_one]
  rw [show m - 1 - 1 = m - 2 by omega]
  ring

theorem unit_contDiff (m : ℕ) : ContDiff ℝ 2 (fun y : Unit → ℝ ↦ y () ^ m) :=
  (contDiff_apply ℝ ℝ ()).pow m

end
end MindFormal.A783TwiceDynkin
