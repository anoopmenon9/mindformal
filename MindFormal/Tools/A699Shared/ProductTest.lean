import MindFormal.Tools.GroupsWorld.FiniteCalculus
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open GroupsWorld

/-- A two-coordinate test for a deterministic clock and a scalar state.
False is the clock coordinate and true is the physical state coordinate. -/
def productTest (g f : ℝ → ℝ) (z : Bool → ℝ) : ℝ := g (z false) * f (z true)

theorem productTest_smooth {g f : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (productTest g f) :=
  (hg.comp (ContinuousLinearMap.proj false : (Bool → ℝ) →L[ℝ] ℝ).contDiff).mul
    (hf.comp (ContinuousLinearMap.proj true : (Bool → ℝ) →L[ℝ] ℝ).contDiff)

theorem productTest_first {g f : ℝ → ℝ} (hg : Differentiable ℝ g) (hf : Differentiable ℝ f)
    (z : Bool → ℝ) (i : Bool) :
    stateFirst (productTest g f) z i =
      if i then g (z false) * deriv f (z true) else deriv g (z false) * f (z true) := by
  have hdg := (hg (z false)).hasDerivAt.comp_hasFDerivAt z
    (ContinuousLinearMap.proj false : (Bool → ℝ) →L[ℝ] ℝ).hasFDerivAt
  have hdf := (hf (z true)).hasDerivAt.comp_hasFDerivAt z
    (ContinuousLinearMap.proj true : (Bool → ℝ) →L[ℝ] ℝ).hasFDerivAt
  rw [stateFirst, show fderiv ℝ (productTest g f) z = _ from (hdg.mul hdf).fderiv]
  cases i <;> simp [stateBasis, mul_comm]

/-- Differentiating a coordinate derivative recovers the corresponding
Hessian entry. This bridges scalar test calculations to finite-row Itô. -/
theorem stateSecond_as_first {I : Type*} [Fintype I] [DecidableEq I]
    {F : (I → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) (z : I → ℝ) (i j : I) :
    stateSecond F z i j = stateFirst (fun y ↦ stateFirst F y j) z i := by
  have hd1 : ContDiff ℝ 1 (fderiv ℝ F) :=
    (contDiff_succ_iff_fderiv.mp (show ContDiff ℝ (1 + 1) F from hF)).2.2
  have hd : Differentiable ℝ (fderiv ℝ F) := hd1.differentiable (by norm_num)
  have h := (hd z).hasFDerivAt.clm_apply (hasFDerivAt_const (stateBasis j) z)
  rw [stateFirst, show fderiv ℝ (fun y ↦ stateFirst F y j) z = _ from h.fderiv]
  simp [stateSecond, secondFDeriv]

theorem productTest_second_state {g f : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hf : ContDiff ℝ 2 f) (z : Bool → ℝ) :
    stateSecond (productTest g f) z true true = g (z false) * deriv (deriv f) (z true) := by
  rw [stateSecond_as_first (productTest_smooth hg hf)]
  have he : (fun y ↦ stateFirst (productTest g f) y true) = productTest g (deriv f) := by
    funext y
    exact productTest_first (hg.differentiable (by norm_num))
      (hf.differentiable (by norm_num)) y true
  rw [he, productTest_first (hg.differentiable (by norm_num)) hf.differentiable_deriv_two]
  rfl

end
end MindFormal.A699Shared
