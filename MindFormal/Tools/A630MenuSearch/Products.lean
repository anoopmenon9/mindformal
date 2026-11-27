import MindFormal.Tools.GroupsWorld.FiniteCalculus
set_option linter.style.header false

namespace MindFormal.A630MenuSearch
noncomputable section
open GroupsWorld
open scoped BigOperators
variable {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype D]

def productRead (p q : D → E →L[ℝ] ℝ) (x : E) : ℝ :=
  ∑ d, p d x * q d x

theorem productRead_smooth (p q : D → E →L[ℝ] ℝ) :
    ContDiff ℝ 2 (productRead p q) :=
  ContDiff.sum fun d _ ↦ (p d).contDiff.mul (q d).contDiff

theorem productRead_fderiv (p q : D → E →L[ℝ] ℝ) (x : E) :
    fderiv ℝ (productRead p q) x = ∑ d, (p d x • q d + q d x • p d) := by
  apply HasFDerivAt.fderiv
  unfold productRead
  exact HasFDerivAt.fun_sum fun d _ ↦ (p d).hasFDerivAt.mul (q d).hasFDerivAt

theorem productRead_second (p q : D → E →L[ℝ] ℝ) (x : E) :
    secondFDeriv (productRead p q) x =
      ∑ d, ((p d).smulRight (q d) + (q d).smulRight (p d)) := by
  change fderiv ℝ (fun y ↦ fderiv ℝ (productRead p q) y) x = _
  simp_rw [productRead_fderiv]
  apply HasFDerivAt.fderiv
  exact HasFDerivAt.fun_sum fun d _ ↦
    ((p d).hasFDerivAt.smul_const (q d)).add ((q d).hasFDerivAt.smul_const (p d))

theorem productRead_first_apply (p q : D → E →L[ℝ] ℝ) (x h : E) :
    fderiv ℝ (productRead p q) x h = ∑ d, (p d x * q d h + q d x * p d h) := by
  rw [productRead_fderiv]
  simp only [sum_apply, add_apply, smul_apply, smul_eq_mul]

theorem productRead_second_apply (p q : D → E →L[ℝ] ℝ) (x h k : E) :
    secondFDeriv (productRead p q) x h k =
      ∑ d, (p d h * q d k + q d h * p d k) := by
  rw [productRead_second]
  simp only [sum_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_eq_mul]

end
end MindFormal.A630MenuSearch
