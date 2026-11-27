import MindFormal.Tools.GroupsWorld.LocalizedIto
import MindFormal.Tools.GroupsWorld.StochasticMean

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section
open GroupsWorld
open scoped BigOperators
attribute [local instance] Classical.decEq

variable {I D : Type*} [Fintype I] [Fintype D]

def linearForm (b : I → ℝ) : (I → ℝ) →L[ℝ] ℝ :=
  ∑ i,b i • ContinuousLinearMap.proj i

theorem linearForm_apply (b x : I → ℝ) : linearForm b x=∑ i,b i*x i := by
  simp [linearForm]

theorem linearForm_basis (b : I → ℝ) (i : I) : linearForm b (stateBasis i)=b i := by
  classical
  simp [linearForm_apply,stateBasis,Pi.single_apply,eq_comm]

def projectedSquare (Q : D → I → ℝ) (x : I → ℝ) : ℝ := ∑ k,(linearForm (Q k) x)^2

theorem projectedSquare_smooth (Q : D → I → ℝ) : ContDiff ℝ 2 (projectedSquare Q) := by
  exact ContDiff.sum fun k _ ↦ (linearForm (Q k)).contDiff.pow 2

theorem projectedSquare_fderiv (Q : D → I → ℝ) (x : I → ℝ) :
    fderiv ℝ (projectedSquare Q) x=∑ k,(2*linearForm (Q k) x) • linearForm (Q k) := by
  apply HasFDerivAt.fderiv
  unfold projectedSquare
  apply HasFDerivAt.fun_sum
  intro k _
  simpa only [two_smul,← two_mul,show 2-1=1 from rfl,pow_one] using
    ((linearForm (Q k)).hasFDerivAt.pow 2)

theorem projectedSquare_second (Q : D → I → ℝ) (x : I → ℝ) :
    secondFDeriv (projectedSquare Q) x=
      ∑ k,((2:ℝ) • linearForm (Q k)).smulRight (linearForm (Q k)) := by
  change fderiv ℝ (fun y ↦ fderiv ℝ (projectedSquare Q) y) x=_
  simp_rw [projectedSquare_fderiv]
  apply HasFDerivAt.fderiv
  apply HasFDerivAt.fun_sum
  intro k _
  exact (((linearForm (Q k)).hasFDerivAt.const_mul 2).smul_const (linearForm (Q k)))

theorem projectedSquare_first (Q : D → I → ℝ) (x : I → ℝ) (i : I) :
    stateFirst (projectedSquare Q) x i=2*∑ k,linearForm (Q k) x*Q k i := by
  rw [stateFirst,projectedSquare_fderiv]
  simp only [sum_apply,smul_apply,smul_eq_mul,
    linearForm_basis,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem projectedSquare_hessian (Q : D → I → ℝ) (x : I → ℝ) (i j : I) :
    stateSecond (projectedSquare Q) x i j=2*∑ k,Q k i*Q k j := by
  rw [stateSecond,projectedSquare_second]
  simp only [sum_apply,ContinuousLinearMap.smulRight_apply,
    smul_apply,smul_eq_mul,linearForm_basis,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem projectedSquare_drift (Q : D → I → ℝ) (x v : I → ℝ) :
    (∑ i,stateFirst (projectedSquare Q) x i*v i)=
      2*∑ k,linearForm (Q k) x*linearForm (Q k) v := by
  simp_rw [projectedSquare_first,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [linearForm_apply (Q k) v,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem sum_three_rotate {I₁ I₂ I₃ : Type*} [Fintype I₁] [Fintype I₂] [Fintype I₃]
    (f : I₁ → I₂ → I₃ → ℝ) :
    (∑ i,∑ j,∑ k,f i j k)=(∑ k,∑ i,∑ j,f i j k) := by
  calc
    _ = ∑ i,∑ k,∑ j,f i j k := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- Full projected covariance: every original cross-coordinate covariance
contributes before the square of the projected source row is taken. -/
theorem projectedSquare_covariance {J : Type*} [Fintype J]
    (Q : D → I → ℝ) (x : I → ℝ) (a : I → J → ℝ) :
    (1/2:ℝ)*(∑ i,∑ j,stateSecond (projectedSquare Q) x i j*
      (∑ source,a i source*a j source))=
      ∑ k,∑ source,(∑ i,Q k i*a i source)^2 := by
  calc
    _ = ∑ i,∑ j,∑ k,∑ source,Q k i*Q k j*a i source*a j source := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [projectedSquare_hessian]
      calc
        _ = (∑ k,Q k i*Q k j)*(∑ source,a i source*a j source) := by ring
        _ = _ := by
          rw [Finset.sum_mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          apply Finset.sum_congr rfl
          intro source _
          ring
    _ = ∑ k,∑ source,∑ i,∑ j,Q k i*Q k j*a i source*a j source := by
      rw [sum_three_rotate]
      apply Finset.sum_congr rfl
      intro k _
      exact sum_three_rotate _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro source _
      rw [pow_two,Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

end
end MindFormal.A641Awareness
