import MindFormal.Tools.ReceiptTiming.Fundamental
import Mathlib.Analysis.Normed.Module.FiniteDimension
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ReceiptTiming
open scoped BigOperators
attribute [local instance] Classical.decEq

variable {I : Type*} [Fintype I]

/-- A finite content matrix acting on the whole bank, equipped with its
induced operator norm. This preserves the chronological composition order. -/
def matrixOperator : (I → I → ℝ) →L[ℝ] ((I → ℝ) →L[ℝ] (I → ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ ContinuousLinearMap.pi fun i ↦
        ∑ j, A i j • ContinuousLinearMap.proj j
      map_add' := by
        intro A B
        ext v i
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro r A
        ext v i
        simp [Finset.mul_sum, mul_assoc] }

theorem matrixOperator_apply (A : I → I → ℝ) (v : I → ℝ) :
    matrixOperator A v = matrixApply A v := by
  ext i
  simp [matrixOperator, matrixApply]

theorem matrixOperator_compose (A B : I → I → ℝ) :
    matrixOperator (matrixCompose A B) = matrixOperator A * matrixOperator B := by
  ext v i
  simp only [mul_apply_eq_comp, matrixOperator_apply, matrixApply_compose]

theorem matrixOperator_identity : matrixOperator (matrixIdentity : I → I → ℝ) = 1 := by
  ext v i
  simp [matrixOperator_apply, matrixApply_identity]

theorem FundamentalPair.integral_U {H : ℝ} {L : ℝ → I → I → ℝ}
    (F : FundamentalPair H L) (hL : Continuous L) (t : ℝ) (ht : t ∈ Icc 0 H) :
    F.U t = matrixIdentity + ∫ s in (0 : ℝ)..t, matrixCompose (L s) (F.U s) := by
  have hU := F.continuous_U
  have hc : Continuous (fun s ↦ matrixCompose (L s) (F.U s)) := by
    unfold matrixCompose
    fun_prop
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    F.continuous_U.continuousOn
    (fun s hs ↦ hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦
      F.ode_U s ⟨hs.1, hs.2.trans_le ht.2⟩ i j)
    (hc.intervalIntegrable 0 t)
  rw [F.initial_U] at he
  rw [he]
  abel

end
end MindFormal.A699Shared
