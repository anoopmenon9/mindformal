import MindFormal.Tools.A617Transaction.HeldGaussian
set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Transaction.HeldGaussian
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- Full covariance contraction, including distinct entering kinds and
horizons. No diagonalization of the entering bank is made. -/
theorem entering_covariance {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (v : Ω → I → ℝ)
    (hv : HasGaussianLaw v μ) (c : I → ℝ) :
    (∫ ω, ∑ i, c i*v ω i ∂μ)=∑ i, c i*(∫ ω, v ω i ∂μ) ∧
    Var[fun ω ↦ ∑ i, c i*v ω i; μ]=
      ∑ i, ∑ j, c i*c j*cov[fun ω ↦ v ω i,fun ω ↦ v ω j; μ] := by
  have hL (i : I) : MemLp (fun ω ↦ v ω i) 2 μ :=
    (hv.map_fun (ContinuousLinearMap.proj i)).memLp_two
  constructor
  · rw [integral_finsetSum _ (fun i _ ↦ ((hL i).integrable (by norm_num)).const_mul (c i))]
    exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
  · rw [variance_fun_sum (fun i ↦ (hL i).const_mul (c i))]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [covariance_const_mul_left,covariance_const_mul_right]
    ring

end
end MindFormal.A617Transaction.HeldGaussian
