import MindTag
import MindFormal.Tools.A617Transaction.Gaussian
import MindFormal.Tools.FiniteDecisionTests

set_option linter.style.header false

namespace MindFormal.A640Standards
noncomputable section
open Set MeasureTheory ProbabilityTheory A617Market A617Transaction FiniteDecision
open scoped NNReal BigOperators

/-- The independently declared held-probit comparison. The Gaussian is
the comparison's score error; no invariant Gaussian law for the moving
mind, frozen gain, acquisition or native convergence is asserted. -/
@[clause "19.22" 47]
theorem result_19_22_47_L641 {γ : ℝ} (hγ : 0 < γ) :
    let p := normalCDF γ
    (gaussianReal 0 1).real {z : ℝ | 0 < z+γ}=p ∧
    1/2 < p ∧ p < 1 ∧
    normalCDF (γ*(4*p-1)) > p ∧
    (3*p-(1-p)=4*p-1) ∧
    (3*p-mean (fun b : Bool ↦ if b then p else 1-p)
      (fun b ↦ if b then 3*p else 1-p)=(1-p)*(4*p-1)) ∧
    0 < (1-p)*(4*p-1) := by
  dsimp only
  let p := normalCDF γ
  have hhalf : 1/2 < p := by
    rw [← normalCDF_zero]
    exact normalCDF_strictMono hγ
  have hlt : p < 1 := by
    have hp := normalCDF_pos (-γ)
    rw [normalCDF_neg] at hp
    linarith
  refine ⟨?_,hhalf,hlt,?_,by ring,?_,mul_pos (by linarith) (by linarith)⟩
  · have hp := gaussian_positive_chance
      (gaussianReal_add_const (HasLaw.id (μ := gaussianReal 0 1)) γ)
      (by norm_num : (1 : ℝ≥0)≠0)
    simpa using hp
  · apply normalCDF_strictMono
    nlinarith
  · simp only [mean,Fintype.sum_bool,ite_true,ite_false,Bool.false_eq_true]
    ring

end
end MindFormal.A640Standards
