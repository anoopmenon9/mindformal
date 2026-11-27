import MindFormal.Tools.A595Carried.StationaryAffine
import MindFormal.Tools.A595Carried.LaggedTrace

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter InnerProductSpace
open scoped BigOperators Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N : ℕ} {Λ : Type*} [Fintype Λ]

theorem reciprocalLags_iff (S : Λ → StationaryTrace N μ) (γ : Λ → ℝ) :
    ReciprocalLags S γ ↔ ∀ j l,traceMomentMatrix S γ j l=traceMomentMatrix S γ l j := by
  have hl j l : Tendsto
      (fun T ↦ ∑ k,γ k*((S k).lagPartial T j l-(S k).lagPartial T l j)) atTop
      (𝓝 (traceMomentMatrix S γ j l-traceMomentMatrix S γ l j)) := by
    simpa only [traceMomentMatrix,Finset.sum_sub_distrib,mul_sub] using
      tendsto_finsetSum Finset.univ (fun k _ ↦
        ((S k).lag_limit j l |>.sub ((S k).lag_limit l j)).const_mul (γ k))
  constructor
  · intro h j l
    exact sub_eq_zero.mp (tendsto_nhds_unique (hl j l) (h j l))
  · intro h j l
    simpa only [h j l,sub_self] using hl j l

theorem matrixOperator_symmetric (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : ∀ j l,A j l=A l j) :
    ∀ x y,inner ℝ (matrixOperator A x) y=inner ℝ x (matrixOperator A y) := by
  intro x y
  change inner ℝ (A.toEuclideanLin x) y=inner ℝ x (A.toEuclideanLin y)
  simp only [Matrix.toEuclideanLin,Matrix.toLpLin_apply,
    PiLp.inner_apply,RCLike.inner_apply,
    conj_trivial,Matrix.mulVec,dotProduct,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  rw [hA l j]
  ring

theorem stationaryLoss_symmetric (S : Λ → StationaryTrace N μ) (γ : Λ → ℝ)
    (hr : ReciprocalLags S γ) (M β a : ℝ) :
    ∀ x y,inner ℝ (stationaryLoss S γ M β a x) y=
      inner ℝ x (stationaryLoss S γ M β a y) := by
  intro x y
  simp only [stationaryLoss,smul_apply,add_apply,ContinuousLinearMap.id_apply,
    inner_smul_left,inner_smul_right,inner_add_left,inner_add_right,RCLike.conj_to_real]
  rw [matrixOperator_symmetric _ ((reciprocalLags_iff S γ).mp hr)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def affinePotential (L : E →L[ℝ] E) (d z : E) : ℝ :=
  (1/2 : ℝ)*inner ℝ z (L z)-inner ℝ d z

theorem affinePotential_gradient (L : E →L[ℝ] E)
    (hs : ∀ x y,inner ℝ (L x) y=inner ℝ x (L y)) (d z : E) :
    HasGradientAt (affinePotential L d) (L z-d) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hd := (((hasFDerivAt_id z).inner ℝ L.hasFDerivAt).const_mul (1/2 : ℝ)).sub
    ((hasFDerivAt_const d z).inner ℝ (hasFDerivAt_id z))
  convert hd using 1
  · rfl
  · ext h
    change inner ℝ (L z-d) h=(1/2 : ℝ)*(inner ℝ z (L h)+inner ℝ h (L z))-
      (inner ℝ d h+inner ℝ (0 : E) z)
    rw [inner_sub_left,inner_zero_left,add_zero,← hs z h,
      real_inner_comm h (L z)]
    ring

omit [CompleteSpace E] in
theorem affinePotential_gap (L : E →L[ℝ] E)
    (hs : ∀ x y,inner ℝ (L x) y=inner ℝ x (L y)) {d center : E}
    (he : L center=d) (z : E) :
    affinePotential L d z-affinePotential L d center=
      (1/2 : ℝ)*inner ℝ (z-center) (L (z-center)) := by
  rw [← he]
  simp only [affinePotential,map_sub,inner_sub_left,inner_sub_right]
  have hcross : inner ℝ z (L center)=inner ℝ center (L z) :=
    (real_inner_comm _ _).trans (hs center z)
  rw [hs center z,hcross]
  rw [real_inner_comm (L center) center]
  ring

end
end MindFormal.A595Carried
