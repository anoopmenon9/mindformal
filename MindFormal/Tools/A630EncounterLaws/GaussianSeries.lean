import MindFormal.Tools.A630EncounterLaws.GaussianDynamics
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630EncounterLaws
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Topology NNReal ENNReal RealInnerProductSpace
attribute [local instance] Classical.decEq Classical.propDecidable

variable {L Ω : Type*} [Fintype L] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- The retained innovation series converges almost surely. This uses
the actual Gaussian first moments and a geometric bound, not a supplied
stationary state or a desired convergence assumption. Independence is
unnecessary for this convergence step. -/
theorem gaussian_series_summable {ρ : L → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    (hρ1 : ∀ i, ρ i<1) {Q : Matrix L L ℝ}
    (Z : ℕ → Ω → EuclideanSpace ℝ L)
    (hZ : ∀ k, HasLaw (Z k) (multivariateGaussian 0 Q) μ) :
    ∀ᵐ ω ∂μ, Summable (fun k ↦ modeScale (fun i ↦ ρ i^k) (Z k ω)) := by
  have hs (i : L) : ∀ᵐ ω ∂μ, Summable (fun k ↦ ρ i^k*Z k ω i) := by
    have he (k : ℕ) : eLpNorm (fun ω ↦ Z k ω i) 1 μ=
        eLpNorm (fun x : EuclideanSpace ℝ L ↦ x i) 1 (multivariateGaussian 0 Q) := by
      rw [← (hZ k).map_eq,eLpNorm_map_measure (by fun_prop) (hZ k).aemeasurable]
      rfl
    have hfinite : eLpNorm (fun x : EuclideanSpace ℝ L ↦ x i) 1
        (multivariateGaussian 0 Q) ≠ ∞ := by
      have hG : HasGaussianLaw (fun x : EuclideanSpace ℝ L ↦ x i)
          (multivariateGaussian 0 Q) :=
        (IsGaussian.hasGaussianLaw_id).map_fun (EuclideanSpace.proj i)
      exact (hG.memLp (by simp : (1:ℝ≥0∞) ≠ ∞)).eLpNorm_lt_top.ne
    have hnorm (k : ℕ) : eLpNorm (fun ω ↦ ρ i^k*Z k ω i) 1 μ=
        (ENNReal.ofReal (ρ i))^k*
          eLpNorm (fun x : EuclideanSpace ℝ L ↦ x i) 1 (multivariateGaussian 0 Q) := by
      change eLpNorm ((ρ i^k) • (fun ω ↦ Z k ω i)) 1 μ=_
      rw [eLpNorm_const_smul,he,enorm_pow,Real.enorm_eq_ofReal (hρ i)]
    have ht : (∑' k, eLpNorm (fun ω ↦ ρ i^k*Z k ω i) 1 μ) ≠ ∞ := by
      simp_rw [hnorm]
      rw [ENNReal.tsum_mul_right,ENNReal.tsum_geometric]
      apply ENNReal.mul_ne_top _ hfinite
      apply ENNReal.inv_ne_top.mpr
      exact (tsub_pos_iff_lt.mpr (ENNReal.ofReal_lt_one.mpr (hρ1 i))).ne'
    filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top (le_refl (1:ℝ≥0∞)) ht] with ω hω
    exact hω.of_norm
  filter_upwards [ae_all_iff.mpr hs] with ω hω
  have hh : Summable (fun k ↦ fun i ↦ ρ i^k*Z k ω i) := Pi.summable.mpr hω
  exact ((EuclideanSpace.equiv L ℝ).symm.toContinuousLinearMap.hasSum hh.hasSum).summable

/-- A finite independent Gaussian innovation sum, with an arbitrary
diagonal coefficient at each time. The complete covariance is computed,
including all cross-mode entries. -/
theorem finite_gaussian_modes (c : ℕ → L → ℝ) {Q : Matrix L L ℝ}
    (hQ : Q.PosSemidef) (Z : ℕ → Ω → EuclideanSpace ℝ L)
    (hZ : ∀ k, HasLaw (Z k) (multivariateGaussian 0 Q) μ)
    (independent : iIndepFun Z μ) (n : ℕ) :
    HasLaw (fun ω ↦ ∑ k ∈ Finset.range n,modeScale (c k) (Z k ω))
      (multivariateGaussian 0 (∑ k ∈ Finset.range n,covarianceTerm (c k) Q 1)) μ := by
  let W := fun k ω ↦ modeScale (c k) (Z k ω)
  have hW (k : ℕ) : AEMeasurable (W k) μ :=
    (modeScale (c k)).measurable.comp_aemeasurable (hZ k).aemeasurable
  have hi : iIndepFun W μ := independent.comp _ (fun _ ↦ by fun_prop)
  refine ⟨Finset.aemeasurable_fun_sum (Finset.range n) (fun k _ ↦ hW k),?_⟩
  apply Measure.ext_of_charFun
  funext t
  rw [congrFun ((hi.restrict (Finset.range n)).charFun_map_fun_finsetSum_eq_prod
    (fun k _ ↦ hW k)) t]
  have he (k : ℕ) : charFun (μ.map (W k)) t=
      Complex.exp (-(t ⬝ᵥ covarianceTerm (c k) Q 1 *ᵥ t:ℝ)/2) := by
    have hm := (hasLaw_map ((modeScale (c k)).measurable.aemeasurable)).comp (hZ k)
    change charFun (μ.map (modeScale (c k) ∘ Z k)) t=_
    rw [hm.map_eq,charFun_modeScale,charFun_multivariateGaussian hQ,
      inner_zero_right,Complex.ofReal_zero,zero_mul,zero_sub,quadratic_modeScale]
    simp only [neg_div]
  simp only [Finset.prod_apply,he]
  have hS : (∑ k ∈ Finset.range n,covarianceTerm (c k) Q 1).PosSemidef :=
    posSemidef_sum _ (fun k _ ↦ hQ.mul_mul_conjTranspose_same _)
  rw [← Complex.exp_sum,charFun_multivariateGaussian hS]
  congr 1
  simp only [inner_zero_right,Complex.ofReal_zero,zero_mul,zero_sub,
    Matrix.sum_mulVec,dotProduct_sum]
  push_cast
  simp only [neg_div,Finset.sum_neg_distrib,Finset.sum_div]

set_option maxHeartbeats 800000 in
-- The vector characteristic-function limit elaborates several nested finite sums.
/-- The limit series has the constructed stationary joint Gaussian law. -/
theorem gaussian_series_law {ρ : L → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    (hρ1 : ∀ i, ρ i<1) {Q : Matrix L L ℝ} (hQ : Q.PosSemidef)
    (Z : ℕ → Ω → EuclideanSpace ℝ L)
    (hZ : ∀ k, HasLaw (Z k) (multivariateGaussian 0 Q) μ)
    (independent : iIndepFun Z μ) :
    HasLaw (fun ω ↦ ∑' k,modeScale (fun i ↦ ρ i^k) (Z k ω))
      (multivariateGaussian 0 (retainedCov ρ Q)) μ := by
  let W := fun k ω ↦ modeScale (fun i ↦ ρ i^k) (Z k ω)
  have hW (k : ℕ) : AEMeasurable (W k) μ :=
    (modeScale (fun i ↦ ρ i^k)).measurable.comp_aemeasurable (hZ k).aemeasurable
  have hsum : AEStronglyMeasurable (fun ω ↦ ∑' k,W k ω) μ :=
    AEStronglyMeasurable.tsum (fun k ↦ (hW k).aestronglyMeasurable)
  refine ⟨hsum.aemeasurable,?_⟩
  apply Measure.ext_of_charFun
  funext t
  have hlim := gaussian_series_summable hρ hρ1 Z hZ
  let f := BoundedContinuousFunction.innerProbChar t
  have hpartial (n : ℕ) : AEMeasurable (fun ω ↦ ∑ k ∈ Finset.range n,W k ω) μ :=
    Finset.aemeasurable_fun_sum _ (fun k _ ↦ hW k)
  have hd := tendsto_integral_of_dominated_convergence (fun _ : Ω ↦ (1:ℝ))
    (F:=fun n ω ↦ f (∑ k ∈ Finset.range n,W k ω))
    (f:=fun ω ↦ f (∑' k,W k ω))
    (fun n ↦ (f.continuous.measurable.comp_aemeasurable (hpartial n)).aestronglyMeasurable)
    (integrable_const _) (fun _ ↦ .of_forall (fun _ ↦ by
      simp [f,BoundedContinuousFunction.innerProbChar_apply,Complex.norm_exp]))
    (hlim.mono (fun ω hω ↦ f.continuous.tendsto _ |>.comp hω.hasSum.tendsto_sum_nat))
  have hc : Tendsto (fun n ↦ ∑ k ∈ Finset.range n,covarianceTerm ρ Q k) atTop
      (𝓝 (retainedCov ρ Q)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    simpa only [Matrix.sum_apply] using (retainedCov_series hρ hρ1 Q i j).tendsto_sum_nat
  have hf : Continuous (fun S : Matrix L L ℝ ↦
      Complex.exp (-(t ⬝ᵥ S *ᵥ t:ℝ)/2)) := by fun_prop
  have ht := hf.continuousAt.tendsto.comp hc
  have he (n : ℕ) : (∫ ω,f (∑ k ∈ Finset.range n,W k ω) ∂μ)=
      Complex.exp (-(t ⬝ᵥ (∑ k ∈ Finset.range n,covarianceTerm ρ Q k) *ᵥ t:ℝ)/2) := by
    have hl := finite_gaussian_modes (fun k i ↦ ρ i^k) hQ Z hZ independent n
    have hs : (∑ k ∈ Finset.range n,covarianceTerm (fun i ↦ ρ i^k) Q 1)=
        ∑ k ∈ Finset.range n,covarianceTerm ρ Q k := by
      apply Finset.sum_congr rfl
      intro k _
      ext i j
      simp [covarianceTerm_apply,mul_pow]
    have hS : (∑ k ∈ Finset.range n,covarianceTerm (fun i ↦ ρ i^k) Q 1).PosSemidef :=
      posSemidef_sum _ (fun k _ ↦ hQ.mul_mul_conjTranspose_same _)
    calc
      _ = ∫ x,f x ∂(multivariateGaussian 0
          (∑ k ∈ Finset.range n,covarianceTerm (fun i ↦ ρ i^k) Q 1)) :=
        hl.integral_comp f.continuous.aestronglyMeasurable
      _ = _ := by
        rw [← charFun_eq_integral_innerProbChar,charFun_multivariateGaussian hS,hs]
        simp [neg_div]
  have hid := tendsto_nhds_unique hd (by simpa only [he,Function.comp_def] using ht)
  rw [charFun_apply,integral_map hsum.aemeasurable (by fun_prop),
    charFun_multivariateGaussian (retainedCov_positive hρ hρ1 hQ)]
  simpa only [f,BoundedContinuousFunction.innerProbChar_apply,inner_zero_right,
    Complex.ofReal_zero,zero_mul,zero_sub,neg_div] using hid

end
end MindFormal.A630EncounterLaws
