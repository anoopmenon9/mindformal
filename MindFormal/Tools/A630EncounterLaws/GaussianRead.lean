import MindFormal.Tools.A630EncounterLaws.GaussianDynamics
import MindFormal.Tools.A630EncounterLaws.ChoiceIntegral

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630EncounterLaws
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Matrix A617Market
open scoped BigOperators Topology NNReal RealInnerProductSpace
attribute [local instance] Classical.decEq Classical.propDecidable

variable {L : Type*} [Fintype L]

def modeRead (r : L → ℝ) : StrongDual ℝ (EuclideanSpace ℝ L) :=
  ∑ i,r i • EuclideanSpace.proj i

@[simp] theorem modeRead_apply (r : L → ℝ) (x : EuclideanSpace ℝ L) :
    modeRead r x=∑ i,r i*x i := by
  simp [modeRead]

theorem modeRead_mean (r : L → ℝ) (m : EuclideanSpace ℝ L) (S : Matrix L L ℝ) :
    (∫ x,modeRead r x ∂multivariateGaussian m S)=∑ i,r i*m i := by
  calc
    _ = modeRead r (∫ x,x ∂multivariateGaussian m S) :=
      ((modeRead r).integral_comp_id_comm (μ:=multivariateGaussian m S)
        IsGaussian.integrable_id)
    _ = _ := by rw [integral_id_multivariateGaussian,modeRead_apply]

theorem modeRead_covariance (r s : L → ℝ) (m : EuclideanSpace ℝ L)
    {S : Matrix L L ℝ} (hS : S.PosSemidef) :
    cov[modeRead r,modeRead s;multivariateGaussian m S]=
      ∑ i,∑ j,r i*s j*S i j := by
  have hX (i : L) : MemLp (fun x : EuclideanSpace ℝ L ↦ x i) 2
      (multivariateGaussian m S) :=
    ((IsGaussian.hasGaussianLaw_id).map_fun (EuclideanSpace.proj i)).memLp_two
  have hr : (modeRead r : EuclideanSpace ℝ L → ℝ)=(fun x ↦ ∑ i,r i*x i) :=
    funext (modeRead_apply r)
  have hs : (modeRead s : EuclideanSpace ℝ L → ℝ)=(fun x ↦ ∑ i,s i*x i) :=
    funext (modeRead_apply s)
  rw [hr,hs]
  rw [covariance_fun_sum_fun_sum (fun i ↦ (hX i).const_mul (r i))
    (fun j ↦ (hX j).const_mul (s j))]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [covariance_const_mul_left,covariance_const_mul_right,
    covariance_eval_multivariateGaussian hS]
  ring

/-- All act scores are jointly Gaussian under the declared linear read,
including negative cost slopes and shared cross-player innovations. -/
theorem joint_read_gaussian {A : Type*} [Finite A] (r : A → L → ℝ)
    (m : EuclideanSpace ℝ L) (S : Matrix L L ℝ) :
    HasGaussianLaw (fun x a ↦ modeRead (r a) x) (multivariateGaussian m S) := by
  let : Fintype A := Fintype.ofFinite A
  let F : EuclideanSpace ℝ L →L[ℝ] (A → ℝ) :=
    ContinuousLinearMap.pi (fun a ↦ modeRead (r a))
  have hh : HasGaussianLaw (fun x ↦ F x) (multivariateGaussian m S) :=
    IsGaussian.hasGaussianLaw_id.map_fun F
  exact hh

/-- Zero cross covariances imply independent Gaussian read scores. Equal
positive read variances then give precisely the full finite-menu integral.
The independence and the variance are proved from the linear covariance
sum, rather than being inferred from private noises under shared forcing. -/
theorem independent_read_choice {C : Type*} [Fintype C] [Nonempty C] [LinearOrder C]
    (r : C → L → ℝ) (m : EuclideanSpace ℝ L) {S : Matrix L L ℝ}
    (hS : S.PosSemidef) {σ : ℝ≥0} (hs : 0<σ)
    (diagonal : ∀ a b, (∑ i,∑ j,r a i*r b j*S i j)=
      if a=b then (σ:ℝ)^2 else 0) (a : C) :
    Quantal.response ((multivariateGaussian m S).map
      (fun x c ↦ modeRead (r c) x-∑ i,r c i*m i)) (fun c ↦ ∑ i,r c i*m i) a=
      ∫ z : ℝ,gaussianPDFReal 0 1 z*
        ∏ b : {b : C // b≠a},normalCDF (z+
          ((∑ i,r a i*m i)-(∑ i,r b i*m i))/(σ:ℝ)) := by
  let γ := multivariateGaussian m S
  let X := fun a x ↦ modeRead (r a) x
  have hG := joint_read_gaussian r m S
  have hi : iIndepFun X γ := hG.iIndepFun_of_covariance_eq_zero (by
    intro a b hab
    rw [modeRead_covariance _ _ _ hS,diagonal]
    simp only [hab,↓reduceIte])
  have hm (a : C) : HasLaw (X a) (gaussianReal (∑ i,r a i*m i) (σ^2)) γ := by
    refine ⟨(modeRead (r a)).measurable.aemeasurable,?_⟩
    rw [(hG.eval a).map_eq_gaussianReal]
    congr 1
    · exact modeRead_mean _ _ _
    · rw [← covariance_self ((modeRead (r a)).measurable.aemeasurable),
        modeRead_covariance _ _ _ hS,diagonal]
      simp only [↓reduceIte,← NNReal.coe_pow,Real.toNNReal_coe]
  have hcenter (a : C) : HasLaw (fun x ↦ X a x-∑ i,r a i*m i) (gaussianReal 0 (σ^2)) γ := by
    have hh := (hasLaw_map (by fun_prop : AEMeasurable
      (fun t : ℝ ↦ t-(∑ i,r a i*m i)) (gaussianReal (∑ i,r a i*m i) (σ^2)))).fun_comp (hm a)
    have heq : (gaussianReal (∑ i,r a i*m i) (σ^2)).map
        (fun t ↦ t-(∑ i,r a i*m i))=gaussianReal 0 (σ^2) := by
      simpa only [sub_eq_add_neg,add_neg_cancel] using
        gaussianReal_map_add_const (μ:=(∑ i,r a i*m i)) (v:=σ^2) (-(∑ i,r a i*m i))
    rw [heq] at hh
    exact hh
  have hc : iIndepFun (fun a x ↦ X a x-∑ i,r a i*m i) γ :=
    hi.comp (fun a (t : ℝ) ↦ t-∑ i,r a i*m i) (fun _ ↦ by fun_prop)
  have he : γ.map (fun x c ↦ X c x-∑ i,r c i*m i)=gaussianErrors σ := by
    rw [hc.map_fun_eq_pi_map (fun a ↦ (hcenter a).aemeasurable)]
    simp_rw [(hcenter _).map_eq]
    rfl
  rw [he]
  exact gaussian_choice_integral _ hs a

end
end MindFormal.A630EncounterLaws
