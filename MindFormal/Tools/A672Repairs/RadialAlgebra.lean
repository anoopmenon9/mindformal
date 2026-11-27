import MindFormal.Tools.A672Repairs.RadialCalculus
import MindFormal.Tools.GroupsWorld.TimeVariation

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A672Repairs
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld Set Filter
open scoped BigOperators NNReal
open MathFin.ItoIntegralL2 (timeMeasure)
attribute [local instance] Classical.decEq

theorem integrableOn_continuous_mul {H : ℝ≥0} {v g : ℝ≥0 → ℝ}
    (hv : IntegrableOn v (Ioc 0 H) timeMeasure) (hg : ContinuousOn g (Icc 0 H)) :
    IntegrableOn (fun s ↦ g s*v s) (Ioc 0 H) timeMeasure := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  exact hv.bdd_mul ((hg.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hC s (Ioc_subset_Icc_self hs))

theorem radial_drift {D : Type*} [Fintype D] {R : ℝ} (hR : 0 < R)
    (x d : D → ℝ) (loss force : ℝ) (hd : (∑ k,x k*d k)=-loss+force) :
    (∑ k,stateFirst (radial R) x k*d k)=
      radialWeight R (energy x)*(-2*loss+2*force) := by
  simp_rw [radial_first hR]
  calc
    _ = (2*radialWeight R (energy x))*(∑ k,x k*d k) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
    _ = _ := by rw [hd]; ring

theorem radial_covariance {D J : Type*} [Fintype D] [Fintype J]
    {R : ℝ} (hR : 0 < R) (x : D → ℝ) (σ : D → J → ℝ) :
    (1/2:ℝ)*(∑ k,∑ l,stateSecond (radial R) x k l*(∑ j,σ k j*σ l j))=
      radialWeight R (energy x)*frobenius σ-
        (2/R)*radialWeight R (energy x)*radialCross x σ := by
  have hc : radialCross x σ = ∑ k,∑ l,x k*x l*(∑ j,σ k j*σ l j) := by
    unfold radialCross
    simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [radial_second hR,sub_mul,Finset.sum_sub_distrib]
  rw [mul_sub]
  congr 1
  · unfold frobenius
    simp only [mul_ite,ite_mul,mul_one,mul_zero,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    simp only [← pow_two,← Finset.mul_sum]
    ring
  · rw [hc]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- A finite time integral inherits integrability from stationarity and
the single-time first moment, with only joint measurability added. -/
theorem stationary_joint_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (H : ℝ≥0) (f : ℝ≥0 → Ω → ℝ)
    (hm : AEStronglyMeasurable (fun z : ℝ≥0 × Ω ↦ f z.1 z.2)
      ((timeMeasure.restrict (Ioc 0 H)).prod μ))
    (h0 : Integrable (f 0) μ)
    (law : ∀ t ∈ Ioc 0 H,IdentDistrib (f t) (f 0) μ μ) :
    Integrable (fun z : ℝ≥0 × Ω ↦ f z.1 z.2)
      ((timeMeasure.restrict (Ioc 0 H)).prod μ) := by
  let : IsFiniteMeasure (timeMeasure.restrict (Ioc 0 H)) :=
    inferInstanceAs (IsFiniteMeasure (MathFin.ItoIntegralCLM.timeMeasure_T H))
  apply (integrable_prod_iff hm).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (law t ht).integrable_iff.mpr h0
  · have hnorm : (fun t ↦ ∫ ω,‖f t ω‖ ∂μ) =ᵐ[timeMeasure.restrict (Ioc 0 H)]
        fun _ ↦ ∫ ω,‖f 0 ω‖ ∂μ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact ((law t ht).comp measurable_norm).integral_eq
    exact (integrable_const _).congr hnorm.symm

end
end MindFormal.A672Repairs
