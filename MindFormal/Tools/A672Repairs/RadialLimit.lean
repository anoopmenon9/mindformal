import Mathlib

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A672Repairs
noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology

def energy {D : Type*} [Fintype D] (x : D → ℝ) : ℝ := ∑ k,(x k)^2
def frobenius {D J : Type*} [Fintype D] [Fintype J] (σ : D → J → ℝ) : ℝ :=
  ∑ k,∑ j,(σ k j)^2
def radialCross {D J : Type*} [Fintype D] [Fintype J] (x : D → ℝ) (σ : D → J → ℝ) : ℝ :=
  ∑ j,(∑ k,x k*σ k j)^2
def radialWeight (R v : ℝ) : ℝ := Real.exp (-v/R)
def radialGenerator (R v loss force q cross : ℝ) : ℝ :=
  radialWeight R v*(-2*loss+2*force+q)-(2/R)*radialWeight R v*cross

theorem radialCross_le {D J : Type*} [Fintype D] [Fintype J]
    (x : D → ℝ) (σ : D → J → ℝ) : radialCross x σ ≤ energy x*frobenius σ := by
  unfold radialCross energy frobenius
  calc
    _ ≤ ∑ j,(∑ k,(x k)^2)*(∑ k,(σ k j)^2) :=
      Finset.sum_le_sum fun j _ ↦ Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by rw [← Finset.mul_sum,Finset.sum_comm]

theorem radialWeight_bounds {R v : ℝ} (hR : 0 < R) (hv : 0 ≤ v) :
    0 ≤ radialWeight R v ∧ radialWeight R v ≤ 1 ∧
      (v/R)*radialWeight R v ≤ 1 := by
  refine ⟨(Real.exp_pos _).le,?_,?_⟩
  · exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hv) hR.le)
  · have hh := Real.mul_exp_neg_le_exp_neg_one (v/R)
    have he : Real.exp (-1:ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    simpa only [radialWeight,neg_div] using hh.trans he

theorem radialCorrection_bound {R v q cross : ℝ} (hR : 0 < R)
    (hv : 0 ≤ v) (hq : 0 ≤ q) (hc : 0 ≤ cross) (hcv : cross ≤ v*q) :
    0 ≤ (2/R)*radialWeight R v*cross ∧ (2/R)*radialWeight R v*cross ≤ 2*q := by
  have hw := radialWeight_bounds hR hv
  constructor
  · exact mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hR.le) hw.1) hc
  · calc
      _ ≤ (2/R)*radialWeight R v*(v*q) :=
        mul_le_mul_of_nonneg_left hcv (mul_nonneg (div_nonneg (by norm_num) hR.le) hw.1)
      _ = 2*((v/R)*radialWeight R v)*q := by ring
      _ ≤ 2*1*q := by gcongr; exact hw.2.2
      _ = _ := by ring

theorem radialGenerator_bound {R v loss force q cross : ℝ} (hR : 0 < R)
    (hv : 0 ≤ v) (hq : 0 ≤ q) (hc : 0 ≤ cross) (hcv : cross ≤ v*q) :
    |radialGenerator R v loss force q cross| ≤ 2*|loss|+2*|force|+3*q := by
  have hw := radialWeight_bounds hR hv
  have hc' := radialCorrection_bound hR hv hq hc hcv
  have hd : |-2*loss+2*force+q| ≤ 2*|loss|+2*|force|+q := by
    calc
      _ ≤ |-2*loss+2*force|+|q| := abs_add_le _ _
      _ ≤ (|-2*loss|+|2*force|)+|q| := by gcongr; exact abs_add_le _ _
      _ = _ := by rw [abs_mul,abs_mul,abs_of_nonneg hq]; norm_num
  calc
    _ ≤ |radialWeight R v*(-2*loss+2*force+q)|+|(2/R)*radialWeight R v*cross| := abs_sub _ _
    _ ≤ |-2*loss+2*force+q|+2*q := by
      rw [abs_mul,abs_of_nonneg hw.1,abs_of_nonneg hc'.1]
      exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hw.2.1) hc'.2
    _ ≤ _ := by linarith only [hd]

theorem radialGenerator_limit (v loss force q cross : ℝ) :
    Tendsto (fun k : ℕ ↦ radialGenerator (k+1) v loss force q cross) atTop
      (𝓝 (-2*loss+2*force+q)) := by
  have ht : Tendsto (fun k : ℕ ↦ (k:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hv : Tendsto (fun k : ℕ ↦ -v/((k:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have hw : Tendsto (fun k : ℕ ↦ radialWeight ((k:ℝ)+1) v) atTop (𝓝 1) := by
    simpa only [radialWeight,Real.exp_zero,Function.comp_def] using
      Real.continuous_exp.continuousAt.tendsto.comp hv
  have htwo : Tendsto (fun k : ℕ ↦ 2/((k:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  simpa only [radialGenerator,one_mul,zero_mul,sub_zero] using
    (hw.mul_const (-2*loss+2*force+q)).sub ((htwo.mul hw).mul_const cross)

/-- The only dominating moments are |aV|, |U·b| and q. The correction
vanishes by dominated convergence, without an integrable Vq or an
expectation-passage/UI assumption on the unbounded energy martingale. -/
theorem radial_stationary_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (v loss force q cross : Ω → ℝ)
    (hl : Integrable loss μ) (hf : Integrable force μ) (hq : Integrable q μ)
    (hm : ∀ R,0 < R → AEStronglyMeasurable
      (fun ω ↦ radialGenerator R (v ω) (loss ω) (force ω) (q ω) (cross ω)) μ)
    (hv : ∀ᵐ ω ∂μ,0 ≤ v ω) (hqn : ∀ᵐ ω ∂μ,0 ≤ q ω)
    (hcn : ∀ᵐ ω ∂μ,0 ≤ cross ω) (hcv : ∀ᵐ ω ∂μ,cross ω ≤ v ω*q ω)
    (cutoff : ∀ R,0 < R →
      (∫ ω,radialGenerator R (v ω) (loss ω) (force ω) (q ω) (cross ω) ∂μ)=0) :
    2*(∫ ω,loss ω ∂μ)=2*(∫ ω,force ω ∂μ)+(∫ ω,q ω ∂μ) := by
  have hdom : Integrable (fun ω ↦ 2*|loss ω|+2*|force ω|+3*q ω) μ :=
    ((hl.abs.const_mul 2).add (hf.abs.const_mul 2)).add (hq.const_mul 3)
  have hlim := tendsto_integral_of_dominated_convergence
    (fun ω ↦ 2*|loss ω|+2*|force ω|+3*q ω)
    (fun k ↦ hm ((k:ℝ)+1) (by positivity)) hdom
    (fun k ↦ by
      filter_upwards [hv,hqn,hcn,hcv] with ω hv hqn hcn hcv
      simpa only [Real.norm_eq_abs] using radialGenerator_bound (by positivity) hv hqn hcn hcv)
    (.of_forall fun ω ↦ radialGenerator_limit (v ω) (loss ω) (force ω) (q ω) (cross ω))
  have hz : (∫ ω,-2*loss ω+2*force ω+q ω ∂μ)=0 := by
    have he : (fun k : ℕ ↦ ∫ ω,
        radialGenerator ((k:ℝ)+1) (v ω) (loss ω) (force ω) (q ω) (cross ω) ∂μ)=
        fun _ ↦ (0:ℝ) := funext fun k ↦ cutoff _ (by positivity)
    rw [he] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have h1 := integral_add (hl.const_mul (-2)) (hf.const_mul 2)
  have h2 := integral_add ((hl.const_mul (-2)).add (hf.const_mul 2)) hq
  simp only [Pi.add_apply] at h1 h2
  rw [integral_const_mul,integral_const_mul] at h1
  linarith only [hz,h1,h2]

end
end MindFormal.A672Repairs
