import MindFormal.Tools.JointDeterministicGaussian
import MindFormal.Tools.ActivityConvolution
import MindFormal.Tools.ItoPartsStopped
set_option linter.style.header false

/-! Exact energy of the decaying convolution kernel on the common predictable space. -/
namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal InnerProductSpace
namespace ItoFiltration
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} [Fintype J] [IsProbabilityMeasure μ]

/-- The terminal exponential convolution kernel, extended smoothly to real times. -/
def expWeight (ν : ℝ) (H : ℝ≥0) (s : ℝ) : ℝ := Real.exp (-ν * (H - s))

theorem expWeight_predictable (ν : ℝ) (H : ℝ≥0) :
    IsStronglyPredictable ℱ (fun (s : ℝ≥0) (_ : Ω) ↦ expWeight ν H s) := by
  apply StronglyMeasurable.comp_measurable
    (show StronglyMeasurable (expWeight ν H) from
      (by unfold expWeight; fun_prop : Continuous _).stronglyMeasurable)
  exact NNReal.continuous_coe.measurable.comp predictable_fst

omit mΩ in
theorem expWeight_bound {ν : ℝ} (hν : 0 ≤ ν) (H : ℝ≥0) :
    ∀ s ∈ Icc (0 : ℝ≥0) H, ∀ _ω : Ω, |expWeight ν H s| ≤ 1 := by
  intro s hs _
  rw [expWeight, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hν) (sub_nonneg.mpr hs.2)

theorem expWeight_derivative (ν : ℝ) (H : ℝ≥0) (s : ℝ) :
    HasDerivAt (expWeight ν H) (ν * expWeight ν H s) s := by
  have hd := (((hasDerivAt_id s).const_sub (H : ℝ)).const_mul (-ν)).exp
  change HasDerivAt (fun x ↦ Real.exp (-ν * (H - x)))
    (ν * Real.exp (-ν * (H - s))) s
  simpa only [id_eq, neg_mul_neg, mul_one, mul_comm] using hd

/-- The time energy is `(1-exp(-2νH))/(2ν)`, including a zero horizon. -/
theorem expWeight_energy {ν : ℝ} (hν : 0 < ν) (H : ℝ≥0) :
    (∫ s in Ioc (0 : ℝ) H, expWeight ν H s ^ 2) =
      (1 - Real.exp (-2 * ν * H)) / (2 * ν) := by
  have he : (fun s : ℝ ↦ expWeight ν H s ^ 2) =
      fun s ↦ Real.exp (-(2 * ν) * (H - s)) := by
    funext s
    rw [expWeight, ← Real.exp_nat_mul]
    congr 1
    ring
  rw [he, ← intervalIntegral.integral_of_le H.coe_nonneg]
  have h := expKernel_integral (by positivity : 0 < 2 * ν) (H : ℝ)
  apply (eq_div_iff (by positivity : 2 * ν ≠ 0)).mpr
  rw [mul_comm]
  simpa only [neg_mul] using h

/-- The energy of joint weighted loadings is bounded by their actual row bound times
the exact deterministic time energy. The row may depend on every source and the state. -/
theorem sum_norm_expWeight_sq_le {ν : ℝ} (hν : 0 < ν) (H : ℝ≥0)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ H)) {C : ℝ}
    (hf : ∀ᵐ z ∂predMeasure ℱ μ H, ∑ j, (f j z) ^ 2 ≤ C ^ 2) :
    (∑ j, ‖mulWeightOn H (fun s (_ : Ω) ↦ expWeight ν H s)
      (expWeight_predictable ν H) (expWeight_bound hν.le H) (f j)‖ ^ 2) ≤
        C ^ 2 * ((1 - Real.exp (-2 * ν * H)) / (2 * ν)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  let g := fun j ↦ mulWeightOn H (fun s (_ : Ω) ↦ expWeight ν H s)
    (expWeight_predictable ν H) (expWeight_bound hν.le H) (f j)
  have he (j) : ‖g j‖ ^ 2 = ∫ z, (g j z) ^ 2 ∂predMeasure ℱ μ H := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have ht : Integrable (fun s : ℝ ↦ expWeight ν H s ^ 2)
      (volume.restrict (Ioc (0 : ℝ) H)) :=
    ((by unfold expWeight; fun_prop :
      Continuous (fun s : ℝ ↦ expWeight ν H s ^ 2)).intervalIntegrable (μ := volume) 0 H).1
  have hp := time_projection_preserving (μ := μ) (ℱ := ℱ) H
  have hi : Integrable (fun z : ℝ≥0 × Ω ↦ C ^ 2 * expWeight ν H z.1 ^ 2)
      (predMeasure ℱ μ H) := (hp.integrable_comp_of_integrable ht).const_mul _
  calc
    _ = ∫ z, ∑ j, (g j z) ^ 2 ∂predMeasure ℱ μ H := by
      change (∑ j, ‖g j‖ ^ 2) = _
      rw [integral_finsetSum _ (fun j _ ↦ (Lp.memLp (g j)).integrable_sq)]
      exact Finset.sum_congr rfl (fun j _ ↦ he j)
    _ ≤ ∫ z, C ^ 2 * expWeight ν H z.1 ^ 2 ∂predMeasure ℱ μ H := by
      apply integral_mono_ae
        (integrable_finsetSum _ (fun j _ ↦ (Lp.memLp (g j)).integrable_sq)) hi
      filter_upwards [hf, ae_all_iff.mpr fun j ↦
        coeFn_mulWeightOn H (fun s (_ : Ω) ↦ expWeight ν H s)
          (expWeight_predictable ν H) (expWeight_bound hν.le H) (f j)] with z hz heq
      simp_rw [show ∀ j, g j z = expWeight ν H z.1 * f j z from heq, mul_pow,
        ← Finset.mul_sum]
      nlinarith [mul_le_mul_of_nonneg_left hz (sq_nonneg (expWeight ν H z.1))]
    _ = _ := by
      rw [integral_const_mul]
      congr 1
      calc
        _ = ∫ s, expWeight ν H s ^ 2 ∂Measure.map (fun z : ℝ≥0 × Ω ↦ (z.1 : ℝ))
            (predMeasure ℱ μ H) :=
          (integral_map hp.measurable.aemeasurable
            (by rw [hp.map_eq]; exact ht.aestronglyMeasurable)).symm
        _ = _ := by rw [hp.map_eq, expWeight_energy hν H]

/-- The held loading times the decaying kernel is in time L² on every finite horizon. -/
theorem memLp_expWeight {ν : ℝ} (hν : 0 ≤ ν) (H : ℝ≥0) (a : ℝ) :
    MemLp (fun s : ℝ ↦ expWeight ν H s * a) 2 (volume.restrict (Ioc (0 : ℝ) H)) := by
  apply MemLp.of_bound (by unfold expWeight; fun_prop) |a|
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_eq_abs, abs_mul]
  have h : |expWeight ν H s| ≤ 1 := by
    rw [expWeight, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hν) (sub_nonneg.mpr hs.2)
  simpa using mul_le_mul_of_nonneg_right h (abs_nonneg a)

def expWeightLp {ν : ℝ} (hν : 0 ≤ ν) (H : ℝ≥0) (a : ℝ) :
    Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) H)) := (memLp_expWeight hν H a).toLp _

theorem expWeightLp_norm_sq {ν : ℝ} (hν : 0 < ν) (H : ℝ≥0) (a : ℝ) :
    ‖expWeightLp hν.le H a‖ ^ 2 = a ^ 2 *
      ((1 - Real.exp (-2 * ν * H)) / (2 * ν)) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  calc
    _ = ∫ s in Ioc (0 : ℝ) H, a ^ 2 * expWeight ν H s ^ 2 := by
      apply integral_congr_ae
      filter_upwards [(memLp_expWeight hν.le H a).coeFn_toLp] with s hs
      dsimp only [expWeightLp]
      rw [hs, mul_pow, mul_comm]
    _ = _ := by rw [integral_const_mul, expWeight_energy hν H]


end ItoFiltration
end
end MindFormal
