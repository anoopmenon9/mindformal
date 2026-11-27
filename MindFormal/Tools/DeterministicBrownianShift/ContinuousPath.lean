import MindFormal.Tools.DeterministicBrownianShift.JointTranslation
import MindFormal.Tools.BrownianAbsorption.Realization
set_option linter.style.header false

/-! The deterministic finite-energy primitive and its identification with the
covariance of actual Brownian evaluations on a compact horizon. -/

namespace MindFormal.DeterministicBrownianShift.Joint
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal InnerProductSpace
open ItoFiltration MathFin.WienerIntegralL2

variable {Ω J : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : J → ℝ≥0 → Ω → ℝ}

/-- 02.20 / 03.19: integrate each actual time-L² control derivative,
starting at zero, and hold the primitive fixed after the finite horizon. -/
def primitive (H : ℝ≥0)
    (f : J → Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) (H : ℝ))))
    (j : J) (t : ℝ≥0) : ℝ := ∫ s in Ioc (0 : ℝ) (min t H : ℝ≥0), f j s

/-- 02.20 / 03.19: square-integrability on the finite horizon proves
continuity of the constructed primitive, including its constant continuation. -/
theorem continuous_primitive (H : ℝ≥0)
    (f : J → Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) (H : ℝ)))) (j : J) :
    Continuous (primitive H f j) := by
  have hi : IntegrableOn (f j) (Icc (0 : ℝ) (H : ℝ)) volume :=
    (integrableOn_Icc_iff_integrableOn_Ioc).mpr
      (MemLp.integrable (by norm_num) (Lp.memLp (f j)))
  exact (intervalIntegral.continuousOn_primitive hi).comp_continuous
    (NNReal.continuous_coe.comp (continuous_id.min continuous_const))
    (fun t ↦ ⟨(min t H).coe_nonneg, by exact_mod_cast min_le_right t H⟩)

/-- 02.20 / 03.19: the primitive starts exactly at zero for every
finite-energy derivative, also on a zero-length horizon. -/
theorem primitive_zero (H : ℝ≥0)
    (f : J → Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) (H : ℝ)))) (j : J) :
    primitive H f j 0 = 0 := by simp [primitive]

/-- 02.20 / 03.19: one coordinate's initial interval indicator is a
joint deterministic integrand on the same horizon and original sources. -/
def endpointIntegrand (H : ℝ≥0) (j : J) (t : Iic H) :
    J → Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) (H : ℝ))) := by
  classical
  exact fun k ↦ if k = j then stepIndicatorLp H ⟨(0, t), bot_le, t.2⟩ else 0

variable [Fintype J]

/-- 02.20 / 03.19: the actual completed integral of an endpoint
indicator equals the original Brownian evaluation almost surely, with its
time-zero value discharged by the standard Brownian law. -/
theorem linearIntegral_endpoint (hB : BrownianFiltration μ ℱ B)
    (H : ℝ≥0) (j : J) (t : Iic H) :
    (linearIntegral hB H (endpointIntegrand H j t) : Ω → ℝ) =ᵐ[μ] B j t := by
  classical
  let i : StepIndex H := ⟨(0, t), bot_le, t.2⟩
  have he : linearIntegral hB H (endpointIntegrand H j t) =
      wienerIncrementLp (B j) (hB.brownian j).toIsPreBrownianReal i := by
    simpa [linearIntegral_eq, itoVec, endpointIntegrand, apply_ite, i]
      using ito_deterministic_stepIndicator hB j H i
  rw [he]
  filter_upwards [(memLp_increment_two (hB.brownian j).toIsPreBrownianReal i).coeFn_toLp,
    (hB.brownian j).eval_zero_ae_eq_zero] with ω hω h₀
  simpa [wienerIncrementLp, i, h₀] using hω

/-- 02.20 / 03.19: covariance with an original Brownian evaluation
is the constructed absolutely continuous primitive, including both endpoints. -/
theorem covariance_endpoint (H : ℝ≥0)
    (f : J → Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) (H : ℝ))))
    (j : J) (t : Iic H) :
    covariance H f (endpointIntegrand H j t) = primitive H f j t := by
  classical
  let i : StepIndex H := ⟨(0, t), bot_le, t.2⟩
  have he : covariance H f (endpointIntegrand H j t) = ⟪f j, stepIndicatorLp H i⟫_ℝ := by
    dsimp only [covariance, endpointIntegrand]
    rw [Finset.sum_eq_single j]
    · simp [i]
    · intro b _ hb
      simp [hb]
    · simp
  rw [he, real_inner_comm, stepIndicatorLp,
    L2.inner_indicatorConstLp_one i.measurableSet_interval i.restrict_interval_ne_top,
    Measure.restrict_restrict i.measurableSet_interval,
    inter_eq_left.mpr i.interval_subset_Ioc_zero_T]
  simp only [primitive, min_eq_left (show (t : ℝ≥0) ≤ H from t.2),
    i, StepIndex.interval, StepIndex.lo, StepIndex.hi, NNReal.coe_zero]

/-- 02.20 / 03.19: under the constructed likelihood the corrected joint
Brownian path on the complete compact horizon has the original joint
coordinate law. Every tested evaluation is identified with its completed
integral; no path-law, covariance, or event probability premise is supplied. -/
theorem corrected_product_law (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    (f : J → Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) (H : ℝ)))) :
    IdentDistrib
      (fun ω (p : J × Icc (0 : ℝ≥0) H) ↦ B p.1 p.2 ω - primitive H f p.1 p.2)
      (fun ω (p : J × Icc (0 : ℝ≥0) H) ↦ B p.1 p.2 ω)
      (tilt μ (linearIntegral hB H f) (energy H f)) μ := by
  have hf : HasLaw (linearIntegral hB H f) (gaussianReal 0 (energy H f)) μ := by
    simpa only [linearIntegral_eq] using integral_hasLaw hB H f
  apply integrals_tilt_identDistrib hB H f
    (fun p : J × Icc (0 : ℝ≥0) H ↦ endpointIntegrand H p.1 ⟨p.2, p.2.2.2⟩)
    (fun p ↦ (hB.measurable p.1 p.2).sub_const _)
    (fun p ↦ hB.measurable p.1 p.2)
  · intro p
    have he := (tilt_equivalent hf).1.ae_le
      (linearIntegral_endpoint hB H p.1 ⟨p.2, p.2.2.2⟩).symm
    filter_upwards [he] with ω hω
    rw [hω, covariance_endpoint]
  · intro p
    exact (linearIntegral_endpoint hB H p.1 ⟨p.2, p.2.2.2⟩).symm

end
end MindFormal.DeterministicBrownianShift.Joint
