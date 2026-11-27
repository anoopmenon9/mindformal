import MindFormal.Tools.JointDeterministicGaussian
import MindFormal.Tools.Moments
import Mathlib.Probability.Moments.Tilted
import Mathlib.Probability.Moments.ComplexMGF
set_option linter.style.header false

/-! The finite-energy Gaussian likelihood on the original joint Brownian ground.
The integral used here is the completed deterministic Itô integral, not a grid
likelihood. This file proves its exact normalization and second moment. -/

namespace MindFormal.DeterministicBrownianShift
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

/-- 02.20 / 03.19: a centered Gaussian variable with variance Q has integrable
exponentials of every real affine function, including the zero-energy case. -/
theorem integrable_exp_affine {Q : ℝ≥0} (hX : HasLaw X (gaussianReal 0 Q) μ)
    (a b : ℝ) : Integrable (fun ω ↦ Real.exp (a * X ω + b)) μ := by
  have h := (hX.integrable_comp (integrable_exp_mul_gaussianReal (μ := 0) (v := Q) a)).mul_const
    (Real.exp b)
  simpa only [Function.comp_def, Real.exp_add] using h

/-- 02.20 / 03.19: the exact exponential integral of a centered Gaussian of
variance Q. This is a law calculation, with no density normalization assumed. -/
theorem integral_exp_affine {Q : ℝ≥0} (hX : HasLaw X (gaussianReal 0 Q) μ)
    (a b : ℝ) :
    (∫ ω, Real.exp (a * X ω + b) ∂μ) = Real.exp ((Q : ℝ) * a ^ 2 / 2 + b) := by
  simp_rw [Real.exp_add]
  rw [integral_mul_const]
  have h := mgf_gaussianReal hX a
  simp only [mgf, zero_mul, zero_add] at h
  rw [h]

/-- 02.20 / 03.19: the Gaussian likelihood with deterministic energy Q.
For the application X is the sum of the actual deterministic Itô integrals. -/
def density (X : Ω → ℝ) (Q : ℝ) (ω : Ω) : ℝ := Real.exp (X ω - Q / 2)

omit [MeasurableSpace Ω] in
/-- 02.20 / 03.19: the likelihood is strictly positive at every original
sample, rather than only away from a supplied good event. -/
theorem density_pos (X : Ω → ℝ) (Q : ℝ) (ω : Ω) : 0 < density X Q ω :=
  Real.exp_pos _

/-- 02.20 / 03.19: Gaussianity proves integrability of the finite-energy
likelihood, before its normalization or changed-path law is invoked. -/
theorem integrable_density {Q : ℝ≥0} (hX : HasLaw X (gaussianReal 0 Q) μ) :
    Integrable (density X Q) μ := by
  change Integrable (fun ω ↦ Real.exp (X ω - (Q : ℝ) / 2)) μ
  simpa only [one_mul, sub_eq_add_neg, neg_div] using
    integrable_exp_affine hX 1 (-(Q : ℝ) / 2)

/-- 02.20 / 03.19: the actual Gaussian likelihood integrates to one,
including at zero energy. It is not supplied as a probability certificate. -/
theorem integral_density {Q : ℝ≥0} (hX : HasLaw X (gaussianReal 0 Q) μ) :
    (∫ ω, density X Q ω ∂μ) = 1 := by
  have h := integral_exp_affine hX 1 (-(Q : ℝ) / 2)
  simpa [density, sub_eq_add_neg, neg_div] using h

/-- 02.20 / 03.19: the square likelihood has an integrable Gaussian
majorant at exactly twice the original integrand, with no bounded-control hold. -/
theorem integrable_density_sq {Q : ℝ≥0} (hX : HasLaw X (gaussianReal 0 Q) μ) :
    Integrable (fun ω ↦ density X Q ω ^ 2) μ := by
  have he (ω : Ω) : density X Q ω ^ 2 = Real.exp (2 * X ω + -(Q : ℝ)) := by
    rw [density, sq, ← Real.exp_add]
    congr 1
    ring
  simpa only [he] using integrable_exp_affine hX 2 (-(Q : ℝ))

/-- 02.20 / 03.19: the likelihood second moment is exactly exp Q, rather
than an unproved energy upper bound; the identity includes zero energy. -/
theorem integral_density_sq {Q : ℝ≥0} (hX : HasLaw X (gaussianReal 0 Q) μ) :
    (∫ ω, density X Q ω ^ 2 ∂μ) = Real.exp (Q : ℝ) := by
  have he (ω : Ω) : density X Q ω ^ 2 = Real.exp (2 * X ω + -(Q : ℝ)) := by
    rw [density, sq, ← Real.exp_add]
    congr 1
    ring
  simp_rw [he]
  rw [integral_exp_affine hX]
  congr 1
  ring

/-- 02.20 / 03.19: the finite-energy likelihood belongs to L² on its
original ground. This is derived from its Gaussian integral, not assumed. -/
theorem density_memLp_two {Q : ℝ≥0} (hX : HasLaw X (gaussianReal 0 Q) μ) :
    MemLp (density X Q) 2 μ := by
  apply (memLp_two_iff_integrable_sq
    ((hX.aemeasurable.sub_const ((Q : ℝ) / 2)).exp.aestronglyMeasurable)).mpr
  exact integrable_density_sq hX

/-- 02.20 / 03.19: the change of measure on the same sample space uses the
constructed positive likelihood, and changes no source or event identification. -/
def tilt (μ : Measure Ω) (X : Ω → ℝ) (Q : ℝ) : Measure Ω :=
  μ.withDensity (fun ω ↦ ENNReal.ofReal (density X Q ω))

/-- 02.20 / 03.19: the constructed finite-energy tilt is a probability
measure, as a consequence of Gaussian normalization, at all nonnegative energies. -/
theorem tilt_isProbabilityMeasure {Q : ℝ≥0} (hX : HasLaw X (gaussianReal 0 Q) μ) :
    IsProbabilityMeasure (tilt μ X Q) := by
  constructor
  rw [tilt, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_density hX)
    (Eventually.of_forall fun ω ↦ (density_pos X Q ω).le), integral_density hX]
  simp

/-- 02.20 / 03.19: the finite-energy tilt and original ground have the
same null sets. The positive density, not a future path condition, proves this. -/
theorem tilt_equivalent {Q : ℝ≥0} (hX : HasLaw X (gaussianReal 0 Q) μ) :
    tilt μ X Q ≪ μ ∧ μ ≪ tilt μ X Q := by
  refine ⟨withDensity_absolutelyContinuous _ _, withDensity_absolutelyContinuous' ?_ ?_⟩
  · exact ((hX.aemeasurable.sub_const ((Q : ℝ) / 2)).exp.ennreal_ofReal)
  · exact Eventually.of_forall fun ω ↦
      (ENNReal.ofReal_pos.mpr (density_pos X Q ω)).ne'

/-- 02.20 / 03.19: Cauchy–Schwarz gives the exact finite-energy event price
on the original ground. Identifying a translated Brownian event under the tilt
is a separate conclusion required before this becomes the source tube bound. -/
theorem tilt_event_price [IsProbabilityMeasure μ] {Q : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 Q) μ) {A : Set Ω} (hA : MeasurableSet A) :
    (tilt μ X Q).real A ^ 2 ≤ Real.exp (Q : ℝ) * μ.real A := by
  have hs : (∫ ω, density X Q ω ^ 2 ∂μ) ≤ (Real.sqrt (Real.exp (Q : ℝ))) ^ 2 := by
    rw [integral_density_sq hX, Real.sq_sqrt (Real.exp_pos _).le]
  have hb := MindFormal.live_second_moment_tail μ A (density X Q)
    (fun ω ↦ (density_pos X Q ω).le) (density_memLp_two hX)
    (Real.sqrt_nonneg _) hs (le_refl (μ.real A))
  have he : (tilt μ X Q).real A = ∫ ω in A, density X Q ω ∂μ := by
    rw [Measure.real, tilt, withDensity_apply _ hA]
    exact (integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun ω ↦ (density_pos X Q ω).le)
      (integrable_density hX).integrableOn.aestronglyMeasurable).symm
  rw [← he] at hb
  have hsq := Real.sq_sqrt (Real.exp_pos (Q : ℝ)).le
  have hmass := Real.sq_sqrt (measureReal_nonneg (μ := μ) (s := A))
  have hn : 0 ≤ (tilt μ X Q).real A := measureReal_nonneg
  nlinarith [sq_nonneg (Real.sqrt (Real.exp (Q : ℝ)) * Real.sqrt (μ.real A) -
    (tilt μ X Q).real A),
    mul_nonneg (Real.sqrt_nonneg (Real.exp (Q : ℝ))) (Real.sqrt_nonneg (μ.real A))]

namespace Joint
open ItoFiltration
variable {J : Type*} [Fintype J] [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : J → ℝ≥0 → Ω → ℝ}

/-- 02.20 / 03.19: energy includes every source coordinate's deterministic
time-L² norm, so a vector control is charged once on the joint ground. -/
def energy (H : ℝ≥0)
    (f : J → Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (H : ℝ)))) : ℝ≥0 :=
  (∑ j, ‖f j‖ ^ 2).toNNReal

/-- 02.20 / 03.19: the energy conversion loses no mass or sign, since the
sum of squared L² norms is nonnegative, also for an empty source family. -/
theorem energy_coe (H : ℝ≥0)
    (f : J → Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (H : ℝ)))) :
    (energy H f : ℝ) = ∑ j, ‖f j‖ ^ 2 := by
  exact Real.coe_toNNReal _ (Finset.sum_nonneg fun j _ ↦ sq_nonneg ‖f j‖)

/-- 02.20 / 03.19: the actual completed common-filtration integral has the
centered Gaussian law with precisely the full source-control energy. This
uses the deterministic integral's L² construction, not a finite-grid surrogate. -/
theorem integral_hasLaw (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    (f : J → Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (H : ℝ)))) :
    HasLaw (itoVec hB H (fun j ↦ deterministicLp H (f j)))
      (gaussianReal 0 (energy H f)) μ :=
  itoVec_deterministic_hasLaw hB H f

end Joint
end
end MindFormal.DeterministicBrownianShift
