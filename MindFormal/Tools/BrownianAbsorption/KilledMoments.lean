import MindFormal.Tools.BrownianAbsorption.PathEvent
import MindFormal.Tools.BrownianReflection
import MindFormal.Tools.ContinuousLevelHit
set_option linter.style.header false

/-! Reflection identifies killed expectations for test functions antisymmetric
about both absorbing endpoints. The event is the strict whole-path tube. -/

namespace MindFormal.BrownianAbsorption
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

variable {Ω J : Type*} [MeasurableSpace Ω] [Finite J]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : J → ℝ≥0 → Ω → ℝ}

/-- 02.20 / 03.19: for a continuous realization of one source on a joint
Brownian filtration, reflection at the first absolute-level hit identifies
the expectation killed at either endpoint. The bounded continuous test is
antisymmetric about both ±r; no survival probability is supplied. -/
theorem integral_killed_eq (hB : BrownianFiltration μ ℱ B) (j : J)
    (hc : ∀ ω, Continuous (fun t ↦ B j t ω)) (H : ℝ≥0) {r : ℝ} (hr : 0 < r)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (C : ℝ) (hb : ∀ x, ‖φ x‖ ≤ C)
    (hp : ∀ x, φ (2 * r - x) = -φ x)
    (hn : ∀ x, φ (-(2 * r) - x) = -φ x) :
    (∫ ω in tube (B j) H r, φ (B j H ω) ∂μ) = ∫ ω, φ (B j H ω) ∂μ := by
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ |B j t ω|
  have hcX : ∀ ω, Continuous (fun t ↦ X t ω) := fun ω ↦ (hc ω).abs
  have haX : StronglyAdapted ℱ X := by
    intro t
    simpa only [Real.norm_eq_abs] using (hB.adapted j t).norm
  let τ : Ω → ℝ≥0 := cappedLevelHit X r H
  have hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)) :=
    isStoppingTime_cappedLevelHit haX hcX r H
  have hmR : AEMeasurable (fun ω ↦ BrownianFiltration.reflectAt B (τ ω) ω j H) μ :=
    ((hB.aemeasurable_randomTime j
      (measurable_const.min (BrownianFiltration.measurable_finiteTime hτ))).const_mul 2).sub
      (hB.measurable j H).aemeasurable
  have hi : Integrable (fun ω ↦ φ (B j H ω)) μ :=
    (integrable_const C).mono'
      (hφ.measurable.comp (hB.measurable j H)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ hb _)
  have hA := measurableSet_tube (hB.measurable j) hc H r
  have hid : Integrable ((tube (B j) H r).indicator (fun ω ↦ φ (B j H ω))) μ :=
    hi.indicator hA
  have he : (fun ω ↦ φ (BrownianFiltration.reflectAt B (τ ω) ω j H)) =ᵐ[μ]
      (fun ω ↦ 2 * (tube (B j) H r).indicator (fun ω ↦ φ (B j H ω)) ω -
        φ (B j H ω)) := by
    filter_upwards [(hB.brownian j).eval_zero_ae_eq_zero] with ω h0
    have hτH : τ ω ≤ H := cappedLevelHit_le X r H ω
    rw [BrownianFiltration.reflectAt, min_eq_right hτH]
    by_cases hω : ω ∈ tube (B j) H r
    · have hno : ¬∃ t ≤ H, r ≤ X t ω := by
        rintro ⟨t, ht, hx⟩
        exact (not_le_of_gt (hω t ht)) hx
      have ht : τ ω = H := cappedLevelHit_eq_of_no_hit (hcX ω) hno
      rw [ht, indicator_of_mem hω]
      have hx : 2 * B j H ω - B j H ω = B j H ω := by ring
      rw [hx]
      ring
    · have hh : ∃ t ≤ H, r ≤ X t ω := by
        simpa only [tube, mem_ofPred_eq, not_forall, not_lt, exists_prop] using hω
      have hcontact : |B j (τ ω) ω| = r :=
        cappedLevelHit_contact (hcX ω) (by simpa [X, h0] using hr.le) hh
      rw [indicator_of_notMem hω, mul_zero, zero_sub]
      rcases (abs_eq hr.le).mp hcontact with hu | hl
      · rw [hu, hp]
      · rw [hl]
        simpa only [mul_neg] using hn (B j H ω)
  have hsame : (∫ ω, φ (BrownianFiltration.reflectAt B (τ ω) ω j H) ∂μ) =
      ∫ ω, φ (B j H ω) ∂μ := by
    calc
      _ = ∫ x, φ x ∂μ.map (fun ω ↦ BrownianFiltration.reflectAt B (τ ω) ω j H) :=
        (integral_map hmR hφ.aestronglyMeasurable).symm
      _ = ∫ x, φ x ∂μ.map (B j H) := by rw [hB.map_reflect_stopping_eval hτ j H]
      _ = _ := integral_map (hB.measurable j H).aemeasurable hφ.aestronglyMeasurable
  rw [integral_congr_ae he, integral_sub (hid.const_mul 2) hi,
    integral_const_mul] at hsame
  rw [← integral_indicator hA]
  linarith

/-- 02.20 / 03.19: an unrestricted Gaussian cosine moment equals its exact
heat eigenvalue. The variance may be zero; no exit-law premise enters. -/
theorem integral_cos_gaussian (H : ℝ≥0) (k : ℝ) :
    (∫ x : ℝ, Real.cos (k * x) ∂gaussianReal 0 H) =
      Real.exp (-(H : ℝ) * k ^ 2 / 2) := by
  have hi : Integrable (fun x : ℝ ↦ Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I))
      (gaussianReal 0 H) :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop)
      (Eventually.of_forall fun x ↦ by simp [Complex.norm_exp])
  have h := congrArg Complex.re (charFun_gaussianReal (μ := 0) (v := H) k)
  have hre : (∫ x : ℝ, (Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I)).re
      ∂gaussianReal 0 H) =
      (∫ x : ℝ, Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I) ∂gaussianReal 0 H).re := by
    simpa only [RCLike.re_eq_complex_re] using integral_re hi
  rw [charFun_apply_real, ← hre] at h
  simpa [Complex.exp_re, ← Complex.ofReal_pow, neg_div] using h

/-- 02.20 / 03.19: reflection gives the actual killed odd-cosine moments
on the strict Brownian tube, including exclusion of terminal boundary contact.
This theorem identifies eigenfunction moments. Total mass is identified with
the infinite survival series separately in `Survival.lean`. -/
theorem integral_killed_cos (hB : BrownianFiltration μ ℱ B) (j : J)
    (hc : ∀ ω, Continuous (fun t ↦ B j t ω)) (H : ℝ≥0) {r : ℝ} (hr : 0 < r)
    (m : ℕ) :
    (∫ ω in tube (B j) H r,
      Real.cos (((2 * m + 1 : ℕ) : ℝ) * Real.pi / (2 * r) * B j H ω) ∂μ) =
      Real.exp (-(H : ℝ) * (((2 * m + 1 : ℕ) : ℝ) * Real.pi / (2 * r)) ^ 2 / 2) := by
  let k : ℝ := ((2 * m + 1 : ℕ) : ℝ) * Real.pi / (2 * r)
  have hk : k * (2 * r) = ((2 * m + 1 : ℕ) : ℝ) * Real.pi := by
    dsimp [k]
    field_simp
  have hcos : Real.cos (((2 * m + 1 : ℕ) : ℝ) * Real.pi) = -1 := by
    rw [Real.cos_nat_mul_pi]
    simp [pow_add, pow_mul]
  have hsin : Real.sin (((2 * m + 1 : ℕ) : ℝ) * Real.pi) = 0 := Real.sin_nat_mul_pi _
  have hp (x : ℝ) : Real.cos (k * (2 * r - x)) = -Real.cos (k * x) := by
    rw [mul_sub, hk, Real.cos_sub, hcos, hsin]
    ring
  have hn (x : ℝ) : Real.cos (k * (-(2 * r) - x)) = -Real.cos (k * x) := by
    rw [show k * (-(2 * r) - x) = -(k * (2 * r + x)) by ring, Real.cos_neg,
      mul_add, hk, Real.cos_add, hcos, hsin]
    ring
  change (∫ ω in tube (B j) H r, Real.cos (k * B j H ω) ∂μ) =
    Real.exp (-(H : ℝ) * k ^ 2 / 2)
  rw [integral_killed_eq hB j hc H hr (φ := fun x ↦ Real.cos (k * x)) (by fun_prop) 1
    (fun x ↦ by simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one (k * x)) hp hn]
  have he := (hB.brownian j).toIsPreBrownianReal.hasLaw_eval H
  exact (he.integral_comp (f := fun x ↦ Real.cos (k * x)) (by fun_prop)).trans
    (integral_cos_gaussian H k)

end
end MindFormal.BrownianAbsorption
