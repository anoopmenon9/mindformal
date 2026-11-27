/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Tools.DeterministicBrownianShift.AnisotropicTube
import MindFormal.Tools.BrownianReflection

set_option linter.style.header false

/-! The half-energy translation bound for a rectangular Brownian tube. -/

namespace MindFormal.DeterministicBrownianShift.Joint

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : I → ℝ≥0 → Ω → ℝ}

private theorem tilt_real_eq_integral {X : Ω → ℝ} {Q : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 Q) μ) {A : Set Ω} (hA : MeasurableSet A) :
    (tilt μ X Q).real A = ∫ ω in A, density X Q ω ∂μ := by
  rw [Measure.real, tilt, withDensity_apply _ hA]
  exact (integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun ω ↦ (density_pos X Q ω).le)
    (integrable_density hX).integrableOn.aestronglyMeasurable).symm

private theorem neg_sourcePaths_law [Finite I] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0) :
    IdentDistrib (fun ω ↦ -sourcePaths hB H ω) (sourcePaths hB H) μ μ := by
  refine ⟨(sourcePaths_measurable hB H).neg.aemeasurable,
    (sourcePaths_measurable hB H).aemeasurable, ?_⟩
  change μ.map (fun ω j ↦ BrownianTube.horizonPath (fun t ω ↦ -continuousSource hB j t ω)
      (fun ω ↦ (continuousSource_continuous hB j ω).neg) H ω) = _
  apply map_joint_horizonPath_eq
    (fun j t ↦ (continuousSource_measurable hB j t).neg)
    (continuousSource_measurable hB)
    (fun j ω ↦ (continuousSource_continuous hB j ω).neg)
    (continuousSource_continuous hB) H
  have hpos : (fun ω (p : I × Icc (0 : ℝ≥0) H) ↦ continuousSource hB p.1 p.2 ω) =ᵐ[μ]
      fun ω p ↦ B p.1 p.2 ω := by
    filter_upwards [common_source_version hB] with ω hω
    funext p
    exact hω p.1 p.2
  have hneg : (fun ω (p : I × Icc (0 : ℝ≥0) H) ↦ -continuousSource hB p.1 p.2 ω) =ᵐ[μ]
      fun ω p ↦ -B p.1 p.2 ω := by
    filter_upwards [hpos] with ω hω
    funext p
    rw [congrFun hω p]
  change μ.map (fun ω (p : I × Icc (0 : ℝ≥0) H) ↦ -continuousSource hB p.1 p.2 ω) =
    μ.map (fun ω (p : I × Icc (0 : ℝ≥0) H) ↦ continuousSource hB p.1 p.2 ω)
  rw [Measure.map_congr hpos, Measure.map_congr hneg]
  let ev : (I → ℝ≥0 → ℝ) → (I × Icc (0 : ℝ≥0) H → ℝ) := fun f p ↦ f p.1 p.2
  have hev : Measurable ev := by fun_prop
  have hm : Measurable (fun ω j t ↦ -B j t ω) :=
    Measurable.of_eval fun j ↦ Measurable.of_eval fun t ↦ (hB.measurable j t).neg
  exact ((Measure.map_map hev hm).symm.trans
    ((congrArg (Measure.map ev) hB.map_neg_paths).trans
      (Measure.map_map hev (Measurable.of_eval fun j ↦
        Measurable.of_eval fun t ↦ hB.measurable j t))))

variable [Fintype I] [IsProbabilityMeasure μ]

/-- Averaging opposite deterministic tilts on the centered compact tube retains
the full centered probability and charges half the deterministic energy. -/
theorem translated_anisotropic_half_energy (hB : BrownianFiltration μ ℱ B)
    {H : ℝ≥0} (hH : 0 < H)
    (f : I → Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) (H : ℝ))))
    (r : I → ℝ) (hr : ∀ i, 0 < r i) :
    (∏ i, BrownianAbsorption.survivalSeries (BrownianAbsorption.ell (H : ℝ) (r i))) *
        Real.exp (-(energy H f : ℝ) / 2) ≤
      μ.real {ω | ∀ i, ∀ t ≤ H, |B i t ω - primitive H f i t| < r i} := by
  let S : Set (I → C(Icc (0 : ℝ≥0) H, ℝ)) := {x | ∀ i, ‖x i‖ < r i}
  have hS : MeasurableSet S := by
    simp only [S, ofPred_forall]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_lt (measurable_pi_apply i).norm measurable_const
  let c : I → C(Icc (0 : ℝ≥0) H, ℝ) := fun i ↦
    ⟨fun t ↦ primitive H f i t, (continuous_primitive H f i).comp continuous_subtype_val⟩
  let A := sourcePaths hB H ⁻¹' S
  let D := correctedPaths hB H f ⁻¹' S
  have hA : MeasurableSet A := hS.preimage (sourcePaths_measurable hB H)
  have hsource : μ.real A =
      ∏ i, BrownianAbsorption.survivalSeries (BrownianAbsorption.ell (H : ℝ) (r i)) := by
    change (μ {ω | ∀ i, ‖sourcePaths hB H ω i‖ < r i}).toReal = _
    rw [measure_congr (source_anisotropic_version hB H r hr)]
    exact BrownianAbsorption.measure_anisotropic_eq_series
      (fun i ↦ hB.brownian i) hB.joint_independent hH r hr
  have hc (ω : Ω) : correctedPaths hB H f ω = sourcePaths hB H ω - c := by
    funext i
    ext t
    rfl
  have hnc (ω : Ω) : correctedPaths hB H (-f) ω = sourcePaths hB H ω + c := by
    funext i
    ext t
    have hp : primitive H (-f) i t = -primitive H f i t := by
      rw [← covariance_endpoint H (-f) i ⟨t, t.2.2⟩,
        ← covariance_endpoint H f i ⟨t, t.2.2⟩]
      simp [covariance, Finset.sum_neg_distrib]
    change continuousSource hB i t ω - primitive H (-f) i t =
      continuousSource hB i t ω + primitive H f i t
    rw [hp, sub_neg_eq_add]
  let Splus := (fun x : I → C(Icc (0 : ℝ≥0) H, ℝ) ↦ x + c) ⁻¹' S
  let Sminus := (fun x : I → C(Icc (0 : ℝ≥0) H, ℝ) ↦ x - c) ⁻¹' S
  have hSplus : MeasurableSet Splus := hS.preimage (measurable_id.add_const _)
  have hSminus : MeasurableSet Sminus := hS.preimage (measurable_id.sub_const _)
  have hreflect : μ (sourcePaths hB H ⁻¹' Splus) = μ D := by
    rw [← (neg_sourcePaths_law hB H).measure_mem_eq hSplus]
    apply congrArg μ
    ext ω
    simp only [mem_preimage, Splus, D, hc, S, mem_ofPred_eq, Pi.add_apply,
      Pi.neg_apply, Pi.sub_apply]
    have hn (i : I) : -sourcePaths hB H ω i + c i = -(sourcePaths hB H ω i - c i) := by
      abel
    simp only [hn, norm_neg]
  have hplus : (tilt μ (linearIntegral hB H f) (energy H f)) A = μ D := by
    rw [← hreflect, ← (corrected_paths_law hB H f).measure_mem_eq hSplus]
    apply congrArg (tilt μ (linearIntegral hB H f) (energy H f))
    ext ω
    simp [A, Splus, hc]
  have hminus : (tilt μ (linearIntegral hB H (-f)) (energy H (-f))) A = μ D := by
    rw [← show μ (sourcePaths hB H ⁻¹' Sminus) = μ D by
      apply congrArg μ
      ext ω
      simp [Sminus, D, hc]]
    rw [← (corrected_paths_law hB H (-f)).measure_mem_eq hSminus]
    apply congrArg (tilt μ (linearIntegral hB H (-f)) (energy H (-f)))
    ext ω
    simp [A, Sminus, hnc]
  have hf : HasLaw (linearIntegral hB H f) (gaussianReal 0 (energy H f)) μ := by
    simpa only [linearIntegral_eq] using integral_hasLaw hB H f
  have hnf : HasLaw (linearIntegral hB H (-f)) (gaussianReal 0 (energy H (-f))) μ := by
    simpa only [linearIntegral_eq] using integral_hasLaw hB H (-f)
  have henergy : energy H (-f) = energy H f := by simp [energy]
  have hlinear : (linearIntegral hB H (-f) : Ω → ℝ) =ᵐ[μ]
      fun ω ↦ -linearIntegral hB H f ω := by
    rw [map_neg]
    exact Lp.coeFn_neg _
  have havg : ∀ᵐ ω ∂μ, 2 * Real.exp (-(energy H f : ℝ) / 2) ≤
      density (linearIntegral hB H f) (energy H f) ω +
        density (linearIntegral hB H (-f)) (energy H (-f)) ω := by
    filter_upwards [hlinear] with ω hω
    rw [henergy]
    simp only [density, hω, sub_eq_add_neg, Real.exp_add]
    rw [← add_mul, neg_div]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    linarith [Real.add_one_le_exp (linearIntegral hB H f ω),
      Real.add_one_le_exp (-linearIntegral hB H f ω)]
  have hb := integral_mono_ae
    (g := fun ω ↦ density (linearIntegral hB H f) (energy H f) ω +
      density (linearIntegral hB H (-f)) (energy H (-f)) ω)
    (integrable_const (μ := μ.restrict A) (2 * Real.exp (-(energy H f : ℝ) / 2)))
    ((integrable_density hf).integrableOn.add (integrable_density hnf).integrableOn)
    (ae_restrict_of_ae havg)
  rw [integral_add (integrable_density hf).integrableOn (integrable_density hnf).integrableOn,
    ← tilt_real_eq_integral hf hA, ← tilt_real_eq_integral hnf hA] at hb
  change _ ≤ ((tilt μ (linearIntegral hB H f) (energy H f)) A).toReal +
    ((tilt μ (linearIntegral hB H (-f)) (energy H (-f))) A).toReal at hb
  rw [hplus, hminus, setIntegral_const] at hb
  have hversion : μ.real D =
      μ.real {ω | ∀ i, ∀ t ≤ H, |B i t ω - primitive H f i t| < r i} :=
    congrArg ENNReal.toReal (measure_congr (corrected_anisotropic_version hB H f r hr))
  rw [← hversion, ← hsource]
  change μ.real A * (2 * Real.exp (-(energy H f : ℝ) / 2)) ≤
    μ.real D + μ.real D at hb
  linarith

/-- The centered first-two-term factors give a positive lower bound for the
translated tube with the same half-energy price. -/
theorem translated_anisotropic_half_energy_lower_bound (hB : BrownianFiltration μ ℱ B)
    {H : ℝ≥0} (hH : 0 < H)
    (f : I → Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) (H : ℝ))))
    (r : I → ℝ) (hr : ∀ i, 0 < r i) :
    0 < (∏ i, BrownianAbsorption.lowerFactor (BrownianAbsorption.ell (H : ℝ) (r i))) *
        Real.exp (-(energy H f : ℝ) / 2) ∧
      (∏ i, BrownianAbsorption.lowerFactor (BrownianAbsorption.ell (H : ℝ) (r i))) *
          Real.exp (-(energy H f : ℝ) / 2) ≤
        μ.real {ω | ∀ i, ∀ t ≤ H, |B i t ω - primitive H f i t| < r i} := by
  have ha (i) := BrownianAbsorption.ell_pos
    (show (0 : ℝ) < H by exact_mod_cast hH) (hr i)
  have hp : 0 < ∏ i, BrownianAbsorption.lowerFactor
      (BrownianAbsorption.ell (H : ℝ) (r i)) :=
    Finset.prod_pos fun i _ ↦ BrownianAbsorption.lowerFactor_pos (ha i)
  have hle := Finset.prod_le_prod₀
    (fun i (_ : i ∈ Finset.univ) ↦ (BrownianAbsorption.lowerFactor_pos (ha i)).le)
    (fun i (_ : i ∈ Finset.univ) ↦ BrownianAbsorption.lowerFactor_le_series (ha i))
  exact ⟨mul_pos hp (Real.exp_pos _),
    (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le).trans
      (translated_anisotropic_half_energy hB hH f r hr)⟩

end
end MindFormal.DeterministicBrownianShift.Joint
