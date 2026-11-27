/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import BrownianMotion.Gaussian.BrownianMotion
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

/-! Brownian sources read from their path laws. The law of a standard Brownian path on the space of
continuous paths is fixed (`wienerPath`). A process with continuous paths is Brownian exactly when
its continuous path has that law, and finitely many such processes are independent standard
Brownian motions exactly when their joint path law is the product. Both directions are single
equalities of laws, so they are Borel conditions on a law of paths. -/

namespace MindFormal.A961NativeCoding
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The continuous Brownian path of the vendor construction. -/
def brownianPath (ω : ℝ≥0 → ℝ) : C(ℝ≥0, ℝ) := ⟨fun t ↦ brownian t ω, continuous_brownian ω⟩

theorem measurable_brownianPath : Measurable brownianPath :=
  _root_.ContinuousMap.measurable_iff_eval.mpr fun t ↦ measurable_brownian t

/-- **The law of a standard Brownian path** on continuous paths. -/
def wienerPath : Measure C(ℝ≥0, ℝ) := gaussianLimit.map brownianPath

instance : IsProbabilityMeasure wienerPath := by
  unfold wienerPath; infer_instance

/-- Forgetting continuity. -/
theorem measurable_coe_path : Measurable ((⇑) : C(ℝ≥0, ℝ) → ℝ≥0 → ℝ) :=
  Measurable.of_eval fun t ↦ (continuous_eval_const t).measurable

theorem wienerPath_map_coe : wienerPath.map (⇑) = gaussianLimit := by
  rw [wienerPath, Measure.map_map measurable_coe_path measurable_brownianPath]
  exact hasLaw_brownian.map_eq

/-- The Borel structure of continuous paths is the one read through the product space. -/
theorem measurableSpace_path_eq :
    (inferInstance : MeasurableSpace C(ℝ≥0, ℝ)) =
      MeasurableSpace.comap ((⇑) : C(ℝ≥0, ℝ) → ℝ≥0 → ℝ) MeasurableSpace.pi := by
  rw [_root_.ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.pi,
    MeasurableSpace.comap_iSup]
  refine iSup_congr fun t ↦ ?_
  rw [MeasurableSpace.comap_comp]
  rfl

/-- Two laws of continuous paths with the same law as paths in the product space are equal. -/
theorem path_law_ext {P Q : Measure C(ℝ≥0, ℝ)} (h : P.map (⇑) = Q.map (⇑)) : P = Q := by
  ext s hs
  have hs' : MeasurableSet[MeasurableSpace.comap (⇑) MeasurableSpace.pi] s :=
    measurableSpace_path_eq ▸ hs
  obtain ⟨t, ht, rfl⟩ := hs'
  rw [← Measure.map_apply measurable_coe_path ht, ← Measure.map_apply measurable_coe_path ht, h]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The continuous path of a process with continuous paths. -/
def processPath (X : ℝ≥0 → Ω → ℝ) (hX : ∀ ω, Continuous (X · ω)) (ω : Ω) : C(ℝ≥0, ℝ) :=
  ⟨fun t ↦ X t ω, hX ω⟩

theorem measurable_processPath {X : ℝ≥0 → Ω → ℝ} (hX : ∀ ω, Continuous (X · ω))
    (hm : ∀ t, Measurable (X t)) : Measurable (processPath X hX) :=
  _root_.ContinuousMap.measurable_iff_eval.mpr hm

/-- **A process with continuous paths whose path has the Wiener law is Brownian.** -/
theorem isBrownianReal_of_law {X : ℝ≥0 → Ω → ℝ} (hX : ∀ ω, Continuous (X · ω))
    (hm : ∀ t, Measurable (X t)) (hlaw : μ.map (processPath X hX) = wienerPath) :
    IsBrownianReal X μ where
  toIsPreBrownianReal := by
    refine HasLaw.IsPreBrownianReal ⟨(Measurable.of_eval hm).aemeasurable, ?_⟩
    have : (fun ω ↦ (X · ω)) = (⇑) ∘ processPath X hX := rfl
    rw [this, ← Measure.map_map measurable_coe_path (measurable_processPath hX hm), hlaw,
      wienerPath_map_coe]
  cont := Filter.Eventually.of_forall hX

/-- **A Brownian process with continuous paths has the Wiener path law.** -/
theorem law_of_isBrownianReal {X : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal X μ)
    (hX : ∀ ω, Continuous (X · ω)) (hm : ∀ t, Measurable (X t)) :
    μ.map (processPath X hX) = wienerPath := by
  apply path_law_ext
  rw [Measure.map_map measurable_coe_path (measurable_processPath hX hm), wienerPath_map_coe]
  exact (hB.toIsPreBrownianReal.hasLaw_gaussianLimit
    (Measurable.of_eval hm).aemeasurable).map_eq

theorem comap_processPath {X : ℝ≥0 → Ω → ℝ} (hX : ∀ ω, Continuous (X · ω)) :
    MeasurableSpace.comap (processPath X hX) inferInstance =
      MeasurableSpace.comap (fun ω t ↦ X t ω) MeasurableSpace.pi := by
  rw [measurableSpace_path_eq, MeasurableSpace.comap_comp]
  rfl

variable [IsProbabilityMeasure μ] {J : Type*} [Fintype J]

/-- Independence of continuous paths is independence of the paths in the product space. -/
theorem iIndepFun_processPath_iff {X : J → ℝ≥0 → Ω → ℝ} (hX : ∀ j ω, Continuous (X j · ω)) :
    iIndepFun (fun j ↦ processPath (X j) (hX j)) μ ↔ iIndepFun (fun j ω t ↦ X j t ω) μ := by
  rw [iIndepFun_iff_iIndep, iIndepFun_iff_iIndep]
  simp_rw [comap_processPath]

/-- **A joint Wiener product law of finitely many continuous processes** makes them independent
standard Brownian motions. -/
theorem brownian_family_of_law {X : J → ℝ≥0 → Ω → ℝ} (hX : ∀ j ω, Continuous (X j · ω))
    (hm : ∀ j t, Measurable (X j t))
    (hlaw : μ.map (fun ω j ↦ processPath (X j) (hX j) ω) = Measure.pi fun _ ↦ wienerPath) :
    (∀ j, IsBrownianReal (X j) μ) ∧ iIndepFun (fun j ω t ↦ X j t ω) μ := by
  classical
  have hpm : ∀ j, Measurable (processPath (X j) (hX j)) := fun j ↦
    measurable_processPath (hX j) (hm j)
  have hmarg : ∀ j, μ.map (processPath (X j) (hX j)) = wienerPath := by
    intro j
    have : processPath (X j) (hX j) = (fun f : J → C(ℝ≥0, ℝ) ↦ f j) ∘
        (fun ω j ↦ processPath (X j) (hX j) ω) := rfl
    rw [this, ← Measure.map_map (measurable_pi_apply j) (Measurable.of_eval hpm), hlaw,
      (measurePreserving_eval (fun _ ↦ wienerPath) j).map_eq]
  refine ⟨fun j ↦ isBrownianReal_of_law (hX j) (hm j) (hmarg j), ?_⟩
  rw [← iIndepFun_processPath_iff hX, iIndepFun_iff_map_fun_eq_pi_map
    (fun j ↦ (hpm j).aemeasurable), hlaw]
  simp_rw [hmarg]

/-- **Independent standard Brownian motions with continuous paths** have the joint Wiener
product law. -/
theorem law_of_brownian_family {X : J → ℝ≥0 → Ω → ℝ} (hX : ∀ j ω, Continuous (X j · ω))
    (hm : ∀ j t, Measurable (X j t)) (hB : ∀ j, IsBrownianReal (X j) μ)
    (hI : iIndepFun (fun j ω t ↦ X j t ω) μ) :
    μ.map (fun ω j ↦ processPath (X j) (hX j) ω) = Measure.pi fun _ ↦ wienerPath := by
  rw [← iIndepFun_processPath_iff hX, iIndepFun_iff_map_fun_eq_pi_map
    (fun j ↦ (measurable_processPath (hX j) (hm j)).aemeasurable)] at hI
  rw [hI]
  simp_rw [law_of_isBrownianReal (hB _) (hX _) (hm _)]

end
end MindFormal.A961NativeCoding
