/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Tools.A695LearningValue.StartOULaw
import MindFormal.Tools.A695LearningValue.SourceWindowIndependence
import MindFormal.Tools.A695LearningValue.SourceWindowLaw
import MindFormal.Tools.A695LearningValue.OUMap
import MindFormal.Tools.A641Awareness.ConstantOU
import MindFormal.Tools.SolverMeasurability

/-! Conditional reflected OU comparison from a random entering activity.
The fresh object is the entire compact original-source window. Independence
is only between that window and the past, never between future targets and
future Brownian increments. -/

namespace MindFormal.CompanionBounds
noncomputable section
open Set MeasureTheory ProbabilityTheory A695LearningValue
open DeterministicBrownianShift.Joint A641Awareness
open scoped NNReal BigOperators

/-- Joint measurability of the reflected solution in its entering value and
a continuous additive path, factored below the run layer. -/
theorem ou_start_measurable {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    (hH : 0 ≤ H) (ν : ℝ≥0) (start : Ω → ℝ)
    (w : Ω → C(HorizonTime H, ℝ)) (hs : Measurable start) (hw : Measurable w) :
    Measurable (fun z ↦ scalarOU hH ν 0 (start z) (w z)) := by
  let b := fun (_ : Ω) (_ : ℝ) ↦ scalarOUDrift ν 0
  have hi (z : Ω) (x : C(HorizonTime H, Fin 1 → ℝ)) :
      IntervalIntegrable (fun t ↦ b z t (x.IccExtend hH t)) volume 0 H :=
    ((scalarOUDrift_lipschitz ν 0).continuous.comp
      (x.IccExtend hH).continuous).intervalIntegrable _ _
  have hv := timeReflectedSolution_measurable hH (fun _ : Fin 1 ↦ true) b
    ((scalarOUDrift_lipschitz ν 0).continuous.measurable.comp measurable_snd) hi
    (fun _ ↦ ⟨ν, fun _ _ ↦ scalarOUDrift_lipschitz ν 0⟩)
    (fun z _ ↦ start z) (fun z ↦ scalarOUDriver hH (w z))
    (fun z ↦ scalarOUVector hH ν 0 (start z) (w z))
    (Measurable.of_eval (fun _ ↦ hs)) (by
      apply ContinuousMap.measurable_iff_eval.mpr
      intro t
      apply Measurable.of_eval
      intro i
      exact ((ContinuousMap.measurable_eval t).comp hw).sub
        ((ContinuousMap.measurable_eval (⟨0, le_rfl, hH⟩ : HorizonTime H)).comp hw))
    (fun z ↦ scalarOU_fixed hH ν 0 (start z) (w z))
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (measurable_pi_apply 0).comp ((ContinuousMap.measurable_eval t).comp hv)

variable {J : Type*} [Fintype J]

/-- Load the literal compact original-source paths and center at the cut. -/
def compactOUDriver (L : J → ℝ) (H : ℝ≥0)
    (p : J → C(Icc (0 : ℝ≥0) H, ℝ)) : C(HorizonTime (H : ℝ), ℝ) :=
  ∑ j, L j • ((p j).comp (realTime H) - ContinuousMap.const _ (p j ⟨0, bot_le, bot_le⟩))

def compactOUEndpoint (ν : ℝ≥0) (L : J → ℝ) (H : ℝ≥0) (x : ℝ)
    (p : J → C(Icc (0 : ℝ≥0) H, ℝ)) : ℝ :=
  scalarOU H.coe_nonneg ν 0 x (compactOUDriver L H p) ⟨H, H.coe_nonneg, le_rfl⟩

theorem compactOUEndpoint_measurable (ν : ℝ≥0) (L : J → ℝ) (H : ℝ≥0) :
    Measurable (fun z : ℝ × (J → C(Icc (0 : ℝ≥0) H, ℝ)) ↦
      compactOUEndpoint ν L H z.1 z.2) := by
  have hw : Measurable (fun z : ℝ × (J → C(Icc (0 : ℝ≥0) H, ℝ)) ↦
      compactOUDriver L H z.2) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    simp only [compactOUDriver, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
      ContinuousMap.sub_apply, ContinuousMap.comp_apply, ContinuousMap.const_apply, smul_eq_mul]
    fun_prop
  exact (ContinuousMap.measurable_eval (⟨H, H.coe_nonneg, le_rfl⟩ : HorizonTime (H : ℝ))).comp
    (ou_start_measurable H.coe_nonneg ν Prod.fst _ measurable_fst hw)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

/-- The explicit folded-normal two-tail law on the original loading row. -/
theorem compactOU_tail (hB : BrownianFiltration μ ℱ B)
    {ν : ℝ≥0} (hν : 0 < ν) (L : J → ℝ) (hL : 0 < loadNormSq L)
    {H : ℝ≥0} (hH : 0 < H) {x α : ℝ} (hx : 0 ≤ x) (hα : 0 ≤ α) :
    μ.real {ω | α ≤ compactOUEndpoint ν L H x (sourcePaths hB H ω)} =
      sw12Floor ν (Real.sqrt (loadNormSq L)) H x α := by
  have he : (fun ω ↦ compactOUEndpoint ν L H x (sourcePaths hB H ω)) =ᵐ[μ]
      startEndpoint ν (Real.sqrt (loadNormSq L)) x
        (ConstantOU.continuous_version hB L hL) H := by
    filter_upwards [common_source_version hB, ConstantOU.driver_original hB L hL H]
      with ω hs hd
    have hw : compactOUDriver L H (sourcePaths hB H ω) =
        ReflectedOU.loadedPath (Real.sqrt (loadNormSq L))
          (ConstantOU.continuous_version hB L hL) H ω := by
      ext t
      rw [hd t]
      simp only [compactOUDriver, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
        ContinuousMap.sub_apply, ContinuousMap.comp_apply, ContinuousMap.const_apply,
        smul_eq_mul, sourcePaths, BrownianTube.horizonPath, ContinuousMap.coe_mk]
      apply Finset.sum_congr rfl
      intro j _
      rw [hs j _, hs j 0]
      rfl
    simp only [compactOUEndpoint, startEndpoint, hw]
  have hev : {ω | α ≤ compactOUEndpoint ν L H x (sourcePaths hB H ω)} =ᵐ[μ]
      {ω | α ≤ startEndpoint ν (Real.sqrt (loadNormSq L)) x
        (ConstantOU.continuous_version hB L hL) H ω} :=
    he.mono fun _ h ↦ congrArg (α ≤ ·) h
  rw [measureReal_congr hev]
  have hV := (ConstantOU.normalized_brownian hB L hL).toIsPreBrownianReal.isBrownianReal_mk
  exact startEndpoint_sw12
    (BrownianFiltration.singleton_natural hV (ConstantOU.measurable_version hB L hL))
    hν (Real.sqrt_pos.mpr hL) (ConstantOU.continuous_version hB L hL)
    (ConstantOU.measurable_version hB L hL) (.of_forall fun _ _ ↦ rfl) hH hx hα

/-- The displayed C3 probability is uniformly positive, including x=0. -/
theorem compactOU_floor (hB : BrownianFiltration μ ℱ B)
    {ν : ℝ≥0} (hν : 0 < ν) (L : J → ℝ) (hL : 0 < loadNormSq L)
    {H : ℝ≥0} (hH : 0 < H) {x α : ℝ} (hx : 0 ≤ x) (hα : 0 < α) :
    0 < sw12Floor ν (Real.sqrt (loadNormSq L)) H 0 α ∧
      sw12Floor ν (Real.sqrt (loadNormSq L)) H 0 α ≤
        sw12Floor ν (Real.sqrt (loadNormSq L)) H x α := by
  have hV := (ConstantOU.normalized_brownian hB L hL).toIsPreBrownianReal.isBrownianReal_mk
  exact sw12Floor_minimum
    (BrownianFiltration.singleton_natural hV (ConstantOU.measurable_version hB L hL))
    hν (Real.sqrt_pos.mpr hL) (ConstantOU.continuous_version hB L hL)
    (ConstantOU.measurable_version hB L hL) (.of_forall fun _ _ ↦ rfl) hH hx hα

/-- Measurable threshold read of the constructed reflected comparison. -/
def compactOURead (ν : ℝ≥0) (L : J → ℝ) (H : ℝ≥0) (α : ℝ)
    (z : ℝ × (J → C(Icc (0 : ℝ≥0) H, ℝ))) : ℝ :=
  {p | α ≤ compactOUEndpoint ν L H p.1 p.2}.indicator (fun _ ↦ 1) z

theorem compactOURead_measurable (ν : ℝ≥0) (L : J → ℝ) (H : ℝ≥0) (α : ℝ) :
    Measurable (compactOURead ν L H α) :=
  measurable_const.indicator (measurableSet_le measurable_const
    (compactOUEndpoint_measurable ν L H))

theorem compactOURead_bounded (ν : ℝ≥0) (L : J → ℝ) (H : ℝ≥0) (α : ℝ)
    (z : ℝ × (J → C(Icc (0 : ℝ≥0) H, ℝ))) :
    0 ≤ compactOURead ν L H α z ∧ |compactOURead ν L H α z| ≤ 1 := by
  classical
  by_cases h : α ≤ compactOUEndpoint ν L H z.1 z.2 <;> simp [compactOURead, h]

/-- Fixing the entering value preserves joint endpoint measurability. -/
theorem compactOUEndpoint_section_measurable (ν : ℝ≥0) (L : J → ℝ) (H : ℝ≥0) (x : ℝ) :
    Measurable (fun y : J → C(Icc (0 : ℝ≥0) H, ℝ) ↦ compactOUEndpoint ν L H x y) := by
  have hp : Measurable (fun y : J → C(Icc (0 : ℝ≥0) H, ℝ) ↦ (x, y)) :=
    measurable_const.prodMk measurable_id
  convert (compactOUEndpoint_measurable ν L H).comp hp using 1
  rfl

theorem compactOURead_section (ν : ℝ≥0) (L : J → ℝ) (H : ℝ≥0) (α x : ℝ) :
    (fun y ↦ compactOURead ν L H α (x, y)) =
      {y | α ≤ compactOUEndpoint ν L H x y}.indicator (1 : (J → C(Icc (0 : ℝ≥0) H, ℝ)) → ℝ) :=
  rfl

omit [IsProbabilityMeasure μ] in
/-- A threshold read integrated against a pushforward law. This is a pure
measure identity and does not unfold a solution of a differential equation. -/
theorem indicator_tail_map {S : Type*} [MeasurableSpace S]
    (Y : Ω → S) (hY : Measurable Y) (f : S → ℝ) (hf : Measurable f) (α : ℝ) :
    (∫ y, {y | α ≤ f y}.indicator (1 : S → ℝ) y ∂Measure.map Y μ) =
      μ.real {ω | α ≤ f (Y ω)} := by
  have hs : MeasurableSet {y | α ≤ f y} := measurableSet_le measurable_const hf
  rw [integral_indicator_one hs, Measure.real, Measure.map_apply hY hs]
  rfl

/-- Integrate the original compact comparison at one fixed entering value. -/
theorem compactOU_average (hB : BrownianFiltration μ ℱ B)
    {ν : ℝ≥0} (hν : 0 < ν) (L : J → ℝ) (hL : 0 < loadNormSq L)
    {H : ℝ≥0} (hH : 0 < H) {α x : ℝ} (hα : 0 ≤ α) (hx : 0 ≤ x) :
    (∫ y, compactOURead ν L H α (x, y) ∂Measure.map (sourcePaths hB H) μ) =
      sw12Floor ν (Real.sqrt (loadNormSq L)) H x α := by
  have hi := indicator_tail_map (μ := μ) (sourcePaths hB H) (sourcePaths_measurable hB H)
    (fun y ↦ compactOUEndpoint ν L H x y)
    (compactOUEndpoint_section_measurable ν L H x) α
  rw [compactOURead_section]
  exact hi.trans (compactOU_tail hB hν L hL hH hx hα)

/-- Freeze a random nonnegative entering activity against the full original
future source window. The conditional expectation is given on the entire
entering filtration, rather than just on the entering coordinate. -/
theorem compactOU_conditional (hB : BrownianFiltration μ ℱ B)
    {ν : ℝ≥0} (hν : 0 < ν) (L : J → ℝ) (hL : 0 < loadNormSq L)
    (s : ℝ≥0) {H : ℝ≥0} (hH : 0 < H) {α : ℝ} (hα : 0 ≤ α)
    {X : Ω → ℝ} (hX : Measurable[ℱ s] X) (h0 : ∀ᵐ ω ∂μ, 0 ≤ X ω) :
    μ[fun ω ↦ compactOURead ν L H α (X ω, sourceWindow hB s H ω) | ℱ s] =ᵐ[μ]
      fun ω ↦ sw12Floor ν (Real.sqrt (loadNormSq L)) H (X ω) α := by
  have hi : @IndepFun Ω Ω (J → C(Icc (0 : ℝ≥0) H, ℝ)) mΩ (ℱ s) inferInstance
      id (sourceWindow hB s H) μ :=
    @sourceWindow_independent Ω J Ω mΩ (ℱ s) μ ℱ B inferInstance hB s H id measurable_id
  have hi' : Indep (MeasurableSpace.comap (sourceWindow hB s H) inferInstance) (ℱ s) μ := by
    simpa only [IndepFun_iff_Indep, MeasurableSpace.comap_id] using hi.symm
  have hmeas := (compactOURead_measurable ν L H α).comp
    ((hX.mono (ℱ.le s) le_rfl).prodMk (sourceWindow_measurable hB s H))
  have hint : Integrable (fun ω ↦ compactOURead ν L H α (X ω, sourceWindow hB s H ω)) μ :=
    Integrable.of_bound hmeas.aestronglyMeasurable 1
      (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using
        (compactOURead_bounded ν L H α (X ω, sourceWindow hB s H ω)).2)
  have hf := MathFin.condExp_comp_prodMk_of_indep (ℱ.le s) hX
    (sourceWindow_measurable hB s H).aemeasurable hi'
    (compactOURead_measurable ν L H α).stronglyMeasurable hint
  refine hf.trans ?_
  filter_upwards [h0] with ω hω
  rw [(sourceWindow_identDistrib hB s H).map_eq]
  exact compactOU_average hB hν L hL hH hα hω

end
end MindFormal.CompanionBounds
