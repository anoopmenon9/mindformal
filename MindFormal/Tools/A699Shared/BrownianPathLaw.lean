import MindFormal.Tools.A699Shared.ScalarFloor
import MindFormal.Tools.A699Shared.PassageTime
import Mathlib.Probability.Process.FiniteDimensionalLaws
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

theorem continuous_paths_identDistrib {Ω Ω' T : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [TopologicalSpace T]
    [SecondCountableTopology T] [LocallyCompactSpace T]
    {μ : Measure Ω} {ν : Measure Ω'}
    {X : Ω → C(T, ℝ)} {Y : Ω' → C(T, ℝ)} (hmX : Measurable X) (hmY : Measurable Y)
    (h : IdentDistrib (fun ω t ↦ X ω t) (fun ω t ↦ Y ω t) μ ν) :
    IdentDistrib X Y μ ν := by
  let ev : C(T, ℝ) → T → ℝ := fun f t ↦ f t
  have hm : Measurable ev := Measurable.of_eval fun t ↦ ContinuousMap.measurable_eval t
  have he : (inferInstance : MeasurableSpace C(T, ℝ)) =
      MeasurableSpace.comap ev inferInstance := by
    change borel C(T, ℝ) = MeasurableSpace.comap ev
      (⨆ t : T, (borel ℝ).comap (fun f : T → ℝ ↦ f t))
    simp only [ContinuousMap.borel_eq_iSup_comap_eval, MeasurableSpace.comap_iSup,
      MeasurableSpace.comap_comp]
    rfl
  refine ⟨hmX.aemeasurable, hmY.aemeasurable, ?_⟩
  ext S hS
  have hS' : MeasurableSet[MeasurableSpace.comap ev inferInstance] S := he ▸ hS
  obtain ⟨D, hD, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hS'
  rw [Measure.map_apply hmX (hD.preimage hm), Measure.map_apply hmY (hD.preimage hm)]
  exact h.measure_mem_eq hD

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W V : ℝ≥0 → Ω → ℝ}

theorem brownian_product_law (hW : IsBrownianReal W μ) (hV : IsBrownianReal V μ)
    (hmW : ∀ t, Measurable (W t)) (hmV : ∀ t, Measurable (V t)) :
    IdentDistrib (fun ω t ↦ W t ω) (fun ω t ↦ V t ω) μ μ := by
  have hmW : AEMeasurable (fun ω t ↦ W t ω) μ :=
    (Measurable.of_eval hmW).aemeasurable
  have hmV : AEMeasurable (fun ω t ↦ V t ω) μ :=
    (Measurable.of_eval hmV).aemeasurable
  refine ⟨hmW, hmV, (map_eq_iff_forall_finset_map_restrict_eq hmW hmV).mpr ?_⟩
  intro I
  exact (hW.hasLaw I).map_eq.trans (hV.hasLaw I).map_eq.symm

theorem loaded_brownian_path_law (hW : IsBrownianReal W μ) (hV : IsBrownianReal V μ)
    (hmW : ∀ t, Measurable (W t)) (hmV : ∀ t, Measurable (V t))
    (hcW : ∀ ω, Continuous fun t ↦ W t ω) (hcV : ∀ ω, Continuous fun t ↦ V t ω)
    (χ : ℝ) (H : ℝ≥0) :
    IdentDistrib (ReflectedOU.loadedPath χ hcW H) (ReflectedOU.loadedPath χ hcV H) μ μ := by
  apply continuous_paths_identDistrib
  · exact ContinuousMap.measurable_iff_eval.mpr fun t ↦
      ((hmW ⟨t, t.property.1⟩).sub (hmW 0)).const_mul χ
  · exact ContinuousMap.measurable_iff_eval.mpr fun t ↦
      ((hmV ⟨t, t.property.1⟩).sub (hmV 0)).const_mul χ
  have hf : Measurable (fun f : ℝ≥0 → ℝ ↦ fun t : HorizonTime (H : ℝ) ↦
      χ * (f ⟨t, t.property.1⟩ - f 0)) := by
    fun_prop
  exact (brownian_product_law hW hV hmW hmV).comp hf

/-- Actual zero-start, zero-target reflected passage probability, with
the closed probe interval and its native first-hit endpoint convention. -/
def zeroTargetPassage (ν : ℝ≥0) (χ : ℝ)
    (hc : ∀ ω, Continuous fun t ↦ W t ω) (H : ℝ≥0) (α : ℝ) : ℝ :=
  μ.real {ω | ouFirstHit H.coe_nonneg ν 0 0 α (ReflectedOU.loadedPath χ hc H ω) ≤ H}

theorem zeroTargetPassage_eq (hW : IsBrownianReal W μ) (hV : IsBrownianReal V μ)
    (hmW : ∀ t, Measurable (W t)) (hmV : ∀ t, Measurable (V t))
    (hcW : ∀ ω, Continuous fun t ↦ W t ω) (hcV : ∀ ω, Continuous fun t ↦ V t ω)
    (ν : ℝ≥0) (χ : ℝ) (H : ℝ≥0) (α : ℝ) :
    zeroTargetPassage (μ := μ) ν χ hcW H α = zeroTargetPassage (μ := μ) ν χ hcV H α := by
  have h := (loaded_brownian_path_law hW hV hmW hmV hcW hcV χ H).comp
    (ouFirstHit_measurable H.coe_nonneg ν 0 0 α)
  exact congrArg ENNReal.toReal (h.measure_mem_eq (measurableSet_Iic (a := (H : ℝ≥0∞))))

/-- Positivity is derived from the evaluated reflected Gaussian endpoint,
which is a subset of the actual passage event. This does not replace the
passage probability by an endpoint approximation. -/
theorem zeroTargetPassage_pos (hW : IsBrownianReal W μ)
    (hm : ∀ t, Measurable (W t)) (hc : ∀ ω, Continuous fun t ↦ W t ω)
    {ν : ℝ≥0} (hν : 0 < ν) {χ : ℝ} (hχ : 0 < χ)
    {H : ℝ≥0} (hH : 0 < H) {α : ℝ} (hα : 0 < α) :
    0 < zeroTargetPassage (μ := μ) ν χ hc H α := by
  have hB := BrownianFiltration.singleton_natural hW hm
  have h := awareness_passage_floor hB hν hχ hc hm (.of_forall fun _ _ ↦ rfl)
    hH hα (fun ω ↦ scalarOU H.coe_nonneg ν 0 0 (ReflectedOU.loadedPath χ hc H ω))
    (fun _ _ ↦ 0) (.of_forall fun ω ↦ scalarOU_dynamics H.coe_nonneg ν 0
      (le_refl 0) (ReflectedOU.loadedPath χ hc H ω)) (.of_forall fun _ _ ↦ le_rfl)
  apply h.1.trans_le
  simpa only [zeroTargetPassage, ouFirstHit, compactFirstHit_horizon_iff] using h.2

end
end MindFormal.A699Shared
