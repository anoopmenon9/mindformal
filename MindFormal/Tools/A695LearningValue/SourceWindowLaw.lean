import MindFormal.Tools.A695LearningValue.SourceWindow

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory
open DeterministicBrownianShift DeterministicBrownianShift.Joint
open scoped NNReal

variable {Ω J : Type*} [MeasurableSpace Ω] [Finite J]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : J → ℝ≥0 → Ω → ℝ}

/-- Original future increments have the same joint compact-path law as
the original sources. No native run or independent restart is substituted. -/
theorem sourceWindow_identDistrib (hB : BrownianFiltration μ ℱ B) (s H : ℝ≥0) :
    IdentDistrib (sourceWindow hB s H) (sourcePaths hB H) μ μ := by
  let := Fintype.ofFinite J
  let R : (J → ℝ≥0 → ℝ) → (J × Icc (0 : ℝ≥0) H → ℝ) := fun x p ↦ x p.1 p.2
  have hmR : Measurable R := Measurable.of_eval fun p ↦
    (measurable_pi_apply (p.2 : ℝ≥0)).comp (measurable_pi_apply p.1)
  have hmB : Measurable (fun ω j t ↦ B j t ω) :=
    Measurable.of_eval fun j ↦ Measurable.of_eval fun t ↦ hB.measurable j t
  have hraw : μ.map (fun ω (p : J × Icc (0 : ℝ≥0) H) ↦
      windowBrownian B s p.1 p.2 ω)=
      μ.map (fun ω (p : J × Icc (0 : ℝ≥0) H) ↦ B p.1 p.2 ω) := by
    change μ.map (R ∘ BrownianFiltration.future B s)=μ.map (R ∘ (fun ω j t ↦ B j t ω))
    rw [← Measure.map_map hmR (hB.measurable_future s),← Measure.map_map hmR hmB,
      hB.map_future s,hB.map_paths]
  let hS := window_brownian_filtration hB s
  have hx : (fun ω (p : J × Icc (0 : ℝ≥0) H) ↦ continuousSource hS p.1 p.2 ω)=ᵐ[μ]
      (fun ω (p : J × Icc (0 : ℝ≥0) H) ↦ windowBrownian B s p.1 p.2 ω) := by
    filter_upwards [common_source_version hS] with ω hω
    funext p
    exact hω p.1 p.2
  have hy : (fun ω (p : J × Icc (0 : ℝ≥0) H) ↦ continuousSource hB p.1 p.2 ω)=ᵐ[μ]
      (fun ω (p : J × Icc (0 : ℝ≥0) H) ↦ B p.1 p.2 ω) := by
    filter_upwards [common_source_version hB] with ω hω
    funext p
    exact hω p.1 p.2
  have he : μ.map (fun ω (p : J × Icc (0 : ℝ≥0) H) ↦ continuousSource hS p.1 p.2 ω)=
      μ.map (fun ω (p : J × Icc (0 : ℝ≥0) H) ↦ continuousSource hB p.1 p.2 ω) := by
    rw [Measure.map_congr hx,Measure.map_congr hy]
    exact hraw
  exact ⟨(sourceWindow_measurable hB s H).aemeasurable,
    (sourcePaths_measurable hB H).aemeasurable,
    map_joint_horizonPath_eq (continuousSource_measurable hS) (continuousSource_measurable hB)
      (continuousSource_continuous hS) (continuousSource_continuous hB) H he⟩

end
end MindFormal.A695LearningValue
