import MindTag
import MindFormal.Example.A640SharedReports.PairTaskCertificate

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source.Pair
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω:Type*} [mΩ:MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
  {ℱ:Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]

/-- KM1.8--KM1.9 / L642. P: the original stochastic ground and any common
positive perturbation in the printed interval. H: no successful report,
learned bank or independent report errors. Steps: none. C: construct all
four fresh cases for AA, AB and BB at one positive 36-source amplitude;
their actual binary squared risks satisfy the printed strict comparison.
Every bounded forecast using only either prescribed homogeneous buffered
label channel retains the stronger 1/8 minus allowance lower bound. This
does not assert an information bound on analog inputs, timings or other
encoders; the alphabet is literally channel F, the selected actual labels. -/
@[clause "19.28" 26]
theorem result_pair_native_risks_L642 {epsilon:ℝ} (he:0<epsilon)
    (hemax:epsilon ≤ perturbation) (B:(Fin 2×Sources)→ℝ≥0→Ω→ℝ)
    (hB:BrownianFiltration μ ℱ B) (hnull:∀ s:Set Ω,μ s=0 → MeasurableSet[ℱ 0] s):
    ∃ hn:0<amplitude,∃ F:Bundle he hn hB,
      nativeRisk F 1 conjunction ≤ 1/256 ∧
      1/4-1/256 ≤ nativeRisk F 0 conjunction ∧
      1/4-1/256 ≤ nativeRisk F 2 conjunction ∧
      nativeRisk F 1 conjunction<nativeRisk F 0 conjunction ∧
      nativeRisk F 1 conjunction<nativeRisk F 2 conjunction ∧
      ∀ f:Bool×Bool→ℝ,(∀ w,f w∈Icc (0:ℝ) 1) →
        1/8-1/256 ≤ forecastRisk F 0 f ∧ 1/8-1/256 ≤ forecastRisk F 2 f:=by
  obtain ⟨hn,⟨F⟩⟩:=bundle he hemax hB hnull
  have h:=conjunction_native_risks F
  exact ⟨hn,F,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,
    fun f hf ↦ homogeneous_forecast_floor F f hf⟩

/-- KM1.8a / L642. P: the same original pair ground, with arbitrary task
tables in [0,1] and independently declared task-unit communication costs.
H: only the printed positive perturbation interval. Steps: none. C: the
internally constructed fixed native decoders have the entire exact
comparison map (all three identities, all best regions and all ties),
individual 1/256 risk errors, 2/256 gap errors, all three sufficient native
regions and all cost-adjusted strict transfers. TaskCertificate exposes
each formula; comparison ties are not promoted to native ties. The two
named homogeneous-best tasks retain their strict native order. -/
@[clause "19.28" 27]
theorem result_pair_task_regions_L642 {epsilon:ℝ} (he:0<epsilon)
    (hemax:epsilon ≤ perturbation) (B:(Fin 2×Sources)→ℝ≥0→Ω→ℝ)
    (hB:BrownianFiltration μ ℱ B) (hnull:∀ s:Set Ω,μ s=0 → MeasurableSet[ℱ 0] s):
    ∃ hn:0<amplitude,∃ F:Bundle he hn hB,
      (∀ Z:Bool→Bool→ℝ,(∀ P Q,Z P Q∈Icc (0:ℝ) 1) →
        ∀ cost:Fin 3→ℝ,TaskCertificate F Z cost) ∧
      (nativeRisk F 0 (fun P _ ↦ bit P)<nativeRisk F 1 (fun P _ ↦ bit P) ∧
        nativeRisk F 0 (fun P _ ↦ bit P)<nativeRisk F 2 (fun P _ ↦ bit P)) ∧
      (nativeRisk F 2 (fun P Q ↦ (1-bit P)*bit Q)<nativeRisk F 1 (fun P Q ↦ (1-bit P)*bit Q) ∧
        nativeRisk F 2 (fun P Q ↦ (1-bit P)*bit Q)<nativeRisk F 0 (fun P Q ↦ (1-bit P)*bit Q)):=by
  obtain ⟨hn,⟨F⟩⟩:=bundle he hemax hB hnull
  exact ⟨hn,F,fun Z hZ cost ↦ task_certificate F Z hZ cost,native_named_tasks F⟩

end
end MindFormal.A640SharedReports.Source.Pair
