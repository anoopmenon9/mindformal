import MindFormal.Example.A640SharedReports.PairTasks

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
  {B:(Fin 2×Sources)→ℝ≥0→Ω→ℝ} {epsilon noise:ℝ}
  {he:0<epsilon} {hn:0<noise} {hB:BrownianFiltration μ ℱ B}

/-- The complete task map for the fixed acquired binary decoders. Exact
comparison ties and regions are kept separate from native sufficient
margins. Every arbitrary declared communication charge stays in its own
task units in both the gap error and the transferred strict order. -/
structure TaskCertificate (F:Bundle he hn hB) (Z:Bool→Bool→ℝ) (cost:Fin 3→ℝ):Prop where
  differences:
    loss4 Z (idealAnswer 1)-loss4 Z (idealAnswer 0)=(2*Z true false-1)/4 ∧
    loss4 Z (idealAnswer 1)-loss4 Z (idealAnswer 2)=(1-2*Z true true)/4 ∧
    loss4 Z (idealAnswer 0)-loss4 Z (idealAnswer 2)=(1-Z true false-Z true true)/2
  regions:
    ((loss4 Z (idealAnswer 1)<loss4 Z (idealAnswer 0) ∧
      loss4 Z (idealAnswer 1)<loss4 Z (idealAnswer 2)) ↔ Z true false<1/2 ∧ 1/2<Z true true) ∧
    ((loss4 Z (idealAnswer 0)<loss4 Z (idealAnswer 1) ∧
      loss4 Z (idealAnswer 0)<loss4 Z (idealAnswer 2)) ↔
      1/2<Z true false ∧ 1<Z true false+Z true true) ∧
    ((loss4 Z (idealAnswer 2)<loss4 Z (idealAnswer 1) ∧
      loss4 Z (idealAnswer 2)<loss4 Z (idealAnswer 0)) ↔
      Z true true<1/2 ∧ Z true false+Z true true<1) ∧
    (loss4 Z (idealAnswer 1)=loss4 Z (idealAnswer 0) ↔ Z true false=1/2) ∧
    (loss4 Z (idealAnswer 1)=loss4 Z (idealAnswer 2) ↔ Z true true=1/2) ∧
    (loss4 Z (idealAnswer 0)=loss4 Z (idealAnswer 2) ↔ Z true false+Z true true=1)
  riskErrors:∀ k,|nativeRisk F k Z-loss4 Z (idealAnswer k)| ≤ 1/256
  gapErrors:
    |(nativeRisk F 1 Z-nativeRisk F 0 Z)-(2*Z true false-1)/4| ≤ 2/256 ∧
    |(nativeRisk F 1 Z-nativeRisk F 2 Z)-(1-2*Z true true)/4| ≤ 2/256 ∧
    |(nativeRisk F 0 Z-nativeRisk F 2 Z)-(1-Z true false-Z true true)/2| ≤ 2/256
  nativeRegions:
    (Z true false<1/2-4/256 → 1/2+4/256<Z true true →
      nativeRisk F 1 Z<nativeRisk F 0 Z ∧ nativeRisk F 1 Z<nativeRisk F 2 Z) ∧
    (1/2+4/256<Z true false → 1+4/256<Z true false+Z true true →
      nativeRisk F 0 Z<nativeRisk F 1 Z ∧ nativeRisk F 0 Z<nativeRisk F 2 Z) ∧
    (Z true true<1/2-4/256 → Z true false+Z true true<1-4/256 →
      nativeRisk F 2 Z<nativeRisk F 1 Z ∧ nativeRisk F 2 Z<nativeRisk F 0 Z)
  costErrors:∀ k l,
    |((nativeRisk F k Z+cost k)-(nativeRisk F l Z+cost l))-
      ((loss4 Z (idealAnswer k)+cost k)-(loss4 Z (idealAnswer l)+cost l))| ≤ 2/256
  costOrder:∀ k l,loss4 Z (idealAnswer k)+cost k+2/256<loss4 Z (idealAnswer l)+cost l →
    nativeRisk F k Z+cost k<nativeRisk F l Z+cost l

theorem task_certificate (F:Bundle he hn hB) (Z:Bool→Bool→ℝ)
    (hZ:∀ P Q,Z P Q∈Icc (0:ℝ) 1) (cost:Fin 3→ℝ):TaskCertificate F Z cost:=
  ⟨ideal_task_differences Z,ideal_task_regions Z,
    fun k ↦ native_risk_transfer F k Z hZ,task_gap_transfer F Z hZ,
    native_task_regions F Z hZ,cost_gap_transfer F Z hZ cost,native_cost_order F Z hZ cost⟩

end
end MindFormal.A640SharedReports.Source.Pair
