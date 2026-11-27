import MindFormal.Example.A640SharedReports.PairRisk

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

theorem ideal_task_differences (Z:Bool→Bool→ℝ):
    loss4 Z (idealAnswer 1)-loss4 Z (idealAnswer 0)=(2*Z true false-1)/4 ∧
    loss4 Z (idealAnswer 1)-loss4 Z (idealAnswer 2)=(1-2*Z true true)/4 ∧
    loss4 Z (idealAnswer 0)-loss4 Z (idealAnswer 2)=(1-Z true false-Z true true)/2:=
  reference_task_differences Z

theorem ideal_task_regions (Z:Bool→Bool→ℝ):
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
    (loss4 Z (idealAnswer 0)=loss4 Z (idealAnswer 2) ↔ Z true false+Z true true=1):=by
  have h:=ideal_task_differences Z
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals constructor
  all_goals first | (rintro ⟨ha,hb⟩;constructor <;> linarith [h.1,h.2.1,h.2.2]) |
    (intro ha;linarith [h.1,h.2.1,h.2.2])

/-- Both native risk errors and every separately declared task cost are
kept in a comparison gap. Costs cancel only between the same actual and
reference protocol; no delivery element is silently declared task utility. -/
theorem cost_gap_transfer (F:Bundle he hn hB) (Z:Bool→Bool→ℝ)
    (hZ:∀ P Q,Z P Q∈Icc (0:ℝ) 1) (cost:Fin 3→ℝ) (k l:Fin 3):
    |((nativeRisk F k Z+cost k)-(nativeRisk F l Z+cost l))-
      ((loss4 Z (idealAnswer k)+cost k)-(loss4 Z (idealAnswer l)+cost l))| ≤ 2/256:=by
  have hk:=abs_le.mp (native_risk_transfer F k Z hZ)
  have hl:=abs_le.mp (native_risk_transfer F l Z hZ)
  rw [abs_le]
  constructor <;> linarith [hk.1,hk.2,hl.1,hl.2]

theorem task_gap_transfer (F:Bundle he hn hB) (Z:Bool→Bool→ℝ)
    (hZ:∀ P Q,Z P Q∈Icc (0:ℝ) 1):
    |(nativeRisk F 1 Z-nativeRisk F 0 Z)-(2*Z true false-1)/4| ≤ 2/256 ∧
    |(nativeRisk F 1 Z-nativeRisk F 2 Z)-(1-2*Z true true)/4| ≤ 2/256 ∧
    |(nativeRisk F 0 Z-nativeRisk F 2 Z)-(1-Z true false-Z true true)/2| ≤ 2/256:=by
  have h:=ideal_task_differences Z
  simpa only [add_zero,h.1,h.2.1,h.2.2] using
    And.intro (cost_gap_transfer F Z hZ (fun _ ↦ 0) 1 0)
      (And.intro (cost_gap_transfer F Z hZ (fun _ ↦ 0) 1 2)
        (cost_gap_transfer F Z hZ (fun _ ↦ 0) 0 2))

theorem native_task_regions (F:Bundle he hn hB) (Z:Bool→Bool→ℝ)
    (hZ:∀ P Q,Z P Q∈Icc (0:ℝ) 1):
    (Z true false<1/2-4/256 → 1/2+4/256<Z true true →
      nativeRisk F 1 Z<nativeRisk F 0 Z ∧ nativeRisk F 1 Z<nativeRisk F 2 Z) ∧
    (1/2+4/256<Z true false → 1+4/256<Z true false+Z true true →
      nativeRisk F 0 Z<nativeRisk F 1 Z ∧ nativeRisk F 0 Z<nativeRisk F 2 Z) ∧
    (Z true true<1/2-4/256 → Z true false+Z true true<1-4/256 →
      nativeRisk F 2 Z<nativeRisk F 1 Z ∧ nativeRisk F 2 Z<nativeRisk F 0 Z):=by
  have h:=task_gap_transfer F Z hZ
  have ha:=abs_le.mp h.1
  have hb:=abs_le.mp h.2.1
  have hc:=abs_le.mp h.2.2
  refine ⟨?_,?_,?_⟩ <;> intro hx hy <;> constructor <;>
    linarith [ha.1,ha.2,hb.1,hb.2,hc.1,hc.2]

theorem native_named_tasks (F:Bundle he hn hB):
    (nativeRisk F 0 (fun P _ ↦ bit P)<nativeRisk F 1 (fun P _ ↦ bit P) ∧
      nativeRisk F 0 (fun P _ ↦ bit P)<nativeRisk F 2 (fun P _ ↦ bit P)) ∧
    (nativeRisk F 2 (fun P Q ↦ (1-bit P)*bit Q)<nativeRisk F 1 (fun P Q ↦ (1-bit P)*bit Q) ∧
      nativeRisk F 2 (fun P Q ↦ (1-bit P)*bit Q)<nativeRisk F 0 (fun P Q ↦ (1-bit P)*bit Q)):=by
  constructor
  · exact (native_task_regions F (fun P _ ↦ bit P) (fun P _ ↦ bit_unit P)).2.1
      (by norm_num [bit]) (by norm_num [bit])
  · apply (native_task_regions F (fun P Q ↦ (1-bit P)*bit Q) (by
      intro P Q;cases P <;> cases Q <;> norm_num [bit])).2.2
      <;> norm_num [bit]

theorem native_cost_order (F:Bundle he hn hB) (Z:Bool→Bool→ℝ)
    (hZ:∀ P Q,Z P Q∈Icc (0:ℝ) 1) (cost:Fin 3→ℝ) (k l:Fin 3)
    (gap:loss4 Z (idealAnswer k)+cost k+2/256<loss4 Z (idealAnswer l)+cost l):
    nativeRisk F k Z+cost k<nativeRisk F l Z+cost l:=by
  have h:=abs_le.mp (cost_gap_transfer F Z hZ cost k l)
  linarith [h.2]

end
end MindFormal.A640SharedReports.Source.Pair
