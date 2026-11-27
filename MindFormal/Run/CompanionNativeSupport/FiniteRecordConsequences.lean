import MindFormal.Run.SupportRecords
import MindFormal.Tools.CompanionNativeSupport.CountableRecords
set_option linter.style.header false

namespace MindFormal.CompanionNativeSupport
noncomputable section
open MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- A common finite-record read applied to the actual two native clocks;
each corner retains its own complete admitted experiment and causal world. -/
def finiteRecordProbability (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (read : (Bool → ℕ → ActionSlot (Fin N)) → Bool) : ℝ :=
  E.ground.μ.real {ω | read (fun c k ↦ E.supportRecord H c k ω) = true}

/-- The printed positive-base unit-effect exclusion needs only the
probability cap, so it holds even beyond the constant full-rank subclass.
Positive base and vanishing proper effects are the target's hypotheses. -/
theorem native_positive_base_excludes_unit_cube
    (E : Fin 8 → StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (read : (Bool → ℕ → ActionSlot (Fin N)) → Bool) :
    let p := fun j ↦ finiteRecordProbability (E j) H read
    0 < p 0 → p 1-p 0 = 0 → p 2-p 0 = 0 → p 4-p 0 = 0 →
      p 3-p 1-p 2+p 0 = 0 → p 5-p 1-p 4+p 0 = 0 → p 6-p 2-p 4+p 0 = 0 →
      p 7-p 3-p 5-p 6+p 1+p 2+p 4-p 0 ≠ 1 := by
  intro p hbase h1 h2 h4 h3 h5 h6
  let := (E 7).ground.probability
  exact positive_base_excludes_unit_cube p
    hbase measureReal_le_one h1 h2 h4 h3 h5 h6

end
end MindFormal.CompanionNativeSupport
