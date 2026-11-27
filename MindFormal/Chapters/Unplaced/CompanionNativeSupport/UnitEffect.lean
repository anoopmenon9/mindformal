import MindFormal.Run.CompanionNativeSupport.FiniteRecordConsequences
import MindTag
set_option linter.style.header false

namespace MindFormal.CompanionNativeSupport
noncomputable section
open scoped NNReal

/-- 06.13.3. At eight complete admitted native experiment corners, apply
one common read to their actual finite focus/action records. Positive base
probability and zero first and second proper effects exclude unit third effect.
The probability cap proves this for all admitted experiments, hence also every
printed constant-noise legal-world subclass. Positive base is the registered
target's explicit hypothesis; native support is not silently assumed or claimed.
Full II/III/D4 and both clocks remain in each constructed record. -/
@[clause "06.13" 3]
theorem result_06_13_3 {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : Fin 8 → StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (read : (Bool → ℕ → ActionSlot (Fin N)) → Bool) :
    let p := fun j ↦ finiteRecordProbability (E j) H read
    0 < p 0 → p 1-p 0 = 0 → p 2-p 0 = 0 → p 4-p 0 = 0 →
      p 3-p 1-p 2+p 0 = 0 → p 5-p 1-p 4+p 0 = 0 → p 6-p 2-p 4+p 0 = 0 →
      p 7-p 3-p 5-p 6+p 1+p 2+p 4-p 0 ≠ 1 :=
  native_positive_base_excludes_unit_cube E H read

end
end MindFormal.CompanionNativeSupport
