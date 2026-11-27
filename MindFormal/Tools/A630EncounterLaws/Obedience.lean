import MindFormal.Tools.A630EncounterLaws.Kernels
import MindFormal.Tools.A654StandardsWhole.RecordPrice

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A630EncounterLaws
noncomputable section
open Set MeasureTheory ProbabilityTheory Page A617Market A640Standards.KernelError

variable {Y : Type*} [MeasurableSpace Y]

/-- Every signal-measurable deviation is evaluated on the same complete
record law, including missing outcomes with their declared bounded
payoffs. The unnormalized obedience bill is 2 U epsilon. -/
theorem signal_obedience (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (signal : Set Y) (hs : MeasurableSet signal) (obey deviate : Y → ℝ)
    (ho : Measurable obey) (hd : Measurable deviate) {U ε : ℝ}
    (range : ∀ y, obey y ∈ Icc 0 U ∧ deviate y ∈ Icc 0 U)
    (error : totalVariation P Q ≤ ε) :
    |(∫ y, signal.indicator (fun y ↦ obey y-deviate y) y ∂P)-
      (∫ y, signal.indicator (fun y ↦ obey y-deviate y) y ∂Q)| ≤ 2*U*ε := by
  have hU : 0 ≤ U := by
    have hne : Nonempty Y := nonempty_of_isProbabilityMeasure P
    exact (range (Classical.choice hne)).1.1.trans (range (Classical.choice hne)).1.2
  have bounds (y : Y) : -U ≤ signal.indicator (fun y ↦ obey y-deviate y) y ∧
      signal.indicator (fun y ↦ obey y-deviate y) y ≤ -U+2*U := by
    by_cases hy : y ∈ signal
    · rw [indicator_of_mem hy]
      constructor <;> linarith [(range y).1.1,(range y).1.2,(range y).2.1,(range y).2.2]
    · rw [indicator_of_notMem hy]
      constructor <;> linarith
  have hb := A640Standards.KernelError.oscillation P Q
    (signal.indicator (fun y ↦ obey y-deviate y))
    ((ho.sub hd).indicator hs) (by positivity : 0 ≤ 2*U) bounds
  exact hb.trans (mul_le_mul_of_nonneg_left error (by positivity))

/-- Strict unnormalized reference margins survive the complete record
error. Dividing them is justified only after a positive actual signal
mass is available. A zero margin yields no strict-obedience assertion. -/
theorem strict_signal_obedience (P Q : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (signal : Set Y) (hs : MeasurableSet signal) (obey deviate : Y → ℝ)
    (ho : Measurable obey) (hd : Measurable deviate) {U ε d : ℝ}
    (range : ∀ y, obey y ∈ Icc 0 U ∧ deviate y ∈ Icc 0 U)
    (error : totalVariation P Q ≤ ε)
    (strict : 2*U*ε < ∫ y, signal.indicator (fun y ↦ obey y-deviate y) y ∂Q)
    (positive : 0 < d) (mass : d ≤ P.real signal) :
    0 < (∫ y, signal.indicator (fun y ↦ obey y-deviate y) y ∂P) ∧
      0 < ∫ y, obey y-deviate y ∂cond P signal := by
  have hb := signal_obedience P Q signal hs obey deviate ho hd range error
  have hp : 0 < (∫ y, signal.indicator (fun y ↦ obey y-deviate y) y ∂P) := by
    linarith [(abs_le.mp hb).1]
  refine ⟨hp,?_⟩
  rw [A654StandardsWhole.conditioned_integral P signal hs]
  exact div_pos hp (positive.trans_le mass)

end
end MindFormal.A630EncounterLaws
