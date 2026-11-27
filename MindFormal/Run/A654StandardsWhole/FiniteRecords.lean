import MindFormal.Run.A654StandardsWhole.Record
import MindFormal.Run.A640Standards.CompletionDistance

set_option linter.style.header false

namespace MindFormal.A654StandardsWhole
noncomputable section
open Set MeasureTheory ProbabilityTheory A640Standards FiniteDecision
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem choice_push {Ω M D : Type*} [MeasurableSpace Ω] [Fintype M]
    [MeasurableSpace M] [MeasurableSingletonClass M]
    [MeasurableSpace D] [MeasurableSingletonClass D]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (read : Ω → M) (hm : Measurable read)
    (f : M → D) : MarkError.push (choiceMass μ read) f = choiceMass μ (f ∘ read) := by
  funext d
  have hmeas : Measurable (f ∘ read) := (measurable_of_countable f).comp hm
  have hs : MeasurableSet {ω | f (read ω) = d} := by
    convert hmeas (measurableSet_singleton d) using 1
    ext ω; simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, Function.comp_apply]
  have he := choice_integral μ read hm (fun m ↦ if f m = d then (1 : ℝ) else 0)
  have hi : (fun ω ↦ if f (read ω) = d then (1 : ℝ) else 0) =
      {ω | f (read ω) = d}.indicator (fun _ ↦ (1 : ℝ)) := by
    funext ω; simp [Set.indicator]
  rw [hi, integral_indicator_const 1 hs,
    smul_eq_mul, mul_one] at he
  simpa only [MarkError.push, mean, mul_ite, mul_one, mul_zero, choiceMass,
    Function.comp_apply] using he.symm

end
end MindFormal.A654StandardsWhole
