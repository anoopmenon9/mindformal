import MindFormal.Tools.A640Standards.CompletionMass
import MindFormal.Tools.A640Standards.HistoryRegret
import MindFormal.Run.MarkedRows

set_option linter.style.header false

namespace MindFormal.A640Standards.CompletionMass
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators
attribute [local instance] Classical.decEq

variable {Ω M : Type*} [MeasurableSpace Ω] [Fintype M]
  [MeasurableSpace M] [MeasurableSingletonClass M]
  (μ : Measure Ω) [IsProbabilityMeasure μ] (read : Ω → M) (hm : Measurable read)
  (ok : M → Bool)

def completeEvent : Set Ω := {ω | ok (read ω) = true}

include hm

omit [Fintype M] in
theorem event_measurable [Finite M] : MeasurableSet (completeEvent read ok) := by
  let : Fintype M := Fintype.ofFinite M
  exact ((measurable_of_countable ok).comp hm) (measurableSet_singleton true)

theorem event_mass : μ.real (completeEvent read ok) = accepted (choiceMass μ read) ok := by
  have he := MarkedMass.ofLaw_accepted μ read hm ok
  have hi : (fun ω ↦ if ok (read ω) then (1 : ℝ) else 0) =
      (completeEvent read ok).indicator (fun _ ↦ (1 : ℝ)) := by
    funext ω
    by_cases h : ok (read ω) = true <;> simp [completeEvent, Set.indicator, h]
  rw [hi, integral_indicator_const 1 (event_measurable read hm ok), smul_eq_mul,
    mul_one] at he
  exact he.symm

/-- The conditional finite law is derived from the actual record measure.
The completion flag can include free sampling and all off-menu checks. -/
theorem conditional_read :
    choiceMass (cond μ (completeEvent read ok)) read =
      conditioned (choiceMass μ read) ok := by
  funext m
  rw [choiceMass, measureReal_def, cond_apply (event_measurable read hm ok),
    ENNReal.toReal_mul, ENNReal.toReal_inv]
  by_cases h : ok m = true
  · have he : completeEvent read ok ∩ {ω | read ω = m} = {ω | read ω = m} := by
      ext ω
      simp only [mem_inter_iff, mem_ofPred_eq, completeEvent]
      constructor
      · exact And.right
      · intro hw
        exact ⟨by simpa only [hw] using h, hw⟩
    rw [he]
    change (μ.real (completeEvent read ok))⁻¹ * choiceMass μ read m = _
    rw [event_mass μ read hm ok]
    simp [conditioned, h, div_eq_mul_inv, mul_comm]
  · have he : completeEvent read ok ∩ {ω | read ω = m} = ∅ := by
      ext ω
      simp only [mem_inter_iff, mem_ofPred_eq, completeEvent, mem_empty_iff_false,
        iff_false, not_and]
      intro hw heq
      exact h (by simpa only [heq] using hw)
    rw [he]
    simp [conditioned, h]

/-- The fully labelled actual record law pays its missing mass exactly.
A subsequent finite decoding cannot increase this cost. -/
theorem actual_distance {C : Type*} [Fintype C]
    (positive : 0 < μ.real (completeEvent read ok)) (decode : M → C) :
    MarkError.tv (MarkError.push (choiceMass μ read) decode)
      (MarkError.push (choiceMass (cond μ (completeEvent read ok)) read) decode) ≤
        1 - μ.real (completeEvent read ok) := by
  rw [conditional_read μ read hm ok, event_mass μ read hm ok]
  exact decoded_distance (choiceMass μ read) ok (choice_probability μ read hm)
    (by simpa only [event_mass μ read hm ok] using positive) decode

end
end MindFormal.A640Standards.CompletionMass
