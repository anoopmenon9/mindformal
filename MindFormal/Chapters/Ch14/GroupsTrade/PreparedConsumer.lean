import MindFormal.Example.GroupsTrade.Certificates
import MindFormal.Chapters.Ch14.GroupsTrade.FiniteOwner
set_option linter.style.header false
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false

/-! The prepared heterogeneous primitive example uses exactly the universal
finite native comparison. There is one funded offer, not an exhaustive sweep.
The two arms retain their own actual histories, writers, noise and returns. -/

namespace MindFormal.GroupsTrade
noncomputable section
open GroupsWorld MeasureTheory ProbabilityTheory Set
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ContractPresentation.Coord → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B}

theorem prepared_finite_comparison
    (r : Continuation (hB := hB) (initialTarget := false)) (L : r.Regulator)
    (s : Continuation (hB := hB) (initialTarget := true)) (M : s.Regulator)
    (c : r.InputCoding) :
    μ.real {ω | (protocol r L).owner 1 ω ≠ true} ≤ 0 ∧
    μ.real {ω | (protocol s M).owner 1 ω ≠ true} ≤ 0 ∧
    Page.totalVariation (μ.map ((protocol r L).owner 1))
      (μ.map ((protocol s M).owner 1)) ≤ 0 := by
  have h := finite_native_owner_comparison (nativeExperiment r L) (nativeExperiment s M)
    (protocol r L) (protocol s M) 1 (fun _ ↦ 1)
    (finiteOpportunities r L c) (finiteProtection s M)
    (fun _ ↦ rfl) (measurable_protocol_owner r L) (measurable_protocol_owner s M)
    (epsilon := 0) (epsilon' := 0)
    (by simpa only [finiteOpportunities, badPreparation_zero] using (le_rfl : (0 : ℝ) ≤ 0))
    (by simpa only [finiteProtection, badPreparation_zero] using (le_rfl : (0 : ℝ) ≤ 0))
  simpa using h

/-- Both experiments, both actual regulators and the native comparison
are constructed from admitted primitive data on the original ground. The
prepared strict first-act margins cost no exceptional noise event. Positive
innovations and both complete writers continue after that first act. -/
theorem exists_prepared_finite_comparison [ℱ.IsRightContinuous]
    (hnull : ∀ z : Set Ω, μ z = 0 → MeasurableSet[ℱ 0] z) :
    ∃ r : Continuation (hB := hB) (initialTarget := false), ∃ L : r.Regulator,
      ∃ s : Continuation (hB := hB) (initialTarget := true), ∃ M : s.Regulator,
        μ.real {ω | (protocol r L).owner 1 ω ≠ true} = 0 ∧
        μ.real {ω | (protocol s M).owner 1 ω ≠ true} = 0 ∧
        Page.totalVariation (μ.map ((protocol r L).owner 1))
          (μ.map ((protocol s M).owner 1)) ≤ 0 := by
  obtain ⟨r⟩ := PrimitiveGroup.exists_native_continuation
    (group (μ := μ) (ℱ := ℱ) false) hB hnull
  obtain ⟨s⟩ := PrimitiveGroup.exists_native_continuation
    (group (μ := μ) (ℱ := ℱ) true) hB hnull
  obtain ⟨L⟩ := r.exists_regulator hnull
  obtain ⟨M⟩ := s.exists_regulator hnull
  obtain ⟨c⟩ := r.exists_inputCoding
  have h := prepared_finite_comparison r L s M c
  exact ⟨r, L, s, M, le_antisymm h.1 (measureReal_nonneg),
    le_antisymm h.2.1 (measureReal_nonneg), h.2.2⟩

end
end MindFormal.GroupsTrade
