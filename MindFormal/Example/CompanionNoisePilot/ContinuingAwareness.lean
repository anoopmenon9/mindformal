import MindFormal.Run.CompanionBounds.Awareness
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld Set
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- In every supplied nonexplosive complete native mind, any nonzero
constant original activity row and its zero-only reflecting floor give
arbitrarily late awareness and zero probability of eventual permanent
exclusion. The other writers, native records and causal world continue. -/
theorem continuing_awareness_no_exclusion
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (i : Fin (N a)) (L : J → ℝ) (hL : 0 < loadNormSq L)
    (hloading : ∀ t ω j, (E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
        (.inr (.inl i)) j = L j)
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none) (α : ℝ) :
    (∀ᵐ ω ∂μ, ∀ s : ℝ≥0, ∃ t : ℝ≥0, s ≤ t ∧
      α < GivenCompleteHistory.activity E.observed a t ω i) ∧
    μ {ω | ∃ s : ℝ≥0, ∀ t : ℝ≥0, s ≤ t →
      GivenCompleteHistory.activity E.observed a t ω i ≤ α} = 0 := by
  have ha := CompanionBounds.native_constant_awareness E a i L hL hloading hlo hup α
  refine ⟨ha, measure_mono_null ?_ (ae_iff.mp ha)⟩
  rintro ω ⟨s, hs⟩ hω
  obtain ⟨t, ht, hw⟩ := hω s
  exact (not_lt_of_ge (hs t ht)) hw

end
end MindFormal.CompanionNoisePilot
