import MindTag
import MindFormal.Run.A630EncounterLaws.StageMargins

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A630EncounterLaws
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal BigOperators

/-- OM2 section 6: every stage is implemented by the original IV focus
record. The good event carries acquired-payoff and live-race comparisons
against every rival; payoff gaps pay 2 U epsilon_opp before acquisition
and score errors. Conditional certificate bills multiply at actual
successful prefixes. No independence, desired winner or base curriculum
is inferred from a count of contents. -/
@[clause "19.15" 24]
theorem result_19_15_24_L631
    {Ω A J O : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype O]
    {N n : A → ℕ} {V Λ : A → Type*}
    [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    (r : ObservedContinuation μ ℱ A N n V Λ J) (H : ℝ≥0)
    (a : A) (index : ℕ → ℕ) (winner : ℕ → Fin (N a))
    (good : ℕ → Set Ω)
    (certificate : ∀ j ω, ω ∈ good j →
      FocusStage (O:=O) r H ω a (index j) (winner j))
    (ε : ℕ → ℝ) (hε : ∀ j, 0 ≤ 1-ε j)
    (conditional : ∀ j, (1-ε j)*μ.real (prefixEvent
      (fun k ↦ {ω | ∃ t, (r.records H ω a true).val.val (index k)=(t,Sum.inl (winner k))}) j) ≤
      μ.real (prefixEvent
      (fun k ↦ {ω | ∃ t, (r.records H ω a true).val.val (index k)=(t,Sum.inl (winner k))}) j ∩
        good j)) (d : ℕ) :
    (∏ j ∈ Finset.range d, (1-ε j)) ≤ μ.real (prefixEvent
      (fun k ↦ {ω | ∃ t, (r.records H ω a true).val.val (index k)=(t,Sum.inl (winner k))}) d) := by
  apply stage_chain μ _ good ε hε _ conditional d
  intro j ω hω
  obtain ⟨t,_,ht⟩ := (certificate j ω hω).native_mark
  exact ⟨t,ht⟩

end
end MindFormal.A630EncounterLaws
