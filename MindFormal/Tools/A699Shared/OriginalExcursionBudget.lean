import MindFormal.Tools.A699Shared.OriginalExcursion
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration
open scoped NNReal
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

/-- The excursion event is constructed and priced, with exactly zero
additional failure when the row's energy vanishes on the enclosure.
The enclosure is never used as a conditioning event. -/
theorem original_excursion_budget (hB : BrownianFiltration μ ℱ B)
    {H : ℝ≥0} (hH : 0 < H) (r : OriginalRow ℱ μ H J) (G : Set Ω)
    {σ b : ℝ} (hσ : 0 ≤ σ) (hb : 0 ≤ b) (hpos : 0 < σ → 0 < b)
    (hr : ∀ᵐ ω ∂μ, ω ∈ G → ∀ᵐ t ∂timeMeasure.restrict (Ioc 0 H),
      ∑ j, (r j (t, ω)) ^ 2 ≤ σ ^ 2) :
    ∃ F : Set Ω,
      μ.real F ≤ (if σ = 0 then 0 else min 1 (2 * Real.exp (-b ^ 2 / (2 * (σ ^ 2 * H))))) ∧
      ∀ᵐ ω ∂μ, ω ∈ G → ω ∉ F → ∀ t ≤ H, |rowCont hB H r t ω| ≤ b := by
  by_cases hz : σ = 0
  · subst σ
    refine ⟨∅, by simp, ?_⟩
    have he := original_zero_on_event hB r G (by simpa using hr)
    filter_upwards [he] with ω he hω _ t ht
    simpa [he hω t ht] using hb
  · have hp : 0 < σ := lt_of_le_of_ne hσ (Ne.symm hz)
    refine ⟨{ω | ω ∈ G ∧ ∃ t ≤ H, b ≤ |rowCont hB H r t ω|}, ?_, ?_⟩
    · rw [ite_eq_right hz]
      exact original_excursion_on_event hB hH r G hp (hpos hp) hr
    · exact .of_forall fun ω hω hf t ht ↦ le_of_lt (lt_of_not_ge
        (fun hn ↦ hf ⟨hω, t, ht, hn⟩))

end
end MindFormal.A699Shared
