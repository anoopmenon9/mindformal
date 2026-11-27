import MindFormal.Run.A699Shared.FirstLabelTail
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld GivenCompleteHistory
open scoped NNReal ENNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

theorem native_record_race {m : ℕ} (a : A) (concept : Fin (m + 1) ↪ Fin (N a))
    (hmask : ∀ k, (E.observed.member a).reads.outputs k = true ↔ ∃ i, concept i = k)
    (hread : ∀ z, (E.observed.member a).reads.output z = z.val.1)
    {α : ℝ} (hbar : (E.observed.member a).reads.actionBar = α)
    (hrelease : ∀ ω, E.observed.release a ω false = 0) (H : ℝ≥0)
    (hnt : ∀ᵐ ω ∂μ, ∀ i j, nativeConceptTimes E a concept H α i ω ≤ H →
      nativeConceptTimes E a concept H α i ω = nativeConceptTimes E a concept H α j ω → i = j)
    (i : Fin (m + 1)) :
    firstLabelBy E.observed a H (concept i) =ᵐ[μ]
      strictFirst (nativeConceptTimes E a concept H α) i H := by
  filter_upwards [activity_guard_identifies E.observed a concept hmask hread hbar H, hnt]
    with ω hq hn
  apply propext
  rw [firstLabelBy_search, ← A630TwoRaces.firstSearch_event E.observed H ω a false (hrelease ω)]
  exact native_strict_hit_iff (A630TwoRaces.firstSearch E.observed H ω a false (hrelease ω))
    concept (fun j ↦ nativeActivityPath E a (concept j) H ω) hq hn i

theorem native_record_arrival {m : ℕ} (a : A) (concept : Fin (m + 1) ↪ Fin (N a))
    (hmask : ∀ k, (E.observed.member a).reads.outputs k = true ↔ ∃ i, concept i = k)
    (hread : ∀ z, (E.observed.member a).reads.output z = z.val.1)
    {α : ℝ} (hbar : (E.observed.member a).reads.actionBar = α)
    (hrelease : ∀ ω, E.observed.release a ω false = 0) (H : ℝ≥0) :
    firstRecordedBy E.observed a H =ᵐ[μ]
      {ω | ∃ i, nativeConceptTimes E a concept H α i ω ≤ H} := by
  filter_upwards [activity_guard_identifies E.observed a concept hmask hread hbar H]
    with ω hq
  apply propext
  have hh := native_any_hit_iff (A630TwoRaces.firstSearch E.observed H ω a false (hrelease ω))
    concept (fun j ↦ nativeActivityPath E a (concept j) H ω) hq
  rw [A630TwoRaces.firstSearch_event] at hh
  change (∃ i, nativeConceptTimes E a concept H α i ω ≤ H) ↔
    (E.observed.nativeSearch H ω a false 0).event ≠ none at hh
  change (∃ j, ω ∈ firstLabelBy E.observed a H j) ↔ _
  simp_rw [firstLabelBy_search]
  rw [hh]
  cases he : (E.observed.nativeSearch H ω a false 0).event with
  | none => simp
  | some p => exact iff_of_true ⟨p.2, p.1, rfl⟩ (by simp)

end
end MindFormal.A699Shared
