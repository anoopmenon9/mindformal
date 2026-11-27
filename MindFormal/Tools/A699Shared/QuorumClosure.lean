import MindFormal.Tools.A699Shared.QuorumStrict
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- The final deterministic-time step from immediate strict entry to
the weak-threshold quorum event. The endpoint null sets are separate from
the stopping-time argument; `moving_endpoint_atom_version` supplies them
for the constructed comparisons. -/
theorem quorum_closed_strict_ae {Ω I : Type*} [MeasurableSpace Ω] [Finite I]
    (μ : Measure Ω) (X : ℝ≥0 → Ω → I → ℝ) (hc : ∀ ω, Continuous fun t ↦ X t ω)
    (b : I → ℝ) (m : ℕ) (H : ℝ≥0)
    (ha : ∀ i, μ {ω | X H ω i = b i} = 0)
    (hr : ∀ᵐ ω ∂μ, quorumHit X b m ω < H →
      ∃ t ≤ H, ∃ s : Finset I, s.card = m ∧ ∀ i ∈ s, b i < X t ω i) :
    ∀ᵐ ω ∂μ, quorumHit X b m ω ≤ H ↔
      ∃ t ≤ H, ∃ s : Finset I, s.card = m ∧ ∀ i ∈ s, b i < X t ω i := by
  let := Fintype.ofFinite I
  have hn : ∀ᵐ ω ∂μ, ∀ i, X H ω i ≠ b i := ae_all_iff.mpr fun i ↦
    ae_iff.mpr (by simpa only [not_not] using ha i)
  filter_upwards [hr, hn] with ω hω hn
  constructor
  · intro hh
    rcases lt_or_eq_of_le hh with hlt | he
    · exact hω hlt
    · obtain ⟨s, hsm, hs⟩ := (quorumCount_iff b (X H ω) m).mp
        (quorumHit_contact X b m ω (hc ω) H he)
      exact ⟨H, le_rfl, s, hsm, fun i hi ↦ lt_of_le_of_ne (hs i hi) (hn i).symm⟩
  · rintro ⟨t, ht, s, hsm, hs⟩
    exact (quorumHit_le_iff X b m ω (hc ω) H).mpr
      ⟨t, ht, (quorumCount_iff b (X t ω) m).mpr ⟨s, hsm, fun i hi ↦ (hs i hi).le⟩⟩

end
end MindFormal.A699Shared
