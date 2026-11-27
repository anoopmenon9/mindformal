import MindFormal.Tools.A699Shared.QuorumCounts
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

theorem compactQuorum_one {I : Type*} [Unique I] (H : ℝ≥0)
    (x : I → C(HorizonTime (H : ℝ), ℝ)) (b : I → ℝ) :
    compactQuorum x b 1 ↔ compactFirstHit H.coe_nonneg (b default) (x default) ≤ H := by
  classical
  rw [compactFirstHit_horizon_iff]
  constructor
  · rintro ⟨t, s, hs, hb⟩
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
    exact ⟨t, by simpa only [Subsingleton.elim i default] using hb i hi⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, {default}, Finset.card_singleton _, fun i hi ↦ by
      simpa only [Finset.mem_singleton.mp hi] using ht⟩

/-- For one member SF9 is exactly the scalar reflected passage function,
with the same target, original innovation and crossing level. -/
theorem sourceQuorumProbability_one {Ω I : Type*} [MeasurableSpace Ω] [Unique I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {B : I → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B) (H ν : ℝ≥0)
    (T : I → ℝ → ℝ) (hT : ∀ i, IntervalIntegrable (T i) volume 0 H)
    (start χ b : I → ℝ) :
    sourceQuorumProbability hB H ν T hT start χ b 1 = μ.real
      {ω | compactFirstHit H.coe_nonneg (b default)
        (sourceMovingPaths hB H ν T hT start χ default ω) ≤ H} := by
  apply congrArg μ.real
  ext ω
  exact compactQuorum_one H _ b

/-- A complete simultaneous crossing entails every smaller quorum at
an earlier or equal time. This is the upper counterpart to SF13's
priced trigger-to-completion implication. -/
theorem quorum_probability_count_mono {Ω I : Type*} [MeasurableSpace Ω] [Finite I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℝ≥0 → Ω → I → ℝ)
    (hc : ∀ ω, Continuous fun t ↦ X t ω) (b : I → ℝ) {m k : ℕ} (hkm : k ≤ m)
    (H : ℝ≥0) : μ.real {ω | quorumHit X b m ω ≤ H} ≤
      μ.real {ω | quorumHit X b k ω ≤ H} := by
  let := Fintype.ofFinite I
  apply measureReal_mono (μ := μ)
  intro ω hω
  obtain ⟨t, ht, hq⟩ := (quorumHit_le_iff X b m ω (hc ω) H).mp hω
  exact (quorumHit_le_iff X b k ω (hc ω) H).mpr ⟨t, ht, hkm.trans hq⟩

end
end MindFormal.A699Shared
