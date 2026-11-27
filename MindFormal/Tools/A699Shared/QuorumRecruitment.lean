import MindFormal.Tools.A699Shared.QuorumClock
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {I : Type*} [Fintype I]

theorem quorum_total {z : I → ℝ} {b : ℝ} (hz : ∀ i, 0 ≤ z i) {m : ℕ}
    (hm : m ≤ quorumCount (fun _ ↦ b) z) : (m : ℝ) * b ≤ ∑ i, z i := by
  obtain ⟨s, hs, hsb⟩ := (quorumCount_iff (fun _ ↦ b) z m).mp hm
  calc
    (m : ℝ) * b = ∑ _i ∈ s, b := by simp [hs]
    _ ≤ ∑ i ∈ s, z i := Finset.sum_le_sum fun i hi ↦ hsb i hi
    _ ≤ ∑ i, z i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (fun i _ _ ↦ hz i)

omit [Fintype I] in
theorem capped_quorum_event_measurable [Finite I] {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} (X : ℝ≥0 → Ω → I → ℝ)
    (hXa : ∀ i, StronglyAdapted ℱ (fun t ω ↦ X t ω i))
    (hXc : ∀ ω, Continuous fun t ↦ X t ω) (b : I → ℝ) (m : ℕ) (H : ℝ≥0) :
    MeasurableSet[(isStoppingTime_cappedQuorumHit X hXa hXc b m H).measurableSpace]
      {ω | quorumHit X b m ω ≤ H} := by
  have hh := (isStoppingTime_quorumHit X hXa hXc b m).measurableSet_stopping_time_le_min
    (isStoppingTime_const ℱ H)
  rw [IsStoppingTime.measurableSet] at hh ⊢
  simpa only [coe_cappedQuorumHit] using hh

theorem all_high_implies_quorum {Ω : Type*} (X : ℝ≥0 → Ω → I → ℝ)
    (hc : ∀ ω, Continuous fun t ↦ X t ω) (b : I → ℝ) {m : ℕ} (hm : m ≤ Fintype.card I)
    (ω : Ω) (t H : ℝ≥0) (ht : t ≤ H) (hx : ∀ i, b i ≤ X t ω i) :
    quorumHit X b m ω ≤ H := by
  apply (quorumHit_le_iff X b m ω (hc ω) H).mpr
  refine ⟨t, ht, ?_⟩
  simpa only [quorumCount, hx, Finset.filter_true, Finset.card_univ] using hm

end
end MindFormal.A699Shared
