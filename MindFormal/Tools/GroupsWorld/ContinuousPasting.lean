import MindFormal.Tools.GroupsWorld.TimeCut
set_option linter.style.header false

/-! Pasting countably many compatible stopped continuous processes on
their original complete filtration. The exceptional set is chosen once. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ}

/-- A countable stopped system pastes to one adapted process with continuous
paths everywhere. No integrability of the unstopped process is asserted. -/
theorem exists_continuous_pasting
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (M : ℕ → ℝ≥0 → Ω → ℝ) (τ : ℕ → Ω → WithTop ℝ≥0)
    (ha : ∀ n, StronglyAdapted ℱ (M n))
    (hc : ∀ n, ∀ᵐ ω ∂μ, Continuous fun t ↦ M n t ω)
    (hcover : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ n, (T : WithTop ℝ≥0) < τ n ω)
    (hcons : ∀ n m, n ≤ m → ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) ≤ τ n ω → M n t ω = M m t ω) :
    ∃ X : ℝ≥0 → Ω → ℝ, StronglyAdapted ℱ X ∧
      (∀ ω, Continuous fun t ↦ X t ω) ∧
      (∀ᵐ ω ∂μ, ∀ n (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ τ n ω → X t ω = M n t ω) := by
  classical
  let G : Set Ω := {ω | (∀ n, Continuous fun t ↦ M n t ω) ∧
    (∀ T : ℝ≥0, ∃ n, (T : WithTop ℝ≥0) < τ n ω) ∧
    (∀ n m, n ≤ m → ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ n ω → M n t ω = M m t ω)}
  have hGae : ∀ᵐ ω ∂μ, ω ∈ G := by
    have hcons' : ∀ n m, ∀ᵐ ω ∂μ, n ≤ m → ∀ t : ℝ≥0,
        (t : WithTop ℝ≥0) ≤ τ n ω → M n t ω = M m t ω := by
      intro n m
      by_cases hnm : n ≤ m
      · filter_upwards [hcons n m hnm] with ω hω _ using hω
      · exact Eventually.of_forall fun _ h ↦ (hnm h).elim
    filter_upwards [ae_all_iff.mpr hc, hcover,
      ae_all_iff.mpr fun n ↦ ae_all_iff.mpr (hcons' n)] with ω hcω hcoverω hconsω
    exact ⟨hcω, hcoverω, hconsω⟩
  have hG0 : MeasurableSet[ℱ 0] G := (hnull _ (ae_iff.mp hGae)).of_compl
  let X : ℝ≥0 → Ω → ℝ := fun t ↦ G.indicator fun ω ↦ limUnder atTop fun n ↦ M n t ω
  have hread : ∀ ω ∈ G, ∀ n (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ τ n ω →
      X t ω = M n t ω := by
    intro ω hω n t ht
    simp only [X, indicator_of_mem hω]
    exact (tendsto_atTop_of_eventually_const fun m hm ↦
      (hω.2.2 n m hm t ht).symm).limUnder_eq
  have hXa : StronglyAdapted ℱ X := by
    intro t
    have hG : MeasurableSet[ℱ t] G := ℱ.mono zero_le _ hG0
    let : MeasurableSpace Ω := ℱ t
    exact (StronglyMeasurable.limUnder (fun n ↦ ha n t)).indicator hG
  have hXc : ∀ ω, Continuous fun t ↦ X t ω := by
    intro ω
    by_cases hω : ω ∈ G
    · refine continuous_iff_continuousAt.mpr fun t ↦ ?_
      obtain ⟨n, hn⟩ := hω.2.1 (t + 1)
      apply (hω.1 n).continuousAt.congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds (lt_add_one t)] with u hu
      exact hread ω hω n u
        ((WithTop.coe_le_coe.mpr hu.le).trans hn.le)
    · have heq : (fun t ↦ X t ω) = fun _ ↦ (0 : ℝ) := funext fun t ↦ by
        simp only [X, indicator_of_notMem hω]
      rw [heq]
      exact continuous_const
  refine ⟨X, hXa, hXc, ?_⟩
  filter_upwards [hGae] with ω hω
  exact hread ω hω

end
end MindFormal.GroupsWorld
