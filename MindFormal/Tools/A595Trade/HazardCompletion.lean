import MindFormal.Tools.A595Trade.Hazard
set_option linter.style.header false

namespace MindFormal.A595Trade
noncomputable section
open MeasureTheory Set
open scoped ENNReal
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem divergent_hazard_completion {N K : ℕ} (h : ℕ → Ω → Finset ℕ)
    (failed : ℕ → Set Ω) (hf : Monotone failed)
    (hr : ∀ m ω, ω ∉ failed m → RankPrefix N K (fun j ↦ h j ω) m)
    (L : ℕ) (hL : ∀ ω, deficit N K (h 0 ω) = L)
    (past : ℕ → MeasurableSpace Ω) (hsub : ∀ j, past j ≤ mΩ)
    (hu : ∀ j, MeasurableSet[past j] {ω | h j ω ≠ top N K ∧ ω ∉ failed j})
    (hs : ∀ j, MeasurableSet (terminatedTrials N K h failed j))
    (p : ℕ → Ω → ℝ) (hp : ∀ j, Measurable[past j] (p j))
    (hp01 : ∀ j ω, 0 ≤ p j ω ∧ p j ω ≤ 1)
    (hl : ∀ j, ∀ᵐ ω ∂μ, h j ω ≠ top N K → ω ∉ failed j → p j ω ≤
      μ[(terminatedTrials N K h failed j).indicator (1 : Ω → ℝ) | past j] ω)
    (hdiv : ∀ ω, (∀ j, h j ω ≠ top N K ∧ ω ∉ failed j) →
      (∑' j, ENNReal.ofReal (p j ω)) = ⊤) :
    ∀ᵐ ω ∂μ, (∀ j, ω ∉ failed j) → ∃ j, h j ω = top N K := by
  let U := fun j ↦ {ω | h j ω ≠ top N K ∧ ω ∉ failed j}
  have hb : ∀ᵐ ω ∂μ, ∀ m,
      trialCount (fun j ↦ U j ∩ terminatedTrials N K h failed j) m ω ≤ L + 1 := by
    apply Filter.Eventually.of_forall
    intro ω m
    have hh := protected_trial_budget h failed hf hr m ω
    have he : trialCount (activeTrials N K h failed) m ω =
        trialCount (fun j ↦ U j ∩ terminatedTrials N K h failed j) m ω := by
      unfold trialCount
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : ω ∈ activeTrials N K h failed j <;>
        simp_all only [activeTrials, U, ite_true, ite_false]
    rw [he, hL ω] at hh
    exact hh
  have hh := predictable_hazard_finite U (terminatedTrials N K h failed)
    past hsub hu hs p hp hp01 (fun j ↦ by
      filter_upwards [hl j] with ω hω hh
      exact hω hh.1 hh.2) hb
  filter_upwards [hh] with ω hω hn
  by_contra ht
  have huω : ∀ j, ω ∈ U j := fun j ↦ ⟨fun he ↦ ht ⟨j, he⟩, hn j⟩
  have he : (∑' j, ENNReal.ofReal ((U j).indicator (p j) ω)) = ⊤ := by
    simpa only [indicator_of_mem (huω _)] using hdiv ω huω
  rw [he] at hω
  exact (lt_irrefl _ hω)

end
end MindFormal.A595Trade
