import MindFormal.Tools.SequentialEvents
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped BigOperators

/-- Aligned simultaneous awareness is a minimum of current margins,
and at least one aware member is a maximum. No entry-time substitution. -/
theorem aligned_awareness {A : Type*} [Fintype A] [Nonempty A] (m : A → ℝ) :
    (0 ≤ Finset.univ.inf' Finset.univ_nonempty m ↔ ∀ a, 0 ≤ m a) ∧
    (0 ≤ Finset.univ.sup' Finset.univ_nonempty m ↔ ∃ a, 0 ≤ m a) := by
  constructor
  · simp
  · obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty m
    constructor
    · intro h
      exact ⟨a, ha ▸ h⟩
    · rintro ⟨b, hb⟩
      exact hb.trans (Finset.le_sup' m (Finset.mem_univ b))

/-- Joint awareness needs no independence: the complete intersection and
union obey the Frechet bounds on one probability space. -/
theorem awareness_frechet {Ω A : Type*} [MeasurableSpace Ω] [Fintype A]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E : A → Set Ω)
    (hE : ∀ a, MeasurableSet (E a)) :
    (∑ a, μ.real (E a)) - ((Fintype.card A : ℝ) - 1) ≤ μ.real (⋂ a, E a) ∧
    (∀ a, μ.real (⋂ b, E b) ≤ μ.real (E a)) ∧
    (∀ a, μ.real (E a) ≤ μ.real (⋃ b, E b)) ∧
    μ.real (⋃ a, E a) ≤ ∑ a, μ.real (E a) := by
  refine ⟨?_, fun a ↦ measureReal_mono (iInter_subset E a),
    fun a ↦ measureReal_mono (subset_iUnion E a), measureReal_iUnion_fintype_le E⟩
  have h := measureReal_iUnion_fintype_le (fun a ↦ (E a)ᶜ) (μ := μ)
  have he : (⋃ a, (E a)ᶜ) = (⋂ a, E a)ᶜ := by ext ω; simp
  rw [he, measureReal_compl (MeasurableSet.iInter hE)] at h
  simp_rw [measureReal_compl (hE _)] at h
  simp [Finset.sum_sub_distrib] at h
  linarith

/-- One common enclosure failure plus coordinate errors gives a joint
aware-set enclosure at every tested time, including all compared minds.
The reference paths may be random; their joint certificate is explicit. -/
theorem awareness_enclosure_bill {Ω I T : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (x lo hi : Ω → T → I → ℝ)
    (bar ε : I → ℝ) (common : Set Ω) (bad : I → Set Ω) (q : ℝ) (bill : I → ℝ)
    (hc : μ.real common ≤ q) (hb : ∀ i, μ.real (bad i) ≤ bill i)
    (certificate : ∀ ω, ω ∉ common → ∀ i, ω ∉ bad i → ∀ t,
      lo ω t i - ε i ≤ x ω t i ∧ x ω t i ≤ hi ω t i + ε i) :
    μ.real {ω | ¬ ∀ t,
      {i | bar i + ε i ≤ lo ω t i} ⊆ {i | bar i ≤ x ω t i} ∧
      {i | bar i ≤ x ω t i} ⊆ {i | bar i - ε i ≤ hi ω t i}} ≤ q + ∑ i, bill i := by
  apply (measureReal_mono (μ := μ) (s₂ := common ∪ ⋃ i, bad i) ?_).trans
    (common_failure_bound μ common bad q bill hc hb)
  intro ω hω
  by_contra hn
  have hc' : ω ∉ common := fun h ↦ hn (Or.inl h)
  have hb' : ∀ i, ω ∉ bad i := fun i h ↦ hn (Or.inr (mem_iUnion.mpr ⟨i,h⟩))
  apply hω
  intro t
  constructor <;> intro i hi'
  · have h := (certificate ω hc' i (hb' i) t).1
    change bar i + ε i ≤ lo ω t i at hi'
    change bar i ≤ x ω t i
    linarith
  · have h := (certificate ω hc' i (hb' i) t).2
    change bar i ≤ x ω t i at hi'
    change bar i - ε i ≤ hi ω t i
    linarith

end
end MindFormal
