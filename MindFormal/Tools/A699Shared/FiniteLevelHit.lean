import MindFormal.Tools.StoppedExponential
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable Classical.decEq

variable {Ω : Type*}

/-- First observed level crossing on a finite grid, capped at its horizon.
Unlike a continuous first-hit clock this needs no pathwise modification. -/
def finiteLevelHit (X : ℝ≥0 → Ω → ℝ) (a : ℝ) (H : ℝ≥0)
    (S : Finset ℝ≥0) (ω : Ω) : ℝ≥0 :=
  (insert H (S.filter (fun t ↦ a ≤ X t ω))).min' (Finset.insert_nonempty _ _)

theorem finiteLevelHit_le_iff (X : ℝ≥0 → Ω → ℝ) (a : ℝ) (H : ℝ≥0)
    (S : Finset ℝ≥0) (ω : Ω) (t : ℝ≥0) :
    finiteLevelHit X a H S ω ≤ t ↔ H ≤ t ∨ ∃ s ∈ S, s ≤ t ∧ a ≤ X s ω := by
  constructor
  · intro hst
    have hm := Finset.min'_mem (insert H (S.filter (fun t ↦ a ≤ X t ω)))
      (Finset.insert_nonempty _ _)
    change finiteLevelHit X a H S ω ∈ insert H (S.filter (fun t ↦ a ≤ X t ω)) at hm
    rcases Finset.mem_insert.mp hm with he | hm
    · exact Or.inl (he ▸ hst)
    · exact Or.inr ⟨_, (Finset.mem_filter.mp hm).1, hst, (Finset.mem_filter.mp hm).2⟩
  · rintro (hH | ⟨s, hs, hst, ha⟩)
    · exact (Finset.min'_le _ _ (Finset.mem_insert_self H _)).trans hH
    · exact (Finset.min'_le _ _ (Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨hs, ha⟩))).trans hst

theorem finiteLevelHit_le (X : ℝ≥0 → Ω → ℝ) (a : ℝ) (H : ℝ≥0)
    (S : Finset ℝ≥0) (ω : Ω) : finiteLevelHit X a H S ω ≤ H :=
  (finiteLevelHit_le_iff X a H S ω H).mpr (Or.inl le_rfl)

theorem finiteLevelHit_contact (X : ℝ≥0 → Ω → ℝ) (a : ℝ) (H : ℝ≥0)
    (S : Finset ℝ≥0) (hS : ∀ s ∈ S, s ≤ H) (ω : Ω)
    (hh : ∃ s ∈ S, a ≤ X s ω) : a ≤ X (finiteLevelHit X a H S ω) ω := by
  have hm := Finset.min'_mem (insert H (S.filter (fun t ↦ a ≤ X t ω)))
    (Finset.insert_nonempty _ _)
  change finiteLevelHit X a H S ω ∈ insert H (S.filter (fun t ↦ a ≤ X t ω)) at hm
  rcases Finset.mem_insert.mp hm with he | hm
  · obtain ⟨s, hs, ha⟩ := hh
    have hle := (finiteLevelHit_le_iff X a H S ω s).mpr (Or.inr ⟨s, hs, le_rfl, ha⟩)
    rw [he] at hle
    have hse : s = H := le_antisymm (hS s hs) hle
    simpa only [he, hse] using ha
  · exact (Finset.mem_filter.mp hm).2

theorem finiteLevelHit_stopping [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → ℝ} (hX : StronglyAdapted ℱ X) (a : ℝ) (H : ℝ≥0)
    (S : Finset ℝ≥0) :
    IsStoppingTime ℱ (fun ω ↦ (finiteLevelHit X a H S ω : WithTop ℝ≥0)) := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  simp only [WithTop.coe_le_coe, finiteLevelHit_le_iff]
  change MeasurableSet[ℱ t] {ω | H ≤ t ∨ ∃ s ∈ S, s ≤ t ∧ a ≤ X s ω}
  apply MeasurableSet.union measurable_const.setOf
  change MeasurableSet[ℱ t] {ω | ∃ s ∈ S, s ≤ t ∧ a ≤ X s ω}
  rw [show {ω | ∃ s ∈ S, s ≤ t ∧ a ≤ X s ω} =
    ⋃ s ∈ S.filter (· ≤ t), {ω | a ≤ X s ω} by ext ω; simp only
      [mem_iUnion, Finset.mem_filter, mem_ofPred_eq]; aesop]
  apply Finset.measurableSet_biUnion
  intro s hs
  exact measurableSet_le measurable_const
    ((hX s).measurable.mono (ℱ.mono (Finset.mem_filter.mp hs).2) le_rfl)

end
end MindFormal.A699Shared
