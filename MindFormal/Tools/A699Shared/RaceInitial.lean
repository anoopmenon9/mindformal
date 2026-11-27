import MindFormal.Tools.A699Shared.IndependentRace
import Mathlib.MeasureTheory.Measure.Real
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
attribute [local instance] Classical.propDecidable

/-- If some coordinate is already aware, or the deadline is zero, the
complete race is decided at zero. Strict rivals exclude a tied candidate;
weak rivals retain its non-exclusive or later-priority label. -/
theorem race_initial_iff {n : ℕ} (τ : Fin (n + 1) → ℝ≥0∞)
    (i : Fin (n + 1)) (H : ℝ≥0∞) (strict : Fin n → Bool)
    (hzero : (∃ k, τ k = 0) ∨ H = 0) :
    (τ i ≤ H ∧ ∀ j, τ (i.succAbove j) ∈ survivalSet (strict j) (τ i)) ↔
      τ i = 0 ∧ ∀ j, strict j = true → τ (i.succAbove j) ≠ 0 := by
  constructor
  · rintro ⟨hH, hr⟩
    have hi0 : τ i = 0 := by
      apply le_antisymm _ zero_le
      rcases hzero with ⟨k, hk⟩ | hH0
      · by_cases hki : k = i
        · simpa only [hki, hk] using hk.le
        obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hki
        have hh : τ i ≤ τ (i.succAbove j) := by
          cases hs : strict j
          · simpa only [hs, survivalSet, Bool.false_eq_true, ↓reduceIte, mem_Ici] using hr j
          · exact le_of_lt (by
              simpa only [hs, survivalSet, ↓reduceIte, mem_Ioi] using hr j)
        simpa only [hj, hk] using hh
      · simpa only [hH0] using hH
    refine ⟨hi0, fun j hj hh ↦ ?_⟩
    have hs : τ i < τ (i.succAbove j) := by
      simpa only [hj, survivalSet, ↓reduceIte, mem_Ioi] using hr j
    rw [hi0, hh] at hs
    exact (lt_irrefl _) hs
  · rintro ⟨hi0, hr⟩
    refine ⟨by rw [hi0]; exact zero_le, fun j ↦ ?_⟩
    cases hs : strict j
    · change τ i ≤ τ (i.succAbove j)
      rw [hi0]
      exact zero_le
    · change τ i < τ (i.succAbove j)
      rw [hi0]
      exact pos_iff_ne_zero.mpr (hr j hs)

/-- An event that is almost surely a fixed proposition has its exact
zero-or-one probability, without independence or distributional continuity. -/
theorem probability_of_ae_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set Ω) (p : Prop) [Decidable p]
    (h : ∀ᵐ ω ∂μ, ω ∈ S ↔ p) : μ.real S = if p then 1 else 0 := by
  classical
  by_cases hp : p
  · have he : S =ᵐ[μ] univ := by
      filter_upwards [h] with ω hh
      exact propext ⟨fun _ ↦ mem_univ _, fun _ ↦ hh.mpr hp⟩
    rw [measureReal_congr he, probReal_univ, ite_eq_left hp]
  · have he : S =ᵐ[μ] ∅ := by
      filter_upwards [h] with ω hh
      exact propext ⟨fun hs ↦ (hp (hh.mp hs)).elim, False.elim⟩
    rw [measureReal_congr he, measureReal_empty, ite_eq_right hp]

end
end MindFormal.A699Shared
