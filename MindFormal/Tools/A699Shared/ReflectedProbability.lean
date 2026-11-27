import MindFormal.Tools.A699Shared.ReflectedLevelOrder
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory BrownianAbsorption
open scoped NNReal

/-- The evaluated zero-start Brownian passage read, including nonpositive
levels and zero deadlines. Shifted levels in RC7.10 are evaluated here;
they do not change the physical activity threshold or clipping rule. -/
def reflectedZeroPassage (H l : ℝ) : ℝ :=
  if l ≤ 0 then 1 else if H ≤ 0 then 0 else 1 - survivalSeries (ell H l)

theorem reflected_zero_passage_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {B : Unit → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B)
    (hc : ∀ ω, Continuous fun t ↦ B () t ω) (H : ℝ≥0) (l : ℝ) :
    μ.real (reflectedHit (B ()) hc H l) = reflectedZeroPassage H l := by
  by_cases hl : l ≤ 0
  · have he : reflectedHit (B ()) hc H l = univ := by
      apply eq_univ_of_forall
      intro ω
      refine ⟨0, bot_le, ?_⟩
      rw [reflectedBrownianPath_zero (le_refl 0)]
      exact hl
    simp [he, reflectedZeroPassage, hl]
  · by_cases hH : H = 0
    · subst H
      have he : reflectedHit (B ()) hc 0 l = ∅ := by
        apply eq_empty_iff_forall_notMem.2
        rintro ω ⟨t, ht, hh⟩
        have ht0 : t = 0 := le_antisymm ht bot_le
        rw [ht0, reflectedBrownianPath_zero (le_refl 0)] at hh
        exact hl hh
      simp [he, reflectedZeroPassage, hl]
    · have hHp : 0 < H := pos_iff_ne_zero.2 hH
      rw [reflectedHit_probability_series hB hc hHp (lt_of_not_ge hl)]
      simp only [reflectedZeroPassage, ite_eq_right hl,
        ite_eq_right (not_le_of_gt (show (0 : ℝ) < H from hHp))]

end
end MindFormal.A699Shared
