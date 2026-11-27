import MindFormal.Tools.A699Shared.ReflectedProbability
import MindFormal.Tools.A699Shared.ReflectedSurvival
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory BrownianAbsorption
open scoped NNReal

/-- RC8.15's evaluated Brownian read with its supplied entering position.
The start-at-or-beyond-level and zero-deadline branches precede the series. -/
def reflectedPassage (H l z : ℝ) : ℝ :=
  if l ≤ z then 1 else if H ≤ 0 then 0 else
    1 - mixedCosineSeries (ell H l) (Real.pi / (2 * l) * z)

def reflectedHitFrom {Ω : Type*} (W : ℝ≥0 → Ω → ℝ)
    (hc : ∀ ω, Continuous fun t ↦ W t ω) (z : ℝ) (H : ℝ≥0) (l : ℝ) : Set Ω :=
  {ω | ∃ t ≤ H, l ≤ reflectedBrownianPath z (fun s ↦ W s ω) (hc ω) t}

theorem reflectedPassage_zero (H l : ℝ) : reflectedPassage H l 0 = reflectedZeroPassage H l := by
  simp only [reflectedPassage, reflectedZeroPassage, mul_zero, mixedCosineSeries_zero]

theorem reflected_passage_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {B : Unit → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B)
    (hc : ∀ ω, Continuous fun t ↦ B () t ω) {z : ℝ} (hz : 0 ≤ z) (H : ℝ≥0) (l : ℝ) :
    μ.real (reflectedHitFrom (B ()) hc z H l) = reflectedPassage H l z := by
  by_cases hl : l ≤ z
  · have he : reflectedHitFrom (B ()) hc z H l = univ := by
      apply eq_univ_of_forall
      intro ω
      refine ⟨0, bot_le, ?_⟩
      rw [reflectedBrownianPath_zero hz]
      exact hl
    simp [he, reflectedPassage, hl]
  · by_cases hH : H = 0
    · subst H
      have he : reflectedHitFrom (B ()) hc z 0 l = ∅ := by
        apply eq_empty_iff_forall_notMem.2
        rintro ω ⟨t, ht, hh⟩
        have ht0 : t = 0 := le_antisymm ht bot_le
        rw [ht0, reflectedBrownianPath_zero hz] at hh
        exact hl hh
      simp [he, reflectedPassage, hl]
    · have hHp : 0 < H := pos_iff_ne_zero.2 hH
      have hlp : 0 < l := hz.trans_lt (lt_of_not_ge hl)
      let R := fun t ω ↦ reflectedBrownianPath z (fun s ↦ B () s ω) (hc ω) t
      have ha := reflectedBrownianPath_adapted ℱ z (B ()) hc (hB.adapted ())
      have hm := measurableSet_tube (fun t ↦ ((ha t).mono (ℱ.le t)).measurable)
        (fun ω ↦ reflectedBrownianPath_continuous hz _ (hc ω)) H l
      have he : reflectedHitFrom (B ()) hc z H l = (tube R H l)ᶜ := by
        ext ω
        constructor
        · rintro ⟨t, ht, hh⟩ hn
          exact (not_le_of_gt (hn t ht)) (hh.trans (le_abs_self _))
        · intro hn
          by_contra hh
          apply hn
          intro t ht
          rw [abs_of_nonneg (reflectedBrownianPath_nonneg hz _ (hc ω) t)]
          exact lt_of_not_ge (fun h ↦ hh ⟨t, ht, h⟩)
      rw [he, measureReal_compl hm, show μ.real univ = 1 from by simp]
      rw [reflected_survival_series hB hc hHp hz (le_of_not_ge hl) hlp]
      simp only [reflectedPassage, ite_eq_right hl,
        ite_eq_right (not_le_of_gt (show (0 : ℝ) < H from hHp))]

end
end MindFormal.A699Shared
