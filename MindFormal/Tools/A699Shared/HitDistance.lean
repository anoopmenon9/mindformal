import MindFormal.Tools.A699Shared.StoppedLevelRange
import Mathlib.Probability.ProbabilityMassFunction.Basic
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal ENNReal

/-- A distance estimate only through the actual first hit yields both
closed-horizon passage implications. The shifted levels belong to the
reference path; no physical threshold or calibration is changed. -/
theorem hit_distance_inclusions {Ω : Type*} {X R : ℝ≥0 → Ω → ℝ}
    {ω : Ω} {H : ℝ≥0} {l ε : ℝ} (hc : Continuous fun t ↦ X t ω)
    (h0 : X 0 ω ≤ l) (hR : ∀ t ≤ H, 0 ≤ R t ω)
    (hd : ∀ t ≤ cappedLevelHit X l H ω, |X t ω - R t ω| ≤ ε) :
    ((∃ t ≤ H, l + ε ≤ R t ω) → ∃ t ≤ H, l ≤ X t ω) ∧
    ((∃ t ≤ H, l ≤ X t ω) → ∃ t ≤ H, max (l - ε) 0 ≤ R t ω) := by
  constructor
  · rintro ⟨t, ht, hr⟩
    by_contra hn
    have hτ := cappedLevelHit_eq_of_no_hit hc hn
    have he := hd t (by rw [hτ]; exact ht)
    have hx : X t ω < l := lt_of_not_ge fun hh ↦ hn ⟨t, ht, hh⟩
    linarith [(abs_le.1 he).1]
  · intro hh
    have hτ := cappedLevelHit_le X l H ω
    have he := cappedLevelHit_contact hc h0 hh
    refine ⟨_, hτ, max_le ?_ (hR _ hτ)⟩
    have hdτ := hd _ le_rfl
    rw [he] at hdτ
    linarith [(abs_le.1 hdτ).2]

/-- Two event implications on one good event give the clipped probability
bracket with its single common failure bill. No event independence or
conditioning is assumed, and equality at the deadline is retained. -/
theorem event_probability_bracket {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (L A U F : Set Ω) {ε : ℝ}
    (hF : μ.real F ≤ ε)
    (hL : ∀ᵐ ω ∂μ, ω ∈ L → ω ∈ A ∨ ω ∈ F)
    (hU : ∀ᵐ ω ∂μ, ω ∈ A → ω ∈ U ∨ ω ∈ F) :
    max 0 (μ.real L - ε) ≤ μ.real A ∧ μ.real A ≤ min 1 (μ.real U + ε) := by
  have hl : μ.real L ≤ μ.real A + μ.real F :=
    (ENNReal.toReal_mono (measure_ne_top μ (A ∪ F)) (measure_mono_ae hL)).trans
      (measureReal_union_le A F)
  have hu : μ.real A ≤ μ.real U + μ.real F :=
    (ENNReal.toReal_mono (measure_ne_top μ (U ∪ F)) (measure_mono_ae hU)).trans
      (measureReal_union_le U F)
  exact ⟨max_le (measureReal_nonneg) (by linarith),
    le_min measureReal_le_one (by linarith)⟩

end
end MindFormal.A699Shared
