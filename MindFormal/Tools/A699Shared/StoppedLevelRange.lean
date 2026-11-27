import MindFormal.Tools.ContinuousLevelHit
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set
open scoped NNReal

/-- A continuous path starting below a closed level cannot overshoot it
before its capped first hit. This includes the contact time. -/
theorem cappedLevelHit_before_le {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}
    {ω : Ω} {l : ℝ} {H s : ℝ≥0} (hc : Continuous fun t ↦ X t ω)
    (h0 : X 0 ω ≤ l) (hs : s ≤ cappedLevelHit X l H ω) : X s ω ≤ l := by
  by_contra! hlt
  obtain ⟨u, hu, he⟩ := intermediate_value_Ico (show (0 : ℝ≥0) ≤ s from bot_le)
    hc.continuousOn ⟨h0, hlt⟩
  have hh : levelHit X l ω ≤ u := (levelHit_le_iff hc l u).2 ⟨u, le_rfl, he.ge⟩
  have hcap : cappedLevelHit X l H ω ≤ u := by
    apply WithTop.coe_le_coe.1
    rw [coe_cappedLevelHit]
    exact (min_le_left _ _).trans hh
  exact (not_le_of_gt hu.2) (hs.trans hcap)

theorem cappedLevelHit_hit_iff {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}
    {ω : Ω} {l : ℝ} {H : ℝ≥0} (hc : Continuous fun t ↦ X t ω)
    (h0 : X 0 ω ≤ l) :
    (∃ t ≤ H, l ≤ X t ω) ↔ X (cappedLevelHit X l H ω) ω = l := by
  constructor
  · exact cappedLevelHit_contact hc h0
  · intro he
    exact ⟨_, cappedLevelHit_le X l H ω, he.ge⟩

end
end MindFormal.A699Shared
