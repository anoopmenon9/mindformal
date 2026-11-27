import MindFormal.Tools.ReflectedExit
set_option linter.style.header false

namespace MindFormal.A630MenuSearch
noncomputable section
open Set

/-- First contact for a continuous scalar read. No derivative or invariant
corridor is assumed. -/
theorem scalar_first_contact {H R : ℝ} (_hH : 0 ≤ H) {g : ℝ → ℝ}
    (hg : Continuous g) (h0 : g 0 < R) (hex : ∃ t ∈ Icc 0 H, R ≤ g t) :
    ∃ T ∈ Icc 0 H, 0 < T ∧ g T = R ∧ ∀ t ∈ Icc 0 T, g t ≤ R := by
  have hit (t : ℝ) (ht : t ∈ Icc 0 H) (hr : R ≤ g t) :
      ∃ s ∈ Icc 0 t, g s = R :=
    intermediate_value_Icc ht.1 hg.continuousOn ⟨h0.le, hr⟩
  have hn : (Icc 0 H ∩ {t | g t = R}).Nonempty := by
    obtain ⟨t, ht, hr⟩ := hex
    obtain ⟨s, hs, he⟩ := hit t ht hr
    exact ⟨s, ⟨⟨hs.1, hs.2.trans ht.2⟩, he⟩⟩
  have hc : IsCompact (Icc 0 H ∩ {t | g t = R}) :=
    isCompact_Icc.inter_right (isClosed_eq hg continuous_const)
  obtain ⟨T, hT, hmin⟩ := hc.exists_isMinOn hn continuous_id.continuousOn
  have hp : 0 < T := by
    by_contra h
    have he : T = 0 := le_antisymm (le_of_not_gt h) hT.1.1
    have := hT.2
    change g T = R at this
    rw [he] at this
    linarith
  refine ⟨T, hT.1, hp, hT.2, ?_⟩
  intro t ht
  by_contra hh
  obtain ⟨s, hs, he⟩ := hit t ⟨ht.1, ht.2.trans hT.1.2⟩ (le_of_lt (lt_of_not_ge hh))
  have hTs : T ≤ s := hmin ⟨⟨hs.1, hs.2.trans (ht.2.trans hT.1.2)⟩, he⟩
  have hst : s < t := lt_of_le_of_ne hs.2 (by intro h; rw [h] at he; linarith)
  exact (not_lt_of_ge hTs) (hst.trans_le ht.2)

/-- A strict bound established on every closed pre-contact interval is an
invariant of the actual path. -/
theorem scalar_barrier {H R : ℝ} (hH : 0 ≤ H) {g : ℝ → ℝ}
    (hg : Continuous g) (h0 : g 0 < R)
    (step : ∀ t ∈ Icc 0 H, 0 < t → (∀ s ∈ Icc 0 t, g s ≤ R) → g t < R) :
    ∀ t ∈ Icc 0 H, g t < R := by
  intro t ht
  by_contra hh
  obtain ⟨T, hT, hp, he, hb⟩ := scalar_first_contact hH hg h0
    ⟨t, ht, le_of_not_gt hh⟩
  exact (ne_of_lt (step T hT hp hb)) he

end
end MindFormal.A630MenuSearch
