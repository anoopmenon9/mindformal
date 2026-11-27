import MindFormal.Equations.FirstCrossing

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set

/-- Explicit held-complete-target comparison, including already aware,
limiting equality and unreachable targets. No native noisy mean is used. -/
theorem held_role_times {C : Type*} (ν bar : ℝ) (hν : 0 < ν)
    (target start : C → ℝ) (cue : C) (meaning : Finset C) :
    (∀ i, extendedPassageTime ν (target i) (start i) bar =
      if bar ≤ start i then 0 else if bar < target i then
        ((ν⁻¹ * Real.log ((target i - start i) / (target i - bar)) : ℝ) : WithTop ℝ)
      else ⊤) ∧
    (∀ t : ℝ, 0 ≤ t →
      (extendedPassageTime ν (target cue) (start cue) bar ≤ t ↔
        ∃ s, 0 ≤ s ∧ s ≤ t ∧ bar ≤ referenceActivity ν (target cue) (start cue) s)) ∧
    (∀ t : ℝ, 0 ≤ t →
      ((∃ i ∈ meaning, extendedPassageTime ν (target i) (start i) bar ≤ t) ↔
        ∃ s, 0 ≤ s ∧ s ≤ t ∧ ∃ i ∈ meaning,
          bar ≤ referenceActivity ν (target i) (start i) s)) := by
  refine ⟨?_, fun t ht ↦ extendedPassageTime_iff hν ht, ?_⟩
  · intro i
    simp only [extendedPassageTime, passageTime, div_eq_mul_inv, mul_comm]
  · intro t ht
    constructor
    · rintro ⟨i, hi, h⟩
      obtain ⟨s, hs, hst, hit⟩ := (extendedPassageTime_iff hν ht).mp h
      exact ⟨s, hs, hst, i, hi, hit⟩
    · rintro ⟨s, hs, hst, i, hi, hit⟩
      exact ⟨i, hi, (extendedPassageTime_iff hν ht).mpr ⟨s, hs, hst, hit⟩⟩

end
end MindFormal.A695GamesRoles
