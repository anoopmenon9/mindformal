import MindFormal.Tools.A699Shared.ReflectedBrownianPath
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set
open scoped NNReal

/-- Stopping preserves an increasing physical-floor push and its
zero-only support. The path is held at its actual stopping value. -/
theorem floor_push_stopped {H τ : ℝ≥0} (hτ : τ ≤ H) (X K : ℝ≥0 → ℝ)
    (hm : MonotoneOn K (Icc 0 H))
    (hf : ∀ a b : ℝ≥0, a ≤ b → b ≤ H → (∀ s ∈ Icc a b, 0 < X s) → K a = K b) :
    MonotoneOn (fun s ↦ K (min s τ)) (Icc 0 H) ∧
    ∀ a b : ℝ≥0, a ≤ b → b ≤ H → (∀ s ∈ Icc a b, 0 < X (min s τ)) →
      K (min a τ) = K (min b τ) := by
  constructor
  · intro a _ b _ hab
    exact hm ⟨bot_le, (min_le_right a τ).trans hτ⟩
      ⟨bot_le, (min_le_right b τ).trans hτ⟩ (min_le_min_right τ hab)
  · intro a b hab hb hp
    by_cases hta : τ ≤ a
    · rw [min_eq_right hta, min_eq_right (hta.trans hab)]
    · have hat : a ≤ τ := (lt_of_not_ge hta).le
      rw [min_eq_left hat]
      apply hf a (min b τ) (le_min hab hat) ((min_le_left b τ).trans hb)
      intro s hs
      have hst := hs.2.trans (min_le_right b τ)
      simpa only [min_eq_left hst] using hp s ⟨hs.1, hs.2.trans (min_le_left b τ)⟩

end
end MindFormal.A699Shared
