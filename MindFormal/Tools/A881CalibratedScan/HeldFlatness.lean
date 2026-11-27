import MindFormal.Tools.CompanionAttention.Latency

set_option linter.style.header false

namespace MindFormal.A881CalibratedScan
noncomputable section
open CompanionAttention

/-- At fixed entry, read level and rate the finite held latency identifies
the effective target. This statement is restricted to the reachable branch. -/
theorem held_latency_injective {ν x b a₁ a₂ : ℝ} (hν : 0 < ν)
    (hx : x < b) (ha₁ : b < a₁) (ha₂ : b < a₂) :
    referenceLatency ν a₁ x b = referenceLatency ν a₂ x b ↔ a₁ = a₂ := by
  constructor
  · intro h
    rcases lt_trichotomy a₁ a₂ with hlt | heq | hgt
    · exact False.elim ((ne_of_lt (referenceLatency_strict hν hlt le_rfl hx ha₁)) h.symm)
    · exact heq
    · exact False.elim ((ne_of_lt (referenceLatency_strict hν hgt le_rfl hx ha₂)) h)
  · rintro rfl
    rfl

/-- All compared sizes use one calibration. No conclusion about changing
starts, thresholds, eligibility or report delays is drawn. -/
theorem held_flatness_iff {I : Type*} (a : I → ℝ) (i₀ : I)
    {ν x b : ℝ} (hν : 0 < ν) (hx : x < b) (ha : ∀ i, b < a i) :
    (∀ i, referenceLatency ν (a i) x b = referenceLatency ν (a i₀) x b) ↔
      ∀ i, a i = a i₀ := by
  exact forall_congr' fun i ↦ held_latency_injective hν hx (ha i) (ha i₀)

end
end MindFormal.A881CalibratedScan
