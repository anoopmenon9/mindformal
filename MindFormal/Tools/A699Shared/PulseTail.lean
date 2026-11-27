import MindFormal.Tools.AstraCarried.PulseChoice
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section

/-- Every larger amplitude preserves the finite launch inequalities.
This permits one pulse for a whole finite battery of fixed physical views. -/
theorem pulse_amplitude_tail {k n σ g B δ : ℝ}
    (hk : 0 < k) (hg : 0 < g) (hδ : 0 < δ) :
    ∃ U₀ : ℝ, max 0 B < U₀ ∧ ∀ U : ℝ, U₀ ≤ U →
      max 0 B < U ∧
      ((1 / k - g - δ) + g) * (σ + k * U + n * B) ≤ U - B ∧
      U + B ≤ ((1 / k - g + δ) + g) * (k * (U - B)) ∧
      B ≤ g * (k * (U - B)) := by
  obtain ⟨U₀, h₀, hl, hu, hz⟩ := AstraCarried.pulse_amplitude_exists
    (n := n) (σ := σ) (B := B) hk hg hδ
  refine ⟨U₀, h₀, fun U hU ↦ ⟨h₀.trans_le hU, ?_, ?_, ?_⟩⟩
  all_goals
    have he : 1 / k * k = 1 := by field_simp
    have hp := mul_nonneg (mul_pos hδ hk).le (sub_nonneg.mpr hU)
    have hq := mul_nonneg (mul_pos hg hk).le (sub_nonneg.mpr hU)
    nlinarith [congrArg (fun x : ℝ ↦ x * U) he,
      congrArg (fun x : ℝ ↦ x * U₀) he, congrArg (fun x : ℝ ↦ x * B) he]

end
end MindFormal.A699Shared
