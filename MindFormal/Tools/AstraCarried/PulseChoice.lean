import Mathlib.Tactic

set_option linter.style.header false

namespace MindFormal.AstraCarried
noncomputable section

/-- One finite pulse amplitude works for every residual in the declared
bank/activity bound. This is a primitive algebraic choice, not a desired
activity trajectory or an event supplied by the consumer. -/
theorem pulse_amplitude_exists {k n σ g B δ : ℝ}
    (hk : 0 < k) (hg : 0 < g) (hδ : 0 < δ) :
    ∃ U : ℝ, max 0 B < U ∧
      ((1 / k - g - δ) + g) * (σ + k * U + n * B) ≤ U - B ∧
      U + B ≤ ((1 / k - g + δ) + g) * (k * (U - B)) ∧
      B ≤ g * (k * (U - B)) := by
  let A := B + (1 / k - δ) * (σ + n * B)
  let D := 2 * B + δ * k * B
  obtain ⟨U, hU⟩ := exists_gt
    (max (max 0 B) (max (A / (δ * k)) (max (D / (δ * k)) (B + B / (g * k)))))
  have h₀ : max 0 B < U := (le_max_left _ _).trans_lt hU
  have hA : A / (δ * k) < U := (le_trans (le_max_left _ _) (le_max_right _ _)).trans_lt hU
  have hD : D / (δ * k) < U :=
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans_lt hU
  have hZ : B + B / (g * k) < U :=
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans_lt hU
  have hAp := (div_lt_iff₀ (mul_pos hδ hk)).mp hA
  have hDp := (div_lt_iff₀ (mul_pos hδ hk)).mp hD
  have hZp := (div_lt_iff₀ (mul_pos hg hk)).mp (show B / (g * k) < U - B by linarith)
  have he : 1 / k * k = 1 := by field_simp
  refine ⟨U, h₀, ?_, ?_, ?_⟩
  · dsimp only [A] at hAp
    nlinarith [congrArg (fun z : ℝ ↦ z * U) he]
  · dsimp only [D] at hDp
    nlinarith [congrArg (fun z : ℝ ↦ z * U) he, congrArg (fun z : ℝ ↦ z * B) he]
  · nlinarith

end
end MindFormal.AstraCarried
