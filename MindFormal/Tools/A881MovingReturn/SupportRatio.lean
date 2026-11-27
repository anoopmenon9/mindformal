import MindFormal.Tools.A881MovingReturn.ContractionComparison
import MindFormal.Tools.A881MovingReturn.FadingConvolution
set_option linter.style.header false

namespace MindFormal.A881MovingReturn
noncomputable section

def completeRatio (σ z background load : ℝ) : ℝ := z / (σ + z + background + load)

theorem complete_ratio_iff {σ z₁ z₂ b₁ b₂ D₁ D₂ : ℝ}
    (hP₁ : 0 < σ + z₁ + b₁ + D₁) (hP₂ : 0 < σ + z₂ + b₂ + D₂) :
    completeRatio σ z₂ b₂ D₂ ≤ completeRatio σ z₁ b₁ D₁ ↔
      z₂ * (σ + z₁ + b₁ + D₁) ≤ z₁ * (σ + z₂ + b₂ + D₂) :=
  div_le_div_iff₀ hP₂ hP₁

/-- Removing all useful support reverses the target advantage even
with strictly less rival load. Both self contributions and backgrounds
remain in the denominators. -/
theorem support_loss_reverses {σ z b₁ b₂ D δ t : ℝ}
    (hσ : 0 < σ) (hz : 0 < z) (_hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hD : 0 < D) :
    D * Real.exp (-δ * t) < 2 * D * Real.exp (-δ * t) ∧
      completeRatio σ 0 b₁ (D * Real.exp (-δ * t)) = 0 ∧
      completeRatio σ 0 b₁ (D * Real.exp (-δ * t)) <
        completeRatio σ z b₂ (2 * D * Real.exp (-δ * t)) := by
  have hload : 0 < D * Real.exp (-δ * t) := mul_pos hD (Real.exp_pos _)
  have hp : 0 < σ + z + b₂ + 2 * D * Real.exp (-δ * t) := by linarith
  exact ⟨by linarith, by simp [completeRatio], by
    simpa only [completeRatio, zero_div] using div_pos hz hp⟩

/-- Exact D4 tail driven by a zero-target activity. A single fading
exponential is not silently substituted for this two-rate expression. -/
theorem trace_tail {rate : ℝ} (hrate : 0 < rate) (ν x r t : ℝ) :
    expConv rate r (fun s => x * Real.exp (-ν * s)) t =
      if rate = ν then (r + rate * x * t) * Real.exp (-rate * t)
      else r * Real.exp (-rate * t) + rate * x *
        ((Real.exp (-ν * t) - Real.exp (-rate * t)) / (rate - ν)) := by
  have he : expConv rate r (fun s => x * Real.exp (-ν * s)) t = lag rate ν r (rate * x) t := by
    rw [lag_eq_expConv hrate]
    congr 2
    funext s
    field_simp
  rw [he]
  split_ifs with h
  · subst ν
    rw [lag_resonant]
    ring
  · exact lag_nonresonant h r (rate * x) t

structure SupportRatioFacts : Prop where
  full_ratio : ∀ (σ z₁ z₂ b₁ b₂ D₁ D₂ : ℝ),
    0 < σ + z₁ + b₁ + D₁ → 0 < σ + z₂ + b₂ + D₂ →
    (completeRatio σ z₂ b₂ D₂ ≤ completeRatio σ z₁ b₁ D₁ ↔
      z₂ * (σ + z₁ + b₁ + D₁) ≤ z₁ * (σ + z₂ + b₂ + D₂))
  reversal : ∀ (σ z b₁ b₂ D δ t : ℝ), 0 < σ → 0 < z → 0 ≤ b₁ → 0 ≤ b₂ → 0 < D →
    D * Real.exp (-δ * t) < 2 * D * Real.exp (-δ * t) ∧
    completeRatio σ 0 b₁ (D * Real.exp (-δ * t)) = 0 ∧
    completeRatio σ 0 b₁ (D * Real.exp (-δ * t)) <
      completeRatio σ z b₂ (2 * D * Real.exp (-δ * t))
  trace : ∀ (rate ν x r t : ℝ), 0 < rate →
    expConv rate r (fun s => x * Real.exp (-ν * s)) t =
      if rate = ν then (r + rate * x * t) * Real.exp (-rate * t)
      else r * Real.exp (-rate * t) + rate * x *
        ((Real.exp (-ν * t) - Real.exp (-rate * t)) / (rate - ν))

theorem support_ratio_facts : SupportRatioFacts where
  full_ratio _ _ _ _ _ _ _ hp₁ hp₂ := complete_ratio_iff hp₁ hp₂
  reversal _ _ _ _ _ _ _ hσ hz hb₁ hb₂ hD := support_loss_reverses hσ hz hb₁ hb₂ hD
  trace _rate ν x r t hr := trace_tail hr ν x r t

end
end MindFormal.A881MovingReturn
