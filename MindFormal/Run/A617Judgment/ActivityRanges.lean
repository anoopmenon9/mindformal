import MindFormal.Run.A617Judgment.WriterRanges
import MindFormal.Tools.RedundantPrice.Held
set_option linter.style.header false

namespace MindFormal.A617Judgment
noncomputable section
open Set MeasureTheory CountableContinuationRepair

variable {N n : ℕ} {V Λ : Type*} [Fintype V] [Fintype Λ]

/-- Original floor activity, with its own target and aggregate innovation.
The state and target conditions are derived on the shared event by consumers. -/
theorem sharp_activity_bounds (R : SharpPath N n V Λ) (i : Fin N)
    {H δ a b : ℝ} (hH : 0 ≤ H)
    (hn : ∀ t ∈ Icc (0 : ℝ) H, |R.driver t.toNNReal (.inr (.inl i))| ≤ δ)
    (ht : ∀ t ∈ Icc (0 : ℝ) H, a ≤ R.target i t ∧ R.target i t ≤ b) :
    RedundantPrice.held R.data.activity.ν H (mindActivity (R.state 0) i) a - 2 * δ ≤
      mindActivity (R.state H) i ∧
    mindActivity (R.state H) i ≤
      RedundantPrice.held R.data.activity.ν H (mindActivity (R.state 0) i) b + 2 * δ := by
  have he := R.activity_near_targetConv i hn H ⟨hH,le_rfl⟩
  have hi := R.target_integrable i hH
  have hl := expConv_mono R.data.activity.ν_pos hH (le_refl (mindActivity (R.state 0) i))
    (T := fun _ ↦ a) intervalIntegrable_const hi (fun t ht' ↦ (ht t ht').1)
  have hu := expConv_mono R.data.activity.ν_pos hH (le_refl (mindActivity (R.state 0) i))
    hi (T' := fun _ ↦ b) intervalIntegrable_const (fun t ht' ↦ (ht t ht').2)
  rw [RedundantPrice.convolution_held R.data.activity.ν_pos] at hl hu
  change |mindActivity (R.state H) i - expConv _ _ _ H| ≤ _ at he
  exact ⟨by linarith [(abs_le.mp he).1],by linarith [(abs_le.mp he).2]⟩

end
end MindFormal.A617Judgment
