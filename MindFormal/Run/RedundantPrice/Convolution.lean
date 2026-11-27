import MindFormal.Run.ReferenceConvolution
import MindFormal.Tools.RedundantPrice.Held
import MindFormal.Run.ScoreCorridor
import MindFormal.Tools.RetellingSeparation.ConvolutionLead

set_option linter.style.header false
set_option linter.style.whitespace false

/-! Pathwise comparison consumes the actual aggregate driver, without any
restriction on the cardinality or independence of the original noise sources. -/
namespace MindFormal.RedundantPrice
noncomputable section
open Set MeasureTheory

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- Both bounds include the actual reflected equation's driver allowance. -/
theorem activity_bounds (R : PhysicalGlobalData N n T Λ) (i : Fin N)
    {H δ a b : ℝ} (hH : 0 ≤ H)
    (hn : ∀ t ∈ Icc (0:ℝ) H,|R.driver t.toNNReal (.inr (.inl i))| ≤ δ)
    (ht : ∀ t ∈ Icc (0:ℝ) H,a ≤ R.target i t ∧ R.target i t ≤ b) :
    held R.data.activity.ν H (mindActivity (R.state 0) i) a-2*δ ≤
      mindActivity (R.state H) i ∧
    mindActivity (R.state H) i ≤
      held R.data.activity.ν H (mindActivity (R.state 0) i) b+2*δ := by
  have he := R.activity_near_targetConv i hn H ⟨hH,le_rfl⟩
  have hi := R.target_integrable i hH
  have hl := expConv_mono R.data.activity.ν_pos hH (le_refl (mindActivity (R.state 0) i))
    (T := fun _ ↦ a) intervalIntegrable_const hi (fun t ht' ↦ (ht t ht').1)
  have hu := expConv_mono R.data.activity.ν_pos hH (le_refl (mindActivity (R.state 0) i))
    hi (T' := fun _ ↦ b) intervalIntegrable_const (fun t ht' ↦ (ht t ht').2)
  rw [convolution_held R.data.activity.ν_pos] at hl hu
  change |mindActivity (R.state H) i-expConv _ _ _ H| ≤ _ at he
  exact ⟨by linarith [(abs_le.mp he).1],by linarith [(abs_le.mp he).2]⟩

/-- A contrast uses two actual activities, and hence two reflection allowances. -/
theorem activity_contrast_bounds (R : PhysicalGlobalData N n T Λ) (i j : Fin N)
    {H δ a b : ℝ} (hH : 0 ≤ H)
    (hn : ∀ t ∈ Icc (0:ℝ) H,∀ k,|R.driver t.toNNReal (.inr (.inl k))| ≤ δ)
    (ht : ∀ t ∈ Icc (0:ℝ) H,a ≤ R.target i t-R.target j t ∧
      R.target i t-R.target j t ≤ b) :
    held R.data.activity.ν H (mindActivity (R.state 0) i-mindActivity (R.state 0) j) a-
      4*δ ≤ mindActivity (R.state H) i-mindActivity (R.state H) j ∧
    mindActivity (R.state H) i-mindActivity (R.state H) j ≤
      held R.data.activity.ν H (mindActivity (R.state 0) i-mindActivity (R.state 0) j) b+
      4*δ := by
  have hi := R.target_integrable i hH
  have hj := R.target_integrable j hH
  have he := R.activity_near_targetConv i (fun t ht' ↦ hn t ht' i) H ⟨hH,le_rfl⟩
  have hf := R.activity_near_targetConv j (fun t ht' ↦ hn t ht' j) H ⟨hH,le_rfl⟩
  have hl := expConv_mono R.data.activity.ν_pos hH
    (le_refl (mindActivity (R.state 0) i-mindActivity (R.state 0) j))
    (T := fun _ ↦ a) intervalIntegrable_const (hi.sub hj) (fun t ht' ↦ (ht t ht').1)
  have hu := expConv_mono R.data.activity.ν_pos hH
    (le_refl (mindActivity (R.state 0) i-mindActivity (R.state 0) j))
    (hi.sub hj) (T' := fun _ ↦ b) intervalIntegrable_const (fun t ht' ↦ (ht t ht').2)
  rw [convolution_held R.data.activity.ν_pos,
    ← RetellingSeparation.expConv_sub_exact hi hj] at hl hu
  change |mindActivity (R.state H) i-expConv _ _ _ H| ≤ _ at he
  change |mindActivity (R.state H) j-expConv _ _ _ H| ≤ _ at hf
  exact ⟨by linarith [(abs_le.mp he).1,(abs_le.mp hf).2],
    by linarith [(abs_le.mp he).2,(abs_le.mp hf).1]⟩

end
end MindFormal.RedundantPrice
