import MindFormal.Run.A640ImaginedGoal.Native
import MindFormal.Tools.A640ImaginedGoal.Support
import MindFormal.Run.A617Judgment.ActivityRanges
set_option linter.style.header false

namespace MindFormal.A640ImaginedGoal
noncomputable section
open Set MeasureTheory CountableContinuationRepair

variable {N n : ℕ} {V Λ : Type*} [Fintype V] [Fintype Λ]

/-- A lower bound on the complete actual target suffices. Its ordinary
activity floor is retained by the installed convolution estimate. -/
theorem access_lower (R : SharpPath N n V Λ) (i : Fin N)
    {H b T : ℝ} (hH : 0 ≤ H)
    (hn : ∀ t ∈ Icc 0 H, |R.driver t.toNNReal (.inr (.inl i))| ≤ b)
    (ht : ∀ t ∈ Icc 0 H, T ≤ R.target i t) :
    RedundantPrice.held R.data.activity.ν H (mindActivity (R.state 0) i) T - 2 * b ≤
      mindActivity (R.state H) i := by
  have he := R.activity_near_targetConv i hn H ⟨hH, le_rfl⟩
  have hl := expConv_mono R.data.activity.ν_pos hH
    (le_refl (mindActivity (R.state 0) i)) (T := fun _ ↦ T)
    intervalIntegrable_const (R.target_integrable i hH) ht
  rw [RedundantPrice.convolution_held R.data.activity.ν_pos] at hl
  change |mindActivity (R.state H) i - expConv _ _ _ H| ≤ _ at he
  linarith [(abs_le.mp he).1]

theorem access_by_deadline (R : SharpPath N n V Λ) (i : Fin N)
    {H b T α : ℝ} (hH : 0 ≤ H) (hb : 0 ≤ b)
    (hx : mindActivity (R.state 0) i < α) (hT : α + 2 * b < T)
    (hn : ∀ t ∈ Icc 0 H, |R.driver t.toNNReal (.inr (.inl i))| ≤ b)
    (ht : ∀ t ∈ Icc 0 H, T ≤ R.target i t)
    (hdeadline : Real.log ((T - mindActivity (R.state 0) i) / (T - α - 2 * b)) /
      R.data.activity.ν < H) : α < mindActivity (R.state H) i :=
  (held_deadline R.data.activity.ν_pos hx hb hT hdeadline).trans_le
    (access_lower R i hH hn ht)

end
end MindFormal.A640ImaginedGoal
