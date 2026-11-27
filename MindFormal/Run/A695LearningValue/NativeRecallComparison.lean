import MindFormal.Run.A695LearningValue.NativeOUComparison
import MindFormal.Tools.A695LearningValue.ForcingDynamics

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set A617Settling
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- A native probe is compared on its original Brownian row with the
recall forcing, retaining both target error and its actual entering state. -/
theorem activity_window_recall_comparison (G : PhysicalGlobalData N n T Λ) (i : Fin N)
    {a : ℝ} (ha : 0 ≤ a) (H : ℝ≥0) (γ K : ℝ)
    (w : C(Icc (0 : ℝ≥0) H, ℝ)) (hν : G.data.activity.ν = 1)
    (hrow : ∀ t : HorizonTime (H : ℝ),
      G.driver (a+t : ℝ).toNNReal (.inr (.inl i))-
        G.driver a.toNNReal (.inr (.inl i))=
        γ*(w (realTime H t)-w ⟨0,bot_le,bot_le⟩))
    {δ : ℝ} (hδ : 0 ≤ δ) {a₀ : ℝ}
    (htarget : ∀ s : HorizonTime (H : ℝ),
      |G.target i (a+s)-K*(1-Real.exp (-(s : ℝ)))/4| ≤ δ)
    (t : HorizonTime (H : ℝ)) :
    |mindActivity (G.state (a+t)) i-
      centeredOU H a₀ γ (K • recallForcing (H : ℝ)) w t| ≤
      δ+Real.exp (-(t : ℝ))*|mindActivity (G.state a) i-a₀| := by
  let x := activityBlock G i a (H : ℝ)
  let y := centeredOU H (mindActivity (G.state a) i) γ (K • recallForcing (H : ℝ)) w
  let v := γ • w.comp (realTime H)
  have hx := scalarDynamics_change_driver H.coe_nonneg x
    (innovationBlock G i a (H : ℝ)) v _
    (activity_block_dynamics G i ha H.coe_nonneg) (by
      intro s
      change G.driver (a+s : ℝ).toNNReal (.inr (.inl i))-
        G.driver (a+0 : ℝ).toNNReal (.inr (.inl i))=
        γ*w (realTime H s)-γ*w (realTime H ⟨0,le_rfl,H.coe_nonneg⟩)
      have hz : realTime H ⟨0,le_rfl,H.coe_nonneg⟩=⟨0,bot_le,bot_le⟩ := by
        apply Subtype.ext
        rfl
      rw [hz]
      simpa only [add_zero,mul_sub] using hrow s)
  have hstart0 : 0 ≤ mindActivity (G.state a) i := (G.realPath a).property.1 i
  have hy := centeredOU_recall_dynamics H hstart0 γ K w
  have he := shared_target_error H.coe_nonneg (show (0 : ℝ) ≤ 1 by norm_num)
    x y v _ _ (fun s ↦ G.target i (a+s)) (fun s ↦ K*(1-Real.exp (-s))/4) hx hy
    (fun s ↦ by
      change G.data.activity.ν*(G.target i (a+s)-x.IccExtend H.coe_nonneg s)=_
      rw [hν]
      have hv : x.IccExtend H.coe_nonneg s=x s := Set.IccExtend_val H.coe_nonneg x s
      rw [hv])
    (fun s ↦ by
      change K*(1-Real.exp (-(s : ℝ)))/4-y.IccExtend H.coe_nonneg s=_
      have hv : y.IccExtend H.coe_nonneg s=y s := Set.IccExtend_val H.coe_nonneg y s
      rw [hv,one_mul]) hδ
    (by
      change mindActivity (G.state (a+0)) i=y ⟨0,le_rfl,H.coe_nonneg⟩
      rw [add_zero]
      exact (centeredOU_initial H hstart0 γ _ (by simp [recallForcing_zero]) w).symm)
    t (fun s _ ↦ htarget s)
  have hd := centeredOU_initial_contraction H (mindActivity (G.state a) i) a₀ γ
    (K • recallForcing (H : ℝ)) w t
  exact (abs_sub_le _ (y t) _).trans (add_le_add he hd)

end
end MindFormal.A695LearningValue
