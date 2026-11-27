import MindFormal.Run.A617Settling.Activity
import MindFormal.Tools.A695LearningValue.OUZeroDynamics
import MindFormal.Tools.A695LearningValue.SharedTarget

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set A617Settling
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- A translated native activity window is compared with zero-target OU
on its own original row. The entering coordinate is charged explicitly. -/
theorem activity_window_ou_comparison (G : PhysicalGlobalData N n T Λ) (i : Fin N)
    {a : ℝ} (ha : 0 ≤ a) (H : ℝ≥0) (γ : ℝ)
    (w : C(Icc (0 : ℝ≥0) H, ℝ)) (hν : G.data.activity.ν = 1)
    (hrow : ∀ t : HorizonTime (H : ℝ),
      G.driver (a+t : ℝ).toNNReal (.inr (.inl i))-
        G.driver a.toNNReal (.inr (.inl i))=
        γ*(w (realTime H t)-w ⟨0,bot_le,bot_le⟩))
    {c : ℝ} (hc : 0 ≤ c)
    (htarget : ∀ s : HorizonTime (H : ℝ), G.target i (a+s) ≤ c)
    (t : HorizonTime (H : ℝ)) :
    |mindActivity (G.state (a+t)) i-centeredOU H 0 γ 0 w t| ≤
      c+Real.exp (-(t : ℝ))*mindActivity (G.state a) i := by
  let x := activityBlock G i a (H : ℝ)
  let y := centeredOU H (mindActivity (G.state a) i) γ 0 w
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
  have hy := centeredOU_zero_dynamics H hstart0 γ w
  have he := shared_target_error H.coe_nonneg (show (0 : ℝ) ≤ 1 by norm_num)
    x y v _ _ (fun s ↦ G.target i (a+s)) (fun _ ↦ 0) hx hy
    (fun s ↦ by
      change G.data.activity.ν*(G.target i (a+s)-x.IccExtend H.coe_nonneg s)=_
      rw [hν]
      have hv : x.IccExtend H.coe_nonneg s=x s := Set.IccExtend_val H.coe_nonneg x s
      rw [hv])
    (fun s ↦ by
      change 1*(0-y.IccExtend H.coe_nonneg s)=_
      have hv : y.IccExtend H.coe_nonneg s=y s := Set.IccExtend_val H.coe_nonneg y s
      rw [hv]) hc
    (by
      change mindActivity (G.state (a+0)) i=y ⟨0,le_rfl,H.coe_nonneg⟩
      rw [add_zero]
      exact (centeredOU_initial H hstart0 γ 0 rfl w).symm)
    t (fun s _ ↦ by
      rw [sub_zero,abs_of_nonneg (G.target_bounds i (a+s)).1]
      exact htarget s)
  have hd := centeredOU_initial_contraction H (mindActivity (G.state a) i) 0 γ 0 w t
  rw [sub_zero,abs_of_nonneg hstart0] at hd
  exact (abs_sub_le _ (y t) _).trans (add_le_add he hd)

end
end MindFormal.A695LearningValue
