import MindFormal.Tools.A640SharedReports.Rectangles

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports
noncomputable section
open Set MeasureTheory

/-- The actual moving target is retained inside its convolution. Only the
original additive innovation is compared to zero; the physical floor stays. -/
theorem scalar_convolution_bound {H ν:ℝ} (hH:0 ≤ H) (hν:0<ν)
    (x ξ:C(HorizonTime H,ℝ)) (T:ℝ→ℝ) (hT:IntervalIntegrable T volume 0 H)
    (hT0:∀ s∈Icc (0:ℝ) H,0 ≤ T s)
    (D:ScalarDynamics hH x ξ (fun s ↦ ν*(T s-x.IccExtend hH s)))
    {b:ℝ} (hb:0 ≤ b) (noise:∀ t,|ξ t-ξ ⟨0,le_rfl,hH⟩| ≤ b)
    (t:HorizonTime H) :
    |x t-expConv ν (x ⟨0,le_rfl,hH⟩) T t| ≤ 2*b := by
  obtain ⟨y,hy,hDy⟩:=A641Awareness.reference_dynamics hH hν (D.nonnegative _) T hT hT0
  have hh:=A641Awareness.ordered_scalar_enclosure hH hν.le x y y ξ
    (fun s ↦ ν*(T s-x.IccExtend hH s))
    (fun s ↦ ν*(T s-expConv ν (x ⟨0,le_rfl,hH⟩) T s))
    (fun s ↦ ν*(T s-expConv ν (x ⟨0,le_rfl,hH⟩) T s))
    T T T D hDy hDy (fun s ↦ by
      change ν*(T s-Set.IccExtend hH x s)=ν*(T s-x s)
      rw [Set.IccExtend_val hH x s])
      (fun _ ↦ by rw [hy]) (fun _ ↦ by rw [hy])
    (by simp only [hy,expConv_zero,le_refl,and_self]) hb t
    (fun _ _ ↦ ⟨le_rfl,le_rfl⟩) (fun s _ ↦ noise s)
  rw [hy] at hh
  exact abs_le.mpr ⟨by linarith [hh.1],by linarith [hh.2]⟩

end
end MindFormal.A640SharedReports
