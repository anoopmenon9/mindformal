import MindFormal.Tools.ForcedCorridor
import MindFormal.Tools.IntegralRestart
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal
noncomputable section
open Set MeasureTheory

/-- Local reflected comparison through a specified prefix only. Restricting
both original equations lets the existing closed-corridor theorem remove the
exit on that prefix, without testing either drift after the prefix ends. -/
theorem reflectedForcing_corridor_before {H : ℝ} {I : Type*} [Fintype I]
    (hH : 0 ≤ H) (reflect : I → Bool) (f g : ℝ → I → ℝ)
    (hf : IntervalIntegrable f volume 0 H) (hg : IntervalIntegrable g volume 0 H)
    (a b : I → ℝ) (w v x y : C(HorizonTime H, I → ℝ))
    (hx : reflectedForcing hH reflect f hf a w = x)
    (hy : reflectedForcing hH reflect g hg b v = y)
    (cap : HorizonTime H) {d0 dw L Δ R : ℝ}
    (hd0 : 0 ≤ d0) (hdw : 0 ≤ dw) (hL : 0 ≤ L) (hΔ : 0 ≤ Δ)
    (hstart : ‖a-b‖ ≤ d0)
    (hdriver : ∀ T, T ≤ cap → (∀ s, s ≤ T → ‖x s-y s‖ ≤ R) →
      ∀ s, s ≤ T → ‖w s-v s‖ ≤ dw)
    (m : ℝ → ℝ) (hm : IntervalIntegrable m volume 0 H)
    (hbudget : ∀ s, s ≤ cap → (∫ u in (0 : ℝ)..(s : ℝ),m u) ≤ Δ)
    (hlocal : ∀ s, s ≤ cap → ‖x s-y s‖ ≤ R →
      ‖f s-g s‖ ≤ L*‖x s-y s‖+m s)
    (hzero : ‖x ⟨0,le_rfl,hH⟩-y ⟨0,le_rfl,hH⟩‖ < R)
    (hclose : 2*(d0+dw+Δ)*Real.exp (2*L*H) < R) :
    ∀ t, t ≤ cap → ‖x t-y t‖ ≤ 2*(d0+dw+Δ)*Real.exp (2*L*H) ∧
      ‖x t-y t‖ < R := by
  have hx' := reflectedForcing_prefix hH cap reflect f hf a w
  have hy' := reflectedForcing_prefix hH cap reflect g hg b v
  rw [hx] at hx'
  rw [hy] at hy'
  have htime : 2*(d0+dw+Δ)*Real.exp (2*L*(cap : ℝ)) ≤
      2*(d0+dw+Δ)*Real.exp (2*L*H) := by
    gcongr
    exact cap.property.2
  have hh := reflectedForcing_corridor_closed cap.property.1 reflect f g
    (forcing_prefix_integrable hH cap f hf) (forcing_prefix_integrable hH cap g hg)
    a b (prefixPath cap w) (prefixPath cap v) (prefixPath cap x) (prefixPath cap y)
    hx' hy' hd0 hdw hL hΔ hstart
    (by
      intro T hT s hs
      exact hdriver (prefixTime cap T) T.property.2
        (fun r hr ↦ hT ⟨r,r.property.1,hr.trans T.property.2⟩ hr)
        (prefixTime cap s) hs)
    m (hm.mono_set (by
      rw [uIcc_of_le cap.property.1,uIcc_of_le hH]
      exact Icc_subset_Icc le_rfl cap.property.2))
    (fun s ↦ hbudget (prefixTime cap s) s.property.2)
    (fun s hs ↦ hlocal (prefixTime cap s) s.property.2 hs)
    hzero (htime.trans_lt hclose)
  intro t ht
  exact ⟨(hh ⟨t,t.property.1,ht⟩).1.trans htime,(hh ⟨t,t.property.1,ht⟩).2⟩

end
end MindFormal
