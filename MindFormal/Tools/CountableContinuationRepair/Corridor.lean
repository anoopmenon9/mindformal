import MindFormal.Tools.CountableContinuationRepair.Normal
set_option linter.style.header false

namespace MindFormal.CountableContinuationRepair
noncomputable section
open Set MeasureTheory
open scoped Topology

/-- Complete integral paths with actual normal pushes on the same product
domain. The hypothesis is a local writer inequality, not a path corridor. -/
theorem normal_corridor_prefix {H : ℝ} {I : Type*} [Fintype I]
    (hH : 0 ≤ H) (lo hi : I → Option ℝ) (f g : ℝ → I → ℝ)
    (hf : IntervalIntegrable f volume 0 H) (hg : IntervalIntegrable g volume 0 H)
    (a b : I → ℝ) (w v x y : C(HorizonTime H, I → ℝ))
    (p : NormalPath hH lo hi x) (q : NormalPath hH lo hi y)
    (hx : ∀ t, x t = forcingInput hH f hf a w t + p.correction t)
    (hy : ∀ t, y t = forcingInput hH g hg b v t + q.correction t)
    {d0 dw L Δ : ℝ} (hd0 : 0 ≤ d0) (hdw : 0 ≤ dw) (hL : 0 ≤ L) (hΔ : 0 ≤ Δ)
    (hstart : ‖a - b‖ ≤ d0)
    (T : HorizonTime H) (hdriver : ∀ s, s ≤ T → ‖w s - v s‖ ≤ dw)
    (m : ℝ → ℝ) (hm : IntervalIntegrable m volume 0 H)
    (hbudget : ∀ s : HorizonTime H, (∫ u in (0 : ℝ)..(s : ℝ), m u) ≤ Δ)
    (hfg : ∀ s : HorizonTime H, s ≤ T → ‖f s - g s‖ ≤ L * ‖x s - y s‖ + m s) :
    ∀ t, t ≤ T → ‖x t - y t‖ ≤ 2 * (d0 + dw + Δ) * Real.exp (2 * L * (t : ℝ)) := by
  let E := runningPathNorm (x - y)
  let D : ℝ → ℝ := E.IccExtend hH
  have hD : Continuous D := (E.IccExtend hH).continuous
  have he (t : HorizonTime H) : D t = E t := Set.IccExtend_val hH E t
  have hn : ∀ s ∈ Icc 0 H, 0 ≤ D s := by
    intro s hs
    rw [he ⟨s, hs⟩]
    exact (runningPathNorm_ge (x - y) _ _ le_rfl).1
  have hb (t : HorizonTime H) (ht : t ≤ T) :
      E t ≤ 2 * (d0 + dw + Δ) + (2 * L) * (∫ s in (0 : ℝ)..(t : ℝ), D s) := by
    have hi : 0 ≤ ∫ s in (0 : ℝ)..(t : ℝ), D s :=
      intervalIntegral.integral_nonneg t.property.1
        (fun s hs ↦ hn s ⟨hs.1, hs.2.trans t.property.2⟩)
    have hfree := forcingInput_corridor hH f g hf hg a b w v hL hstart t
      (fun s hs ↦ hdriver s (hs.trans ht)) m hm hbudget D hD hn (by
        intro s hs
        have hsD : ‖x s - y s‖ ≤ D s := by
          rw [he]
          exact (runningPathNorm_ge (x - y) s s le_rfl).2
        exact (hfg s (hs.trans ht)).trans
          (add_le_add (mul_le_mul_of_nonneg_left hsD hL) (le_refl _)))
    have hbound : E t ≤ 2 * (d0 + dw + Δ + L * (∫ s in (0 : ℝ)..(t : ℝ), D s)) := by
      apply runningPathNorm_le (x - y) t (by positivity)
      intro s hs
      exact p.error q (forcingInput hH f hf a w) (forcingInput hH g hg b v)
        hx hy s (by positivity) (fun r hrs ↦ hfree r (hrs.trans hs))
    linarith
  have hgr := pathwise_integral_gronwall (H := (T : ℝ))
    (by positivity : 0 ≤ 2 * (d0 + dw + Δ)) (by positivity : 0 ≤ 2 * L)
    D hD (fun s hs ↦ hn s ⟨hs.1, hs.2.trans T.property.2⟩) (by
      intro s hs
      simpa only [he ⟨s, hs.1, hs.2.trans T.property.2⟩] using
        hb ⟨s, hs.1, hs.2.trans T.property.2⟩ hs.2)
  intro t ht
  have hh := hgr t ⟨t.property.1, ht⟩
  rw [he] at hh
  exact (runningPathNorm_ge (x - y) t t le_rfl).2.trans hh

/-- First-contact closure. The noise bound is required only on a prefix
inside the enclosing box. The conclusion excludes that first contact. -/
theorem normal_corridor_closed {H : ℝ} {I : Type*} [Fintype I]
    (hH : 0 ≤ H) (lo hi : I → Option ℝ) (f g : ℝ → I → ℝ)
    (hf : IntervalIntegrable f volume 0 H) (hg : IntervalIntegrable g volume 0 H)
    (a b : I → ℝ) (w v x y : C(HorizonTime H, I → ℝ))
    (p : NormalPath hH lo hi x) (q : NormalPath hH lo hi y)
    (hx : ∀ t, x t = forcingInput hH f hf a w t + p.correction t)
    (hy : ∀ t, y t = forcingInput hH g hg b v t + q.correction t)
    {d0 dw L Δ R : ℝ} (hd0 : 0 ≤ d0) (hdw : 0 ≤ dw) (hL : 0 ≤ L) (hΔ : 0 ≤ Δ)
    (hstart : ‖a - b‖ ≤ d0)
    (hdriver : ∀ T, (∀ s, s ≤ T → ‖x s - y s‖ ≤ R) →
      ∀ s, s ≤ T → ‖w s - v s‖ ≤ dw)
    (m : ℝ → ℝ) (hm : IntervalIntegrable m volume 0 H)
    (hbudget : ∀ s : HorizonTime H, (∫ u in (0 : ℝ)..(s : ℝ), m u) ≤ Δ)
    (hlocal : ∀ s : HorizonTime H, ‖x s - y s‖ ≤ R →
      ‖f s - g s‖ ≤ L * ‖x s - y s‖ + m s)
    (hzero : ‖x ⟨0, le_rfl, hH⟩ - y ⟨0, le_rfl, hH⟩‖ < R)
    (hclose : 2 * (d0 + dw + Δ) * Real.exp (2 * L * H) < R) :
    ∀ t, ‖x t - y t‖ ≤ 2 * (d0 + dw + Δ) * Real.exp (2 * L * H) ∧
      ‖x t - y t‖ < R := by
  have htime (t : HorizonTime H) :
      2 * (d0 + dw + Δ) * Real.exp (2 * L * (t : ℝ)) ≤
        2 * (d0 + dw + Δ) * Real.exp (2 * L * H) := by
    gcongr
    exact t.property.2
  have hinside : ∀ t, ‖x t - y t‖ < R := by
    by_contra hh
    obtain ⟨t, ht⟩ := not_forall.mp hh
    obtain ⟨T, _, hT, hpre⟩ := continuousPath_first_exit hH (x - y) hzero
      ⟨t, le_of_not_gt ht⟩
    have hb := normal_corridor_prefix hH lo hi f g hf hg a b w v x y p q
      hx hy hd0 hdw hL hΔ hstart T (hdriver T hpre) m hm hbudget
      (fun s hs ↦ hlocal s (hpre s hs)) T le_rfl
    change ‖x T - y T‖ = R at hT
    have hc := (hb.trans (htime T)).trans_lt hclose
    rw [hT] at hc
    exact lt_irrefl R hc
  intro t
  exact ⟨(normal_corridor_prefix hH lo hi f g hf hg a b w v x y p q
    hx hy hd0 hdw hL hΔ hstart ⟨H, hH, le_rfl⟩
    (hdriver _ (fun s _ ↦ (hinside s).le)) m hm hbudget
    (fun s _ ↦ hlocal s (hinside s).le) t t.property.2).trans (htime t), hinside t⟩

end
end MindFormal.CountableContinuationRepair
