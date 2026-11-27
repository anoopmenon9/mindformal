import MindFormal.Tools.ActivityConvolution

set_option linter.style.header false
set_option linter.style.whitespace false

/-! Finite-limit obstruction by integrated increments on fixed-length windows.
No inference from convergence of a function to convergence of its derivative. -/
namespace MindFormal.ResponsivePerturbation
noncomputable section
open Set MeasureTheory Filter Topology

/-- A convergent path cannot have uniformly positive drift on arbitrarily
late windows of one fixed positive length. -/
theorem positive_windows_impossible (x f : ℝ → ℝ) (times : ℕ → ℝ)
    (d c L : ℝ) (hd : 0 < d) (hc : 0 < c)
    (hx : Tendsto x atTop (𝓝 L)) (ht : Tendsto times atTop atTop)
    (hf : ∀ᶠ s in atTop, c ≤ f s)
    (hi : ∀ k, IntervalIntegrable f volume (times k) (times k+d))
    (he : ∀ k, (∫ s in times k..times k+d, f s) ≤ x (times k+d)-x (times k)) : False := by
  have hdelta : Tendsto (fun k ↦ x (times k+d)-x (times k)) atTop (𝓝 0) := by
    simpa using (hx.comp (ht.atTop_add tendsto_const_nhds)).sub (hx.comp ht)
  have hsmall : ∀ᶠ k in atTop, x (times k+d)-x (times k) < d*c :=
    (tendsto_order.mp hdelta).2 _ (mul_pos hd hc)
  obtain ⟨b,hb⟩ := eventually_atTop.mp hf
  have hlate : ∀ᶠ k in atTop, b ≤ times k := ht.eventually (eventually_ge_atTop b)
  obtain ⟨k,hk,hbk⟩ := (hsmall.and hlate).exists
  have hbound := intervalIntegral.integral_mono_on (show times k ≤ times k+d by linarith)
    (intervalIntegrable_const (c := c)) (hi k) (fun s hs ↦ hb s (hbk.trans hs.1))
  rw [intervalIntegral.integral_const] at hbound
  simp only [smul_eq_mul] at hbound
  linarith [he k]

/-- If a drift has one finite limiting value and its integral gives the
increments on fixed-length late windows, that value is zero. This applies
separately to each phase of the source's alternating responsive input. -/
theorem window_drift_limit_zero (x f : ℝ → ℝ) (times : ℕ → ℝ)
    (d xstar fstar : ℝ) (hd : 0 < d)
    (hx : Tendsto x atTop (𝓝 xstar)) (hf : Tendsto f atTop (𝓝 fstar))
    (ht : Tendsto times atTop atTop)
    (hi : ∀ k, IntervalIntegrable f volume (times k) (times k+d))
    (he : ∀ k, x (times k+d)-x (times k) = ∫ s in times k..times k+d, f s) :
    fstar = 0 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · apply positive_windows_impossible (fun t ↦ -x t) (fun t ↦ -f t) times d
      (-fstar/2) (-xstar) hd (by linarith) hx.neg ht
      ((tendsto_order.mp hf.neg).1 _ (by linarith) |>.mono fun _ h ↦ h.le)
      (fun k ↦ (hi k).neg)
    intro k
    rw [intervalIntegral.integral_neg,← he k]
    linarith
  · exact positive_windows_impossible x f times d (fstar/2) xstar hd (by linarith)
      hx ht ((tendsto_order.mp hf).1 _ (by linarith) |>.mono fun _ h ↦ h.le)
      hi (fun k ↦ (he k).symm.le)

end
end MindFormal.ResponsivePerturbation
