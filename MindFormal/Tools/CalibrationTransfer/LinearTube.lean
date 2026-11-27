import MindFormal.Tools.CalibrationTransfer.ReflectedBarrier
import MindFormal.Tools.PiecewiseComparison
set_option linter.style.header false

namespace MindFormal.CalibrationTransfer
noncomputable section
open Set MeasureTheory
open scoped BigOperators

/-- A scalar equation with minimal lower and upper normal pushes. The
range may have either face, both, or neither; no enclosure is a field. -/
structure NormalDynamics {H : ℝ} (hH : 0 ≤ H) (lo hi : Option ℝ)
    (x w : C(HorizonTime H, ℝ)) (f : ℝ → ℝ) where
  lower : C(HorizonTime H, ℝ)
  upper : C(HorizonTime H, ℝ)
  lower_mono : Monotone lower
  upper_mono : Monotone upper
  lower_bound : ∀ a, lo = some a → ∀ t, a ≤ x t
  upper_bound : ∀ b, hi = some b → ∀ t, x t ≤ b
  lower_absent : lo = none → lower = 0
  upper_absent : hi = none → upper = 0
  lower_flat : ∀ a, lo = some a → ∀ s t, s ≤ t →
    (∀ u ∈ Icc s t, a < x u) → lower s = lower t
  upper_flat : ∀ b, hi = some b → ∀ s t, s ≤ t →
    (∀ u ∈ Icc s t, x u < b) → upper s = upper t
  integrable : IntervalIntegrable f volume 0 H
  equation : ∀ t, x t = x ⟨0, le_rfl, hH⟩ + (∫ s in (0 : ℝ)..(t : ℝ), f s) +
    (w t - w ⟨0, le_rfl, hH⟩) + (lower t - upper t)

theorem NormalDynamics.restoring {H : ℝ} {hH : 0 ≤ H} {lo hi : Option ℝ}
    {x y w v : C(HorizonTime H, ℝ)} {f g : ℝ → ℝ}
    (hx : NormalDynamics hH lo hi x w f) (hy : NormalDynamics hH lo hi y v g) :
    Restoring x y (hx.lower - hx.upper) (hy.lower - hy.upper) := by
  apply restoring_of_normal x y hx.lower hx.upper hy.lower hy.upper
    hx.upper_mono hy.lower_mono
  · intro s t hst hxy
    rcases Option.eq_none_or_eq_some lo with hl | ⟨a, hl⟩
    · simp only [hx.lower_absent hl, ContinuousMap.zero_apply]
    · exact hx.lower_flat a hl s t hst fun u hu ↦
        (hy.lower_bound a hl u).trans_lt (hxy u hu)
  · intro s t hst hxy
    rcases Option.eq_none_or_eq_some hi with hh | ⟨b, hh⟩
    · simp only [hy.upper_absent hh, ContinuousMap.zero_apply]
    · exact hy.upper_flat b hh s t hst fun u hu ↦
        (hxy u hu).trans_le (hx.upper_bound b hh u)

/-- Normal reflection at either face preserves the dissipative comparison.
The allowance is the exact convolution of the full target difference plus
the primitive-innovation bill, with entering error retained. -/
theorem linear_tube {H ν b d0 : ℝ} (hH : 0 ≤ H) (hν : 0 < ν)
    (lo hi : Option ℝ) (x y w : C(HorizonTime H, ℝ)) (T Tb : ℝ → ℝ)
    (hx : NormalDynamics hH lo hi x w
      (fun s ↦ ν * (T s - x.IccExtend hH s)))
    (hy : NormalDynamics hH lo hi y 0
      (fun s ↦ ν * (Tb s - y.IccExtend hH s)))
    (hT : IntervalIntegrable T volume 0 H) (hTb : IntervalIntegrable Tb volume 0 H)
    (hb : 0 ≤ b) (hd0 : 0 ≤ d0)
    (hstart : |x ⟨0, le_rfl, hH⟩ - y ⟨0, le_rfl, hH⟩| ≤ d0)
    (t : HorizonTime H)
    (hnoise : ∀ s, s ≤ t → |w s - w ⟨0, le_rfl, hH⟩| ≤ b) :
    |x t - y t| ≤ expConv ν d0 (fun s ↦ |T s - Tb s|) t + 2 * b := by
  let d : ℝ → ℝ := fun s ↦ |T s - Tb s|
  let B := expConv ν d0 d
  have hd : IntervalIntegrable d volume 0 H := (hT.sub hTb).abs
  have hBi := expConv_integral (ν := ν) (x₀ := d0) hH hd
  have hBc : ContinuousOn B (Icc 0 H) := by
    simpa only [uIcc_of_le hH] using hBi.1.continuousOn
  let BC : C(HorizonTime H, ℝ) :=
    ⟨fun s ↦ B s, hBc.comp_continuous continuous_subtype_val (fun s ↦ s.property)⟩
  have hBnn (s : HorizonTime H) : 0 ≤ BC s := by
    change 0 ≤ Real.exp (-ν * s) * (d0 + ν * ∫ r in (0 : ℝ)..(s : ℝ), Real.exp (ν * r) * d r)
    apply mul_nonneg (Real.exp_pos _).le
    apply add_nonneg hd0
    apply mul_nonneg hν.le
    exact intervalIntegral.integral_nonneg s.property.1 (fun r _ ↦ by dsimp [d]; positivity)
  let q := fun s ↦ ν * (d s - B s)
  have hq : IntervalIntegrable q volume 0 H :=
    (hd.sub (hBc.intervalIntegrable_of_Icc hH)).const_mul ν
  have heB (s : HorizonTime H) : BC s = BC ⟨0, le_rfl, hH⟩ +
      ∫ r in (0 : ℝ)..(s : ℝ), q r := by
    have he := hBi.2 0 s le_rfl s.property.1 s.property.2
    change B s = B 0 + _
    linarith only [he]
  have hB0 : BC ⟨0, le_rfl, hH⟩ = d0 := expConv_zero ν d0 d
  have hup := reflected_barrier hH x y w 0 (hx.lower - hx.upper)
    (hy.lower - hy.upper) BC _ _ q hx.integrable hy.integrable hq
    hx.equation hy.equation heB hBnn (hx.restoring hy) hb
    (by rw [hB0]; exact (abs_le.mp hstart).2) t (by
      intro s hs
      simpa only [ContinuousMap.zero_apply, sub_self, sub_zero] using hnoise s hs) (by
      intro s _ hxy
      simp only [ContinuousMap.coe_IccExtend, Set.IccExtend_val]
      change ν * (T s - x s) ≤ ν * (Tb s - y s) + ν * (d s - B s)
      have he := le_abs_self (T s - Tb s)
      change y s + B s ≤ x s at hxy
      dsimp only [d] at *
      nlinarith [hν])
  have hlo := reflected_barrier hH y x 0 w (hy.lower - hy.upper)
    (hx.lower - hx.upper) BC _ _ q hy.integrable hx.integrable hq
    hy.equation hx.equation heB hBnn (hy.restoring hx) hb
    (by rw [hB0]; linarith [(abs_le.mp hstart).1]) t (by
      intro s hs
      simpa only [ContinuousMap.zero_apply, sub_self, zero_sub, abs_neg] using hnoise s hs) (by
      intro s _ hyx
      simp only [ContinuousMap.coe_IccExtend, Set.IccExtend_val]
      change ν * (Tb s - y s) ≤ ν * (T s - x s) + ν * (d s - B s)
      have he := neg_abs_le (T s - Tb s)
      change x s + B s ≤ y s at hyx
      dsimp only [d] at *
      nlinarith [hν])
  change |x t - y t| ≤ BC t + 2 * b
  exact abs_le.mpr ⟨by linarith, hup⟩

end
end MindFormal.CalibrationTransfer
