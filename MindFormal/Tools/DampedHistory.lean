import MindFormal.Tools.ActivityConvolution
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory

/-- Exact variation of constants for a continuous innovation plus regulator,
using ordinary integrals only. The innovation need not have finite variation
or a time derivative. This is the pathwise integrating-factor identity used
by support histories, with the regulator included in `A`. -/
theorem damped_history {ν H : ℝ} (hν : 0 < ν) (hH : 0 ≤ H)
    (x A T : ℝ → ℝ) (hx : ContinuousOn x (Icc 0 H))
    (hA : ContinuousOn A (Icc 0 H)) (hA0 : A 0 = 0)
    (hT : IntervalIntegrable T volume 0 H)
    (heq : ∀ a t, 0 ≤ a → a ≤ t → t ≤ H →
      x t - x a = (∫ s in a..t, ν * (T s - x s)) + (A t - A a)) :
    x H = expConv ν (x 0) (fun s ↦ T s - A s) H + A H := by
  have hAi : IntervalIntegrable A volume 0 H := hA.intervalIntegrable_of_Icc hH
  obtain ⟨hmac, hme⟩ := expConv_integral hH (hT.sub hAi)
  let m := expConv ν (x 0) (fun s ↦ T s - A s)
  have hmc : ContinuousOn m (Icc 0 H) := by
    simpa only [uIcc_of_le hH] using hmac.continuousOn
  let w := fun s ↦ x s - A s - m s
  have hw : ContinuousOn w (Icc 0 H) := (hx.sub hA).sub hmc
  have hw0 : w 0 = 0 := by simp [w, m, expConv_zero, hA0]
  have hinc (a : ℝ) (ha : a ∈ Icc 0 H) :
      w H - w a = ∫ s in a..H, -ν * w s := by
    have hs : Icc a H ⊆ Icc 0 H := Icc_subset_Icc ha.1 le_rfl
    have hTi : IntervalIntegrable T volume a H := hT.mono_set (by
      rw [uIcc_of_le hH, uIcc_of_le ha.2]
      exact hs)
    have hi1 := (hTi.sub ((hx.mono hs).intervalIntegrable_of_Icc ha.2)).const_mul ν
    have hi2 := ((hTi.sub ((hA.mono hs).intervalIntegrable_of_Icc ha.2)).sub
      ((hmc.mono hs).intervalIntegrable_of_Icc ha.2)).const_mul ν
    have hsub := intervalIntegral.integral_sub hi1 hi2
    have he := heq a H ha.1 ha.2 le_rfl
    have hm := hme a H ha.1 ha.2 le_rfl
    have hid : (fun s ↦ ν * (T s - x s) - ν * (T s - A s - m s)) =
        fun s ↦ -ν * w s := by funext s; dsimp [w]; ring
    rw [hid] at hsub
    dsimp only [w]
    linarith
  have hdi : IntervalIntegrable (fun s ↦ -ν * w s) volume 0 H :=
    (hw.const_mul (-ν)).intervalIntegrable_of_Icc hH
  have hup : w H ≤ 0 := by
    have hh := barrier_upper_le (b := 0) hH w (fun s ↦ -ν * w s) (fun _ ↦ 0) (fun _ ↦ 0)
      hw hdi intervalIntegrable_const (fun _ _ ↦ le_rfl) (fun _ _ ↦ by simp)
      (fun a ha _ ↦ by simpa using (hinc a ha).le)
      (fun s _ hs ↦ by nlinarith) hw0.le
    simpa using hh
  have hlo : -w H ≤ 0 := by
    have hh := barrier_upper_le (b := 0) hH (fun s ↦ -w s) (fun s ↦ -(-ν * w s))
      (fun _ ↦ 0) (fun _ ↦ 0) hw.neg hdi.neg intervalIntegrable_const
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ by simp)
      (fun a ha _ ↦ by rw [intervalIntegral.integral_neg]; linarith [hinc a ha])
      (fun s _ hs ↦ by nlinarith) (by rw [hw0]; norm_num)
    simpa using hh
  dsimp [w] at hup hlo
  linarith

/-- The same identity from the original zero-origin integral equation. -/
theorem damped_history_from_origin {ν H : ℝ} (hν : 0 < ν) (hH : 0 ≤ H)
    (x A T : ℝ → ℝ) (hx : ContinuousOn x (Icc 0 H))
    (hA : ContinuousOn A (Icc 0 H)) (hA0 : A 0 = 0)
    (hT : IntervalIntegrable T volume 0 H)
    (heq : ∀ t ∈ Icc 0 H, x t = x 0 + (∫ s in (0 : ℝ)..t, ν * (T s - x s)) + A t) :
    x H = expConv ν (x 0) (fun s ↦ T s - A s) H + A H := by
  apply damped_history hν hH x A T hx hA hA0 hT
  intro a t ha hat ht
  have hi := (hT.sub (hx.intervalIntegrable_of_Icc hH)).const_mul ν
  have h0a := hi.mono_set (by
    rw [uIcc_of_le ha, uIcc_of_le hH]
    exact Icc_subset_Icc le_rfl (hat.trans ht))
  have hat' := hi.mono_set (by
    rw [uIcc_of_le hat, uIcc_of_le hH]
    exact Icc_subset_Icc ha ht)
  have hs := intervalIntegral.integral_add_adjacent_intervals h0a hat'
  rw [heq t ⟨ha.trans hat,ht⟩, heq a ⟨ha,hat.trans ht⟩]
  linarith

end
end MindFormal
