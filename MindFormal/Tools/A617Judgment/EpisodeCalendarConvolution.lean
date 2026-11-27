import MindFormal.Tools.A617Judgment.EpisodeConvolutionCalendar
set_option linter.style.header false

/-! Piecewise physical forcing has an ordinary continuous exponential
filter even when the forcing jumps. The switch never resets that filter. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Set MeasureTheory

theorem intervalIntegrable_time_ite {f g : ℝ → ℝ} {a b c : ℝ}
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun t ↦ if t ≤ c then f t else g t) volume a b := by
  apply intervalIntegrable_iff.mpr
  change Integrable (fun t ↦ if t ≤ c then f t else g t) (volume.restrict (uIoc a b))
  have hi := Integrable.piecewise (s := Iic c)
    (μ := volume.restrict (uIoc a b)) measurableSet_Iic
      hf.def'.integrableOn hg.def'.integrableOn
  convert hi using 1
  funext t
  by_cases ht : t ≤ c <;> simp [Set.piecewise,ht]

theorem convolution_continuous_calendar (ν x : ℝ) {f : ℝ → ℝ}
    (hf : ∀ a b, IntervalIntegrable f volume a b) : Continuous (expConv ν x f) := by
  have hi : Continuous fun t ↦ ∫ r in (0:ℝ)..t, Real.exp (ν*r)*f r :=
    intervalIntegral.continuous_primitive
      (fun a b ↦ (hf a b).continuousOn_mul (by fun_prop)) 0
  unfold expConv
  fun_prop

theorem expConv_initial_split (ν x t : ℝ) (f : ℝ → ℝ) :
    expConv ν x f t = Real.exp (-ν*t)*x+expConv ν 0 f t := by
  unfold expConv
  ring

theorem expConv_const {ν : ℝ} (hν : 0 < ν) (x c t : ℝ) :
    expConv ν x (fun _ ↦ c) t = Real.exp (-ν*t)*x+c*firstTail ν t := by
  rw [expConv_eq,intervalIntegral.integral_mul_const,← mul_assoc,expKernel_integral hν t]
  unfold firstTail
  ring

theorem expConv_congr_on (ν x : ℝ) {t : ℝ} (ht : 0 ≤ t) {f g : ℝ → ℝ}
    (he : ∀ s ∈ Icc 0 t, f s = g s) : expConv ν x f t=expConv ν x g t := by
  unfold expConv
  congr 2
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht] at hs
  change Real.exp (ν*s)*f s=Real.exp (ν*s)*g s
  rw [he s hs]

theorem expConv_congr_on_Ioc (ν x : ℝ) {t : ℝ} (ht : 0 ≤ t) {f g : ℝ → ℝ}
    (he : ∀ s ∈ Ioc 0 t, f s = g s) : expConv ν x f t=expConv ν x g t := by
  unfold expConv
  congr 2
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards [show ∀ᵐ s : ℝ ∂volume, s ≠ 0 by simp [ae_iff]] with s hs hst
  rw [uIoc_of_le ht] at hst
  rw [he s hst]

end
end MindFormal.A617Judgment.Episodes
