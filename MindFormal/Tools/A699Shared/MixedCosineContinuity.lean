import MindFormal.Tools.A699Shared.MixedCosineSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set Filter Topology BrownianAbsorption

theorem magnitude_parameter_antitone (j : ℕ) : Antitone (fun a ↦ magnitude a j) := by
  intro a b hab
  unfold magnitude
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Real.exp_le_exp.2
  exact mul_le_mul_of_nonpos_left hab (neg_nonpos.2 (sq_nonneg _))

/-- Uniform summability away from zero time proves joint continuity in
the spectral time and entering position. No interchange of a conditionally
convergent zero-time series is used. -/
theorem continuousOn_mixedCosineSeries {c : ℝ} (hc : 0 < c) :
    ContinuousOn (fun p : ℝ × ℝ ↦ mixedCosineSeries p.1 p.2) {p | c ≤ p.1} := by
  apply continuousOn_const.mul
  apply continuousOn_tsum (u := magnitude c)
  · intro j
    have h : Continuous (fun p : ℝ × ℝ ↦ mixedCosineTerm p.1 p.2 j) := by
      unfold mixedCosineTerm magnitude
      fun_prop
    exact h.continuousOn
  · exact summable_magnitude hc
  · intro j p hp
    exact (mixedCosineTerm_norm_le p.1 p.2 j).trans (magnitude_parameter_antitone j hp)

theorem continuousAt_mixedCosineSeries {a θ : ℝ} (ha : 0 < a) :
    ContinuousAt (fun p : ℝ × ℝ ↦ mixedCosineSeries p.1 p.2) (a, θ) := by
  apply (continuousOn_mixedCosineSeries (show 0 < a / 2 by linarith)).continuousAt
  have h : ∀ᶠ p : ℝ × ℝ in 𝓝 (a, θ), a / 2 < p.1 :=
    continuous_fst.continuousAt.eventually (Ioi_mem_nhds (by linarith))
  exact h.mono (fun _ hp ↦ hp.le)

/-- The printed geometric truncation allowance tends to zero. Thus each
positive-time series has a certified finite truncation at every requested
positive accuracy, for all entering positions at once. -/
theorem mixedCosine_truncation_bound_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun J : ℕ ↦ (4 / Real.pi) * magnitude a J /
      (1 - Real.exp (-8 * a * ((J : ℝ) + 1)))) atTop (𝓝 0) := by
  have hd : 0 < 1 - Real.exp (-8 * a) := by
    exact sub_pos.2 (Real.exp_lt_one_iff.2 (by nlinarith))
  have hl : Tendsto (fun J : ℕ ↦ (4 / Real.pi) * magnitude a J /
      (1 - Real.exp (-8 * a))) atTop (𝓝 0) := by
    simpa using ((summable_magnitude ha).tendsto_atTop_zero.const_mul
      (4 / Real.pi)).div_const (1 - Real.exp (-8 * a))
  apply squeeze_zero _ _ hl
  · intro J
    apply div_nonneg (mul_nonneg (by positivity) (magnitude_pos a J).le)
    apply sub_nonneg.2
    apply Real.exp_le_one_iff.2
    have hJ : 0 ≤ (J : ℝ) := Nat.cast_nonneg J
    nlinarith
  · intro J
    apply div_le_div_of_nonneg_left
      (mul_nonneg (by positivity) (magnitude_pos a J).le) hd
    apply sub_le_sub_left
    apply Real.exp_le_exp.2
    have hJ : 0 ≤ (J : ℝ) := Nat.cast_nonneg J
    nlinarith [mul_nonneg ha.le hJ]

end
end MindFormal.A699Shared
