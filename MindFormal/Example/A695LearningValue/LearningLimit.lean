import MindFormal.Example.A695LearningValue.LearningSpacingNative
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option linter.style.header false

namespace MindFormal.A695LearningValue.LearningLeading
noncomputable section
open Set MeasureTheory Filter Topology A595Carried.Omission LearningKernels

theorem tail_bound_tendsto :
    Tendsto (fun d : ℝ ↦ (d+2)*Real.exp (-2*d)) atTop (𝓝 0) := by
  have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 : ℝ) 2 (by norm_num)
  have h0 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (0 : ℝ) 2 (by norm_num)
  simp only [Real.rpow_one] at h1
  simp only [Real.rpow_zero,one_mul] at h0
  simpa only [mul_zero,add_zero,add_mul] using h1.add (h0.const_mul 2)

/-- The evaluated coefficient is the limit of the integral over every
finite presentation, gap and blank. No infinite native noise corridor is
used to identify the coefficient. -/
theorem paired_coefficient_tendsto (P : Parameters) {p gap : ℝ}
    (hp : 0 ≤ p) (hg : 0 ≤ gap) (i j : Fin 2) :
    Tendsto (fun d : ℝ ↦ coefficient P (pairedDisplay p gap) i j (2*p+gap+d))
      atTop (𝓝 (twoCoefficient P.β p gap)) := by
  have ha : 0 ≤ 2*p+gap := by positivity
  have hb : ∀ᶠ d : ℝ in atTop,
      ‖coefficient P (pairedDisplay p gap) i j (2*p+gap+d)-twoCoefficient P.β p gap‖ ≤
        (d+2)*Real.exp (-2*d) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with d hd
    have hu : ∀ s ∈ Ioo (2*p+gap) (2*p+gap+d),(pairedDisplay p gap).input s=0 :=
      fun _ hs ↦ paired_blank hg hp hs.1
    have hc := fullCoefficient_blank P (pairedDisplay p gap) ha hd hu i j
    rw [paired_coefficient P hp hg i j] at hc
    have hh := full_tail_bound P (pairedDisplay p gap) ha hd hu i j
    rw [hc,abs_sub_comm] at hh
    simpa only [Real.norm_eq_abs] using hh
  exact tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' hb tail_bound_tendsto)

end
end MindFormal.A695LearningValue.LearningLeading
