import MindFormal.Chapters.Ch20.OmissionTests.L84.CommonTargets

set_option linter.style.header false

/-! Integrated activity during the common rest. The instruction's
finite peak is charged only until its decay time; all six quiet tails
retain their original additive innovation allowance. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

theorem common_activity_integrals (G : PhysicalGlobalData 6 1 Unit Unit)
    {t b : ℝ} (ht3 : 3 ≤ t) (ht4 : t ≤ 4) (hb : 0 ≤ b)
    (hx : ∀ u ∈ Icc (3 : ℝ) t, ∀ i, G.x u i ≤ 2)
    (hnoise : ∀ u ∈ Icc (0 : ℝ) t, ∀ i,
      |G.driver u.toNNReal (.inr (.inl i))| ≤ b)
    (hquiet : ∀ u ∈ Icc (3 : ℝ) t, ∀ i : Fin 6, i ≠ 4 → G.target i u = 0)
    (hq4 : ∀ u ∈ Icc (3 + instructionTail) t, G.target 4 u = 0) :
    ∀ i, (∫ u in (3 : ℝ)..t, G.x u i) ≤
      2*instructionTail+2/G.data.activity.ν+4*b := by
  have hS : 0 ≤ instructionTail := by norm_num [instructionTail]
  have hn : 0 ≤ 2/G.data.activity.ν := div_nonneg (by norm_num) G.data.activity.ν_pos.le
  intro i
  by_cases hi : i = 4
  · subst i
    by_cases hpre : t ≤ 3 + instructionTail
    · have hI : (∫ u in (3 : ℝ)..t, G.x u 4) ≤ 2*(t-3) := by
        calc
          _ ≤ ∫ _u in (3 : ℝ)..t, (2 : ℝ) := intervalIntegral.integral_mono_on ht3
            (activity_interval_integrable G 4 3 t) intervalIntegrable_const
            (fun u hu ↦ hx u hu 4)
          _ = _ := by simp [mul_comm]
      nlinarith
    · have hSt : 3 + instructionTail ≤ t := le_of_not_ge hpre
      have hI : (∫ u in (3 : ℝ)..(3 + instructionTail), G.x u 4) ≤ 2*instructionTail := by
        calc
          _ ≤ ∫ _u in (3 : ℝ)..(3 + instructionTail), (2 : ℝ) :=
            intervalIntegral.integral_mono_on (by linarith)
              (activity_interval_integrable G 4 3 (3 + instructionTail)) intervalIntegrable_const
              (fun u hu ↦ hx u ⟨hu.1,hu.2.trans hSt⟩ 4)
          _ = _ := by simp [mul_comm]
      have htail := quiet_activity_integral_coarse G 4 (by linarith : 0 ≤ 3 + instructionTail)
        hSt (by norm_num) (hx (3 + instructionTail) ⟨by linarith,hSt⟩ 4)
        (fun u hu ↦ hnoise u hu 4) hq4
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (activity_interval_integrable G 4 3 (3 + instructionTail))
        (activity_interval_integrable G 4 (3 + instructionTail) t)
      have hbn := mul_le_mul_of_nonneg_left (show t-(3 + instructionTail) ≤ 1 by linarith)
        (by positivity : 0 ≤ 4*b)
      linarith
  · have hI := quiet_activity_integral_coarse G i (by norm_num) ht3 (by norm_num)
      (hx 3 ⟨le_rfl,ht3⟩ i) (fun u hu ↦ hnoise u hu i)
      (fun u hu ↦ hquiet u hu i hi)
    have hbn := mul_le_mul_of_nonneg_left (show t-3 ≤ 1 by linarith)
      (by positivity : 0 ≤ 4*b)
    linarith

end
end MindFormal.OmissionTests.L84
