import MindFormal.Example.A695LearningValue.NeutralTaylorTraces

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Neutral
noncomputable section
open Set MeasureTheory ValueWitnesses.NeutralFocus Asymptotics
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

theorem contrastDrift_initial_remainder (eps : ℝ) {t : ℝ}
    (ht : t ∈ Icc 0 (1 / 10)) :
    |contrastDrift eps 0 1 0 t-(1 / 16000)*t^2| ≤ t^3 := by
  have hgap := creditGap_initial_remainder eps ht
  have hd := surprise_window eps 0 0 (by norm_num) ⟨ht.1,by linarith [ht.2]⟩
  have hde := (residual_error eps 0 0 (by norm_num) ht.1).trans
    (mul_le_mul_of_nonneg_left (value_small eps 0 0 (by norm_num) ht) (by norm_num))
  have hda : |residual eps 0 0 t| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  have hp1 := mul_le_mul hgap hda (abs_nonneg _)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 14) (pow_nonneg ht.1 3))
  have hp2 := mul_le_mul_of_nonneg_left hde (by positivity : 0 ≤ (5/8:ℝ)*t^2)
  have hh := abs_add_le
    ((creditGap eps 0 1 0 t-(5/8)*t^2)*residual eps 0 0 t)
    ((5/8)*t^2*(residual eps 0 0 t-1))
  simp only [abs_mul,abs_sq,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 5/8)] at hh
  have heq : contrastDrift eps 0 1 0 t-(1/16000)*t^2 =
      (1/10000)*((creditGap eps 0 1 0 t-(5/8)*t^2)*residual eps 0 0 t+
        (5/8)*t^2*(residual eps 0 0 t-1)) := by
    rw [contrastDrift_eq]
    ring
  rw [heq,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/10000)]
  nlinarith [pow_nonneg ht.1 3]

theorem contrast_initial_remainder (eps : ℝ) {t : ℝ}
    (ht : t ∈ Icc 0 (1 / 10)) :
    |contrast eps 0 1 0 t-(1 / 48000)*t^3| ≤ (1 / 4)*t^4 := by
  have hc := contrastDrift_continuous eps 0 1 0
  have hg : Continuous (fun s : ℝ ↦ (1/16000)*s^2) := by fun_prop
  have hh := integral_power_error (contrastDrift eps 0 1 0)
    (fun s ↦ (1/16000)*s^2) 3 1 ht.1 (hc.intervalIntegrable 0 t)
    (hg.intervalIntegrable 0 t) (by
      intro s hs
      simpa only [one_mul] using contrastDrift_initial_remainder eps ⟨hs.1,hs.2.trans ht.2⟩)
  rw [← contrast_integral eps 0 1 0 ht.1,intervalIntegral.integral_const_mul,integral_pow] at hh
  norm_num only [Nat.cast_ofNat,zero_pow,sub_zero,one_mul] at hh
  convert hh using 2 <;> ring

/-- The complete native reference has the coefficient 5 eta / 24, where
eta is 1/10000. The bound is one-sided at the physical time origin. -/
theorem contrast_neutral_expansion (eps : ℝ) :
    (fun t ↦ contrast eps 0 1 0 t-(1 / 48000)*t^3) =O[𝓝[≥] (0:ℝ)] (fun t ↦ t^4) :=
  isBigO_power_of_bound _ 4 (1/4) (1/10) (by norm_num)
    (fun _ ht ↦ contrast_initial_remainder eps ht)

end
end MindFormal.A695LearningValue.Neutral
