import MindFormal.Example.A695LearningValue.NeutralActivityTaylor

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Neutral
noncomputable section
open Set MeasureTheory ValueWitnesses.NeutralFocus Asymptotics
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

theorem contrastDrift_start_remainder (eps : ℝ) (winner other : Fin 2) (a : ℝ≥0)
    (ha : (a : ℝ) ≤ 1 / 1000) (hne : other ≠ winner)
    {t : ℝ} (ht : t ∈ Icc 0 (1 / 10)) :
    |contrastDrift eps winner other a t-(a : ℝ)/2000*t| ≤ t^2 := by
  have ha1 : (a : ℝ) ≤ 1 := by linarith
  have hgap := creditGap_start_remainder eps winner other a ha hne ht
  have hd := surprise_window eps winner a ha1 ⟨ht.1,by linarith [ht.2]⟩
  have hde := (residual_error eps winner a ha1 ht.1).trans
    (mul_le_mul_of_nonneg_left (value_small eps winner a ha1 ht) (by norm_num))
  have hda : |residual eps winner a t| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hp1 := mul_le_mul hgap hda (abs_nonneg _)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 22) (sq_nonneg t))
  have hat : 0 ≤ 5*(a : ℝ)*t :=
    mul_nonneg (mul_nonneg (by norm_num) a.coe_nonneg) ht.1
  have hp2 := mul_le_mul_of_nonneg_left hde hat
  have hh := abs_add_le
    ((creditGap eps winner other a t-5*(a : ℝ)*t)*residual eps winner a t)
    (5*(a : ℝ)*t*(residual eps winner a t-1))
  rw [abs_mul,abs_mul,abs_of_nonneg hat] at hh
  have heq : contrastDrift eps winner other a t-(a : ℝ)/2000*t =
      (1/10000)*((creditGap eps winner other a t-5*(a : ℝ)*t)*residual eps winner a t+
        5*(a : ℝ)*t*(residual eps winner a t-1)) := by
    rw [contrastDrift_eq]
    ring
  rw [heq,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/10000)]
  have ha2 := mul_le_mul_of_nonneg_right ha (sq_nonneg t)
  nlinarith [sq_nonneg t]

theorem contrast_start_remainder (eps : ℝ) (winner other : Fin 2) (a : ℝ≥0)
    (ha : (a : ℝ) ≤ 1 / 1000) (hne : other ≠ winner)
    {t : ℝ} (ht : t ∈ Icc 0 (1 / 10)) :
    |contrast eps winner other a t-(a : ℝ)/4000*t^2| ≤ (1/3)*t^3 := by
  have hc := contrastDrift_continuous eps winner other a
  have hg : Continuous (fun s : ℝ ↦ (a : ℝ)/2000*s) := by fun_prop
  have hh := integral_power_error (contrastDrift eps winner other a)
    (fun s ↦ (a : ℝ)/2000*s) 2 1 ht.1 (hc.intervalIntegrable 0 t)
    (hg.intervalIntegrable 0 t) (by
      intro s hs
      simpa only [one_mul] using contrastDrift_start_remainder eps winner other a ha hne
        ⟨hs.1,hs.2.trans ht.2⟩)
  rw [← contrast_integral eps winner other a ht.1,
    intervalIntegral.integral_const_mul,integral_id] at hh
  norm_num only [Nat.cast_ofNat,zero_pow,sub_zero,one_mul] at hh
  convert hh using 2 <;> ring

/-- The native activity preparation gives coefficient 5 eta a / 2. -/
theorem contrast_start_expansion (eps : ℝ) (winner other : Fin 2) (a : ℝ≥0)
    (ha : (a : ℝ) ≤ 1 / 1000) (hne : other ≠ winner) :
    (fun t ↦ contrast eps winner other a t-(a : ℝ)/4000*t^2) =O[𝓝[≥] (0:ℝ)]
      (fun t ↦ t^3) :=
  isBigO_power_of_bound _ 3 (1/3) (1/10) (by norm_num)
    (fun _ ht ↦ contrast_start_remainder eps winner other a ha hne ht)

end
end MindFormal.A695LearningValue.Neutral
