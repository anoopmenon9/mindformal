import MindFormal.Example.A695LearningValue.LargeNative

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Large
noncomputable section
open Set MeasureTheory ValueWitnesses.NeutralFocus
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

theorem target_integrable (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (i : Fin 2)
    {t : ℝ} (ht : 0 ≤ t) : IntervalIntegrable (target eps winner a i) volume 0 t := by
  let H : ℝ≥0 := ⟨t,ht⟩
  have hh := learningReference_target_integrable (ref eps winner a H) i
  apply hh.congr
  intro s hs
  change s ∈ uIoc 0 t at hs
  rw [uIoc_of_le ht] at hs
  exact ref_target eps winner a H i ⟨hs.1.le,hs.2⟩

theorem x_convolution (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (i : Fin 2)
    {t : ℝ} (ht : 0 ≤ t) :
    x eps winner a i t = Real.exp (-t)*x eps winner a i 0+
      ∫ s in (0:ℝ)..t,Real.exp (-(t-s))*target eps winner a i s := by
  let H : ℝ≥0 := ⟨t,ht⟩
  have hh := learningReference_activity_shift (ref eps winner a H) i le_rfl ht le_rfl
  rw [ResponsivePerturbation.reference_state _ rfl H t ⟨ht,le_rfl⟩,
    ResponsivePerturbation.reference_state _ rfl H 0 ⟨le_rfl,ht⟩,data_nu] at hh
  have he : (∫ s in (0:ℝ)..t,Real.exp (-(t-s))*(ref eps winner a H).target i s) =
      ∫ s in (0:ℝ)..t,Real.exp (-(t-s))*target eps winner a i s := by
    apply intervalIntegral.integral_congr_Ioo_of_le ht
    intro s hs
    dsimp only
    rw [ref_target eps winner a H i ⟨hs.1.le,hs.2.le⟩]
  norm_num only [sub_zero,one_mul,neg_one_mul] at hh
  rw [he] at hh
  exact hh

theorem other_activity_zero (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    (hzero : a = 0 → winner = 0) (other : Fin 2) (hne : other ≠ winner)
    {t : ℝ} (ht : 0 ≤ t) (hlo : t ≤ switchTime) : x eps winner a other t = 0 := by
  rw [x_convolution eps winner a other ht,initial_x,ite_eq_right hne,mul_zero,zero_add]
  calc
    _ = ∫ _s in (0:ℝ)..t,(0:ℝ) := by
      apply intervalIntegral.integral_congr_Ioo_of_le ht
      intro s hs
      dsimp only
      rw [other_target_zero eps winner a ha hzero other hne hs.1.le (hs.2.trans_le hlo),mul_zero]
    _ = 0 := intervalIntegral.integral_zero

theorem other_trace_zero (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    (hzero : a = 0 → winner = 0) (other : Fin 2) (hne : other ≠ winner)
    {t : ℝ} (ht : 0 ≤ t) (hlo : t ≤ switchTime) : r eps winner a other t = 0 := by
  have hu := actual_trace_upper (R eps winner a) other () le_rfl ht
    (initial_r eps winner a other) (X := 0) (by
      intro s hs
      exact (other_activity_zero eps winner a ha hzero other hne hs.1 (hs.2.trans hlo)).le)
  have hl := ((R eps winner a).realPath t).property.2 other ()
  simp only [zero_mul] at hu
  exact le_antisymm hu hl

end
end MindFormal.A695LearningValue.Large
