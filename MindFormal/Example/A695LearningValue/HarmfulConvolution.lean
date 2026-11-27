import MindFormal.Example.A695LearningValue.HarmfulTargets

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Harmful
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem target_integrable (eps : ℝ) (ρ : SmallPause) (i : Fin 3)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (target eps ρ i) volume s t := by
  have hh := (x_drift_integrable eps ρ i hs hst).add
    ((x_continuous eps ρ i).intervalIntegrable s t)
  convert hh using 1
  ext z
  ring

theorem x_shift (eps : ℝ) (ρ : SmallPause) (i : Fin 3)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    x eps ρ i t = Real.exp (-(t-s)) * x eps ρ i s +
      ∫ u in s..t,Real.exp (-(t-u)) * target eps ρ i u := by
  let H : ℝ≥0 := ⟨t,hs.trans hst⟩
  have hh := learningReference_activity_shift (ref eps ρ H) i hs hst le_rfl
  rw [ResponsivePerturbation.reference_state _ rfl H t ⟨hs.trans hst,le_rfl⟩,
    ResponsivePerturbation.reference_state _ rfl H s ⟨hs,hst⟩,data_nu] at hh
  have he : (∫ u in s..t,Real.exp (-(t-u)) * (ref eps ρ H).target i u) =
      ∫ u in s..t,Real.exp (-(t-u)) * target eps ρ i u := by
    apply intervalIntegral.integral_congr_Ioo_of_le hst
    intro u hu
    dsimp only
    rw [ref_target eps ρ H i ⟨hs.trans hu.1.le,hu.2.le⟩]
  norm_num only [one_mul,neg_one_mul] at hh
  rw [he] at hh
  exact hh

theorem second_first_end (eps : ℝ) (ρ : SmallPause) :
    x eps ρ 1 (ρ : ℝ) = trough ρ := by
  rw [x_shift eps ρ 1 le_rfl ρ.property.1.le]
  have hi : (∫ u in (0 : ℝ)..(ρ : ℝ),
      Real.exp (-((ρ : ℝ)-u)) * target eps ρ 1 u) = 0 := by
    calc
      _ = ∫ _u in (0 : ℝ)..(ρ : ℝ),(0 : ℝ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le ρ.property.1.le
        intro u hu
        dsimp only
        rw [second_off_first eps ρ hu.1.le hu.2,mul_zero]
      _ = 0 := intervalIntegral.integral_zero
  rw [hi,add_zero,initial_x]
  norm_num only [sub_zero,startActivity,show (1 : Fin 3) ≠ 2 by decide,ite_false]
  unfold itemStart
  rw [← mul_assoc,← Real.exp_add]
  simp

theorem second_last_decay (eps : ℝ) (ρ : SmallPause) {t : ℝ}
    (ht : 2 * (ρ : ℝ) ≤ t) (ht3 : t ≤ 3 * (ρ : ℝ)) :
    x eps ρ 1 t = Real.exp (-(t-2*(ρ : ℝ))) * x eps ρ 1 (2*(ρ : ℝ)) := by
  rw [x_shift eps ρ 1 (by linarith [ρ.property.1]) ht]
  have hi : (∫ u in (2*(ρ : ℝ))..t,Real.exp (-(t-u)) * target eps ρ 1 u) = 0 := by
    calc
      _ = ∫ _u in (2*(ρ : ℝ))..t,(0 : ℝ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le ht
        intro u hu
        dsimp only
        rw [second_off_last eps ρ hu.1.le (hu.2.trans_le ht3),mul_zero]
      _ = 0 := intervalIntegral.integral_zero
  rw [hi,add_zero]

def chi : ℝ := 46111/4000000

theorem second_endpoint_identity (eps : ℝ) (ρ : SmallPause) :
    x eps ρ 1 (3*(ρ : ℝ)) - trough ρ =
      ∫ u in (ρ : ℝ)..(2*(ρ : ℝ)),
        Real.exp (-(3*(ρ : ℝ)-u)) * (target eps ρ 1 u-3/20) := by
  have hρ := ρ.property.1.le
  have hmid := x_shift eps ρ 1 hρ (show (ρ : ℝ) ≤ 2*(ρ : ℝ) by linarith)
  rw [second_first_end] at hmid
  have hlast := second_last_decay eps ρ (t := 3*(ρ : ℝ)) (by linarith) le_rfl
  rw [hlast,hmid]
  have htgt := target_integrable eps ρ 1 hρ (show (ρ : ℝ) ≤ 2*(ρ : ℝ) by linarith)
  have hexp : Continuous (fun u : ℝ ↦ Real.exp (-(3*(ρ : ℝ)-u))) := by fun_prop
  rw [show -(3*(ρ : ℝ)-2*(ρ : ℝ)) = -(ρ : ℝ) by ring,
    show -(2*(ρ : ℝ)-(ρ : ℝ)) = -(ρ : ℝ) by ring]
  have hconv : Real.exp (-(ρ : ℝ)) *
      (∫ u in (ρ : ℝ)..(2*(ρ : ℝ)),Real.exp (-(2*(ρ : ℝ)-u)) * target eps ρ 1 u) =
      ∫ u in (ρ : ℝ)..(2*(ρ : ℝ)),Real.exp (-(3*(ρ : ℝ)-u)) * target eps ρ 1 u := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only
    rw [← mul_assoc,← Real.exp_add]
    congr 2
    ring
  have hbase : Real.exp (-(ρ : ℝ)) ^ 2 * trough ρ - trough ρ =
      -(3/20) * Real.exp (-(ρ : ℝ)) * (1-Real.exp (-(ρ : ℝ))) := by
    unfold trough
    rw [Real.exp_neg]
    have hp : Real.exp (ρ : ℝ) + 1 ≠ 0 := by linarith [Real.exp_pos (ρ : ℝ)]
    field_simp [hp,ne_of_gt (Real.exp_pos (ρ : ℝ))]
    ring
  have hconst := exp_decay_integral 1 (ρ : ℝ) (2*(ρ : ℝ))
  norm_num only [one_mul,neg_one_mul] at hconst
  rw [show -(2*(ρ : ℝ)-(ρ : ℝ)) = -(ρ : ℝ) by ring] at hconst
  have hconst3 : (∫ u in (ρ : ℝ)..(2*(ρ : ℝ)),Real.exp (-(3*(ρ : ℝ)-u))) =
      Real.exp (-(ρ : ℝ)) * (1-Real.exp (-(ρ : ℝ))) := by
    rw [← hconst,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only
    rw [← Real.exp_add]
    congr 1
    ring
  have hsplit : (∫ u in (ρ : ℝ)..(2*(ρ : ℝ)),
      Real.exp (-(3*(ρ : ℝ)-u)) * (target eps ρ 1 u-3/20)) =
      (∫ u in (ρ : ℝ)..(2*(ρ : ℝ)),Real.exp (-(3*(ρ : ℝ)-u)) * target eps ρ 1 u) -
        (3/20) * Real.exp (-(ρ : ℝ)) * (1-Real.exp (-(ρ : ℝ))) := by
    have hc : IntervalIntegrable (fun u : ℝ ↦ Real.exp (-(3*(ρ : ℝ)-u)) * (3/20 : ℝ))
        volume (ρ : ℝ) (2*(ρ : ℝ)) := (hexp.mul continuous_const).intervalIntegrable _ _
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub (htgt.continuousOn_mul hexp.continuousOn) hc,
      intervalIntegral.integral_mul_const,hconst3]
    ring
  rw [hsplit]
  linear_combination hconv + hbase

end
end MindFormal.A695LearningValue.Harmful
