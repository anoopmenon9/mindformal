import MindFormal.Example.A695LearningValue.NeutralGapDynamics
import MindFormal.Run.A695LearningValue.ControlledRecords

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Neutral
noncomputable section
open Set MeasureTheory ValueWitnesses.NeutralFocus
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

theorem target_gap_mode (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    (other : Fin 2) {t : ℝ} (ht : 0 ≤ t)
    (hq0 : (R eps winner a).pulse t winner = 1)
    (hq1 : (R eps winner a).pulse t other = 0) :
    91 / 510 ≤ target eps winner a winner t-target eps winner a other t := by
  have hsw : 200 ≤ sensory eps winner a winner t := by
    unfold sensory
    rw [hq0]
    have hh := (Saturation.ratio_bounds
      (abs_nonneg (mindValue ((R eps winner a).state t) winner 0 ()))).1
    change 0 ≤ Saturation.magnitude (mindValue ((R eps winner a).state t) winner 0 ()) at hh
    norm_num [drive]
    linarith
  have hso : sensory eps winner a other t ≤ 101 := by
    unfold sensory
    rw [hq1]
    have hh := (Saturation.ratio_bounds
      (abs_nonneg (mindValue ((R eps winner a).state t) other 0 ()))).2.le
    change Saturation.magnitude (mindValue ((R eps winner a).state t) other 0 ()) ≤ 1 at hh
    norm_num [drive]
    linarith
  have hwi := abs_le.mp (incoming_bound eps winner a ha ht
    (w_global eps winner a ha ht) winner)
  have hwo := abs_le.mp (incoming_bound eps winner a ha ht
    (w_global eps winner a ha ht) other)
  have hdiff : 91 ≤ charge eps winner a winner t-charge eps winner a other t := by
    rw [charge_raw eps winner a ha ht winner,charge_raw eps winner a ha ht other]
    linarith
  have h0 := charge_bounds eps winner a ha ht (w_global eps winner a ha ht) 0
  have h1 := charge_bounds eps winner a ha ht (w_global eps winner a ha ht) 1
  have hp : 0 < (100:ℝ)+∑ j,charge eps winner a j t := by
    rw [Fin.sum_univ_two]
    linarith
  have hpool : (100:ℝ)+∑ j,charge eps winner a j t ≤ 510 := by
    rw [Fin.sum_univ_two]
    linarith
  rw [target_unclipped eps winner a ha ht winner,target_unclipped eps winner a ha ht other]
  have he : charge eps winner a winner t/(100+∑ j,charge eps winner a j t)-1/10-
      (charge eps winner a other t/(100+∑ j,charge eps winner a j t)-1/10) =
      (charge eps winner a winner t-charge eps winner a other t)/
        (100+∑ j,charge eps winner a j t) := by ring
  rw [he,le_div_iff₀ hp]
  nlinarith


theorem x_pair_lower_on (eps : ℝ) (winner : Fin 2) (a : ℝ≥0)
    (other : Fin 2) (hne : other ≠ winner) {t : ℝ} (ht : 0 ≤ t)
    (hgap : ∀ s ∈ Ioo 0 t, 91 / 510 ≤ target eps winner a winner s - target eps winner a other s) :
    (a : ℝ)*Real.exp (-t)+(91 / 510)*(1-Real.exp (-t)) ≤
      x eps winner a winner t-x eps winner a other t := by
  have hc : Continuous (fun s : ℝ ↦ Real.exp (-(t-s))) := by fun_prop
  have hi0 := (target_integrable eps winner a winner ht).continuousOn_mul hc.continuousOn
  have hi1 := (target_integrable eps winner a other ht).continuousOn_mul hc.continuousOn
  have hir : IntervalIntegrable (fun s ↦ Real.exp (-(t-s))*
      (target eps winner a winner s - target eps winner a other s)) volume 0 t := by
    convert hi0.sub hi1 using 1
    ext s
    ring
  have him := intervalIntegral.integral_mono_on_of_le_Ioo ht
    ((hc.mul continuous_const).intervalIntegrable 0 t) hir (by
      intro s hs
      exact mul_le_mul_of_nonneg_left
        (hgap s hs)
        (Real.exp_pos _).le)
  have he := exp_decay_integral 1 0 t
  norm_num only [one_mul,neg_one_mul,sub_zero] at he
  dsimp only [Pi.mul_apply] at him
  rw [intervalIntegral.integral_mul_const,he] at him
  have hsplit : (∫ s in (0:ℝ)..t,Real.exp (-(t-s))*
      (target eps winner a winner s - target eps winner a other s)) =
      (∫ s in (0:ℝ)..t,Real.exp (-(t-s))*target eps winner a winner s)-
        ∫ s in (0:ℝ)..t,Real.exp (-(t-s))*target eps winner a other s := by
    rw [← intervalIntegral.integral_sub hi0 hi1]
    apply intervalIntegral.integral_congr
    intro s _
    ring
  rw [hsplit] at him
  rw [x_convolution eps winner a winner ht,x_convolution eps winner a other ht,
    initial_x,initial_x,ite_eq_left rfl,ite_eq_right hne]
  linarith


theorem guard_eq_x (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (t : ℝ) (i : Fin 2) :
    (R eps winner a).reads.guards true ((R eps winner a).realPath t) i =
      x eps winner a i t := by
  simp [PhysicalNativeReads.guards,physicalReadState,R,nativeReference,mind,data,
    RationalMind.toInstance,RationalMind.readMap,linearRead_apply,x,mindActivity,
    PhysicalGlobalData.state]

theorem score_eq_x (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (t : ℝ) (i : Fin 2) :
    (R eps winner a).reads.scores true ((R eps winner a).realPath t) i =
      x eps winner a i t := by
  simp [PhysicalNativeReads.scores,physicalReadState,R,nativeReference,mind,data,
    RationalMind.toInstance,RationalMind.readMap,linearRead_apply,x,mindActivity,
    PhysicalGlobalData.state]

theorem exp_neg_three_lt : Real.exp (-3) < (1/10 : ℝ) := by
  have he : 10 < Real.exp (3:ℝ) := by
    rw [show (3:ℝ)=1+(1+1) by norm_num,Real.exp_add,Real.exp_add]
    have hh : (5/2:ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    nlinarith [sq_nonneg (Real.exp 1-5/2)]
  rw [Real.exp_neg]
  simpa only [one_div] using
    one_div_lt_one_div_of_lt (by norm_num : (0:ℝ) < 10) he

theorem release_lead (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    (other : Fin 2) (hne : other ≠ winner) (H : ℝ≥0) (m : ℕ) (hm : 1 ≤ m)
    (hmH : (m : ℝ) * 3 ≤ H)
    (hprev : ∀ k < m, (((R eps winner a).native H true).search k).event =
      some ((k : ℝ) * 3, winner)) :
    4/25 < x eps winner a winner ((m : ℝ) * 3)-x eps winner a other ((m : ℝ) * 3) := by
  let S := (R eps winner a).native H true
  have hm3 : 3 ≤ (m : ℝ) * 3 := by
    have hh : (1:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hb := x_pair_lower_on eps winner a other hne
    (show 0 ≤ (m : ℝ) * 3 by positivity) (by
      intro s hs
      have hq (i : Fin 2) : (R eps winner a).pulse s i = if i = winner then 1 else 0 := by
        rw [physicalGlobal_native_focus_field (R eps winner a) H s
          ⟨hs.1.le,hs.2.le.trans hmH⟩]
        have hh := congrFun (native_schedule_held_pulse S winner hprev hs.1.le hs.2) i
        simpa only [heldMode,Option.some.injEq,eq_comm] using hh
      exact target_gap_mode eps winner a ha other hs.1.le
        (by simpa only [ite_true] using hq winner) (by simpa only [ite_false,hne] using hq other))
  have he := (Real.exp_le_exp.mpr (show -((m : ℝ) * 3) ≤ -3 by linarith)).trans_lt exp_neg_three_lt
  have hp := mul_nonneg a.coe_nonneg (Real.exp_pos (-((m : ℝ) * 3))).le
  linarith

end
end MindFormal.A695LearningValue.Neutral
