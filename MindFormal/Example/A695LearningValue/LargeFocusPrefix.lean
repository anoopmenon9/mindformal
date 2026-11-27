import MindFormal.Example.A695LearningValue.LargeSettling
import MindFormal.Run.A695LearningValue.ControlledRecords

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Large
noncomputable section
open Set MeasureTheory ValueWitnesses.NeutralFocus
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

theorem target_gap_mode (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    (hzero : a = 0 → winner = 0) (other : Fin 2) (hne : other ≠ winner)
    {t : ℝ} (ht : 0 ≤ t)
    (hq0 : (R eps winner a).pulse t winner = 1)
    (hq1 : (R eps winner a).pulse t other = 0) :
    91/510 ≤ target eps winner a winner t-target eps winner a other t := by
  have hW := w_global eps winner a ha ht
  have hwi := abs_le.mp (incoming_bound eps winner a ha ht hW winner)
  have hwo := abs_le.mp (incoming_bound eps winner a ha ht hW other)
  have h0 := charge_bounds eps winner a ha ht hW 0
  have h1 := charge_bounds eps winner a ha ht hW 1
  have hp : 0 < (100:ℝ)+∑ j,charge eps winner a j t := by
    rw [Fin.sum_univ_two]
    linarith
  have hpool : (100:ℝ)+∑ j,charge eps winner a j t ≤ 510 := by
    rw [Fin.sum_univ_two]
    linarith
  by_cases hlo : t < switchTime
  · have hu (i : Fin 2) : input t i = 1 := by simp only [input,ite_eq_left hlo]
    have hsw : 101 ≤ sensory eps winner a winner t := by
      unfold sensory
      rw [hu,hq0]
      have hh := (Saturation.ratio_bounds
        (abs_nonneg (mindValue ((R eps winner a).state t) winner 0 ()))).1
      change 0 ≤ Saturation.magnitude (mindValue ((R eps winner a).state t) winner 0 ()) at hh
      norm_num [drive]
      linarith
    have hsup (i : Fin 2) : sensory eps winner a i t ≤ 102 := by
      have hh := (ValueWitnesses.NeutralFocus.drive_bounds (by norm_num : (0:ℝ) ≤ 1)
        (pulse_binary eps winner a i (t := t) ht)
        (mindValue ((R eps winner a).state t) i)).2
      simpa only [sensory,hu,show (1:ℝ)+101=102 by norm_num] using hh
    have hcup (i : Fin 2) : charge eps winner a i t ≤ 106 := by
      rw [charge_eq]
      have hh := abs_le.mp (incoming_bound eps winner a ha ht hW i)
      exact max_le (by linarith [hsup i]) (by norm_num)
    have hc : 97 ≤ charge eps winner a winner t := by
      rw [charge_eq]
      exact (show (97:ℝ) ≤ sensory eps winner a winner t+
        incoming eps winner a winner t by linarith).trans (le_max_left _ _)
    have hb : (100:ℝ)+∑ j,charge eps winner a j t ≤ 312 := by
      rw [Fin.sum_univ_two]
      linarith [hcup 0,hcup 1]
    have hr : (1/10+91/510:ℝ) ≤ charge eps winner a winner t/
        (100+∑ j,charge eps winner a j t) := by
      rw [le_div_iff₀ hp]
      nlinarith
    rw [other_target_zero eps winner a ha hzero other hne ht hlo]
    change 91/510 ≤ max (charge eps winner a winner t/
      (100+∑ j,charge eps winner a j t)-1/10) 0-0
    simp only [sub_zero]
    exact (show (91/510:ℝ) ≤ charge eps winner a winner t/
      (100+∑ j,charge eps winner a j t)-1/10 by linarith).trans (le_max_left _ _)
  · have hhi : switchTime ≤ t := not_lt.mp hlo
    have hu (i : Fin 2) : input t i = 100 := by simp only [input,ite_eq_right hlo]
    have hsw : 200 ≤ sensory eps winner a winner t := by
      unfold sensory
      rw [hu,hq0]
      have hh := (Saturation.ratio_bounds
        (abs_nonneg (mindValue ((R eps winner a).state t) winner 0 ()))).1
      change 0 ≤ Saturation.magnitude (mindValue ((R eps winner a).state t) winner 0 ()) at hh
      norm_num [drive]
      linarith
    have hso : sensory eps winner a other t ≤ 101 := by
      unfold sensory
      rw [hu,hq1]
      have hh := (Saturation.ratio_bounds
        (abs_nonneg (mindValue ((R eps winner a).state t) other 0 ()))).2.le
      change Saturation.magnitude (mindValue ((R eps winner a).state t) other 0 ()) ≤ 1 at hh
      norm_num [drive]
      linarith
    have hraw (i : Fin 2) : charge eps winner a i t =
        sensory eps winner a i t+incoming eps winner a i t := by
      have hb := charge_high eps winner a ha hhi hW i
      rw [charge_eq] at hb ⊢
      exact max_eq_left (by rcases le_max_iff.mp hb with hh | hh <;> linarith)
    have hdiff : 91 ≤ charge eps winner a winner t-charge eps winner a other t := by
      rw [hraw,hraw]
      linarith
    have htar (i : Fin 2) : target eps winner a i t =
        charge eps winner a i t/(100+∑ j,charge eps winner a j t)-1/10 := by
      have hh := target_high eps winner a ha hhi hW i
      change (2/25:ℝ) ≤ max _ 0 at hh
      change max _ 0 = _
      exact max_eq_left (by rcases le_max_iff.mp hh with hh | hh <;> linarith)
    rw [htar,htar]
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
  simp [PhysicalNativeReads.guards,physicalReadState,R,mind,data,
    ValueWitnesses.NeutralFocus.data,
    RationalMind.toInstance,RationalMind.readMap,linearRead_apply,x,mindActivity,
    PhysicalGlobalData.state]

theorem score_eq_x (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (t : ℝ) (i : Fin 2) :
    (R eps winner a).reads.scores true ((R eps winner a).realPath t) i =
      x eps winner a i t := by
  simp [PhysicalNativeReads.scores,physicalReadState,R,mind,data,
    ValueWitnesses.NeutralFocus.data,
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
    (hzero : a = 0 → winner = 0) (other : Fin 2) (hne : other ≠ winner)
    (H : ℝ≥0) (m : ℕ) (hm : 1 ≤ m)
    (hmH : (m : ℝ) * releaseTime ≤ H)
    (hprev : ∀ k < m, (((R eps winner a).native H true).search k).event =
      some ((k : ℝ) * releaseTime, winner)) :
    4/25 < x eps winner a winner ((m : ℝ) * releaseTime)-
      x eps winner a other ((m : ℝ) * releaseTime) := by
  let S := (R eps winner a).native H true
  have hm3 : 3 ≤ (m : ℝ) * releaseTime := by
    have hh : (1:ℝ) ≤ m := by exact_mod_cast hm
    nlinarith [switchTime_ge_two,show releaseTime = switchTime+3 from rfl]
  have hb := x_pair_lower_on eps winner a other hne
    (mul_nonneg (Nat.cast_nonneg m) releaseTime_pos.le) (by
      intro s hs
      have hq (i : Fin 2) : (R eps winner a).pulse s i = if i = winner then 1 else 0 := by
        rw [physicalGlobal_native_focus_field (R eps winner a) H s
          ⟨hs.1.le,hs.2.le.trans hmH⟩]
        have hh := congrFun (native_schedule_held_pulse S winner hprev hs.1.le hs.2) i
        simpa only [heldMode,Option.some.injEq,eq_comm] using hh
      exact target_gap_mode eps winner a ha hzero other hne hs.1.le
        (by simpa only [ite_true] using hq winner) (by simpa only [ite_false,hne] using hq other))
  have he := (Real.exp_le_exp.mpr
    (show -((m : ℝ) * releaseTime) ≤ -3 by linarith)).trans_lt exp_neg_three_lt
  have hp := mul_nonneg a.coe_nonneg (Real.exp_pos (-((m : ℝ) * releaseTime))).le
  linarith

end
end MindFormal.A695LearningValue.Large
