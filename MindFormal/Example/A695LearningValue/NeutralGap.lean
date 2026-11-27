import MindFormal.Example.A695LearningValue.NeutralValueBounds
import MindFormal.Run.ResponsivePerturbation.NativePrefix

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Neutral
noncomputable section
open Set MeasureTheory ValueWitnesses.NeutralFocus
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

theorem first_focus (eps : ℝ) (winner : Fin 2) (a : ℝ≥0)
    (hzero : a = 0 → winner = 0) (H : ℝ≥0) :
    (((R eps winner a).native H true).search 0).event = some (0,winner) := by
  by_cases ha : 0 < a
  · exact reference_first_focus eps winner a ha H
  · have ha0 : a = 0 := le_antisymm (not_lt.mp ha) bot_le
    have hw := hzero ha0
    subst a
    subst winner
    exact reference_neutral_focus eps H

theorem first_pulse (eps : ℝ) (winner : Fin 2) (a : ℝ≥0)
    (hzero : a = 0 → winner = 0) {t : ℝ} (ht : 0 ≤ t) (ht3 : t < 3) (i : Fin 2) :
    (R eps winner a).pulse t i = if i = winner then 1 else 0 := by
  apply ResponsivePerturbation.first_focus_pulse (R eps winner a) 3 winner
    (first_focus eps winner a hzero 3) t ⟨ht,ht3.le⟩
  exact ht3

theorem charge_raw (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin 2) :
    charge eps winner a i t = sensory eps winner a i t+incoming eps winner a i t := by
  have hd := sensory_bounds eps winner a i ht
  have hw := abs_le.mp (incoming_bound eps winner a ha ht
    (w_global eps winner a ha ht) i)
  rw [charge_eq,max_eq_left (by linarith)]

theorem target_unclipped (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin 2) :
    target eps winner a i t = charge eps winner a i t/
      (100+∑ j,charge eps winner a j t)-1/10 := by
  have h0 := charge_bounds eps winner a ha ht (w_global eps winner a ha ht) 0
  have h1 := charge_bounds eps winner a ha ht (w_global eps winner a ha ht) 1
  have hi := charge_bounds eps winner a ha ht (w_global eps winner a ha ht) i
  have hp : 0 < (100:ℝ)+∑ j,charge eps winner a j t := by
    rw [Fin.sum_univ_two]
    linarith
  have hpool : (100:ℝ)+∑ j,charge eps winner a j t ≤ 510 := by
    rw [Fin.sum_univ_two]
    linarith
  have hr : (1/10:ℝ) ≤ charge eps winner a i t/(100+∑ j,charge eps winner a j t) := by
    rw [le_div_iff₀ hp]
    nlinarith
  exact max_eq_left (sub_nonneg.mpr hr)

theorem target_gap (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    (hzero : a = 0 → winner = 0) (other : Fin 2) (hne : other ≠ winner)
    {t : ℝ} (ht : 0 ≤ t) (ht3 : t < 3) :
    91/510 ≤ target eps winner a winner t-target eps winner a other t := by
  have hq0 := first_pulse eps winner a hzero ht ht3 winner
  have hq1 := first_pulse eps winner a hzero ht ht3 other
  rw [ite_eq_left rfl] at hq0
  rw [ite_eq_right hne] at hq1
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

end
end MindFormal.A695LearningValue.Neutral
