import MindFormal.Example.A695LearningValue.LargeGlobal
import MindFormal.Example.A695LearningValue.NeutralNoiseBase

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Large
noncomputable section
open Set MeasureTheory ValueWitnesses.NeutralFocus
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

theorem first_focus (eps : ℝ) (winner : Fin 2) (a : ℝ≥0)
    (hzero : a = 0 → winner = 0) (H : ℝ≥0) :
    (((R eps winner a).native H true).search 0).event = some (0,winner) :=
  Neutral.first_focus_of_start _ eps winner a rfl rfl hzero H

theorem first_pulse (eps : ℝ) (winner : Fin 2) (a : ℝ≥0)
    (hzero : a = 0 → winner = 0) {t : ℝ} (ht : 0 ≤ t)
    (htρ : t < releaseTime) (i : Fin 2) :
    (R eps winner a).pulse t i = if i = winner then 1 else 0 := by
  let H : ℝ≥0 := ⟨releaseTime,releaseTime_pos.le⟩
  exact ResponsivePerturbation.first_focus_pulse _ H winner
    (first_focus eps winner a hzero H) t ⟨ht,htρ.le⟩ htρ i

theorem winner_target (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    (hzero : a = 0 → winner = 0) {t : ℝ} (ht : 0 ≤ t) :
    2/25 ≤ target eps winner a winner t := by
  by_cases hhigh : switchTime ≤ t
  · exact target_high eps winner a ha hhigh (w_global eps winner a ha ht) winner
  have hl : t < switchTime := not_le.mp hhigh
  have hq := first_pulse eps winner a hzero ht
    (show t < releaseTime by dsimp [releaseTime]; linarith) winner
  rw [ite_eq_left rfl] at hq
  have hu : input t winner = 1 := by simp only [input,ite_eq_left hl]
  have hv := (Saturation.ratio_bounds
    (abs_nonneg (mindValue ((R eps winner a).state t) winner 0 ()))).1
  change 0 ≤ Saturation.magnitude (mindValue ((R eps winner a).state t) winner 0 ()) at hv
  have hd : 101 ≤ sensory eps winner a winner t := by
    dsimp [sensory]
    rw [hq,hu]
    norm_num [drive]
    linarith
  have hw := (abs_le.mp (incoming_bound eps winner a ha ht
    (w_global eps winner a ha ht) winner)).1
  have hc : 96 ≤ charge eps winner a winner t := by
    rw [charge_eq]
    exact (show (96:ℝ) ≤ sensory eps winner a winner t+incoming eps winner a winner t
      by linarith).trans (le_max_left _ _)
  exact target_lower_of_charge eps winner a winner hc
    (fun j ↦ (charge_bounds eps winner a ha ht (w_global eps winner a ha ht) j).2)
    (fun j ↦ (charge_bounds eps winner a ha ht (w_global eps winner a ha ht) j).1)

theorem winner_saturated (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    (hzero : a = 0 → winner = 0) {t : ℝ} (ht : 2 ≤ t) :
    cap (r eps winner a winner t) = 1/10 ∧ capSlope (r eps winner a winner t) = 0 := by
  have hh := (mature_from eps winner a winner (s := 0) le_rfl (by simpa using ht)
    (fun z hz ↦ winner_target eps winner a ha hzero hz.1.le)).2
  refine ⟨cap_plateau hh.le,?_⟩
  unfold capSlope
  exact max_eq_right (by linarith)

theorem saturated (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    {t : ℝ} (ht : switchTime + 2 ≤ t) (i : Fin 2) :
    cap (r eps winner a i t) = 1/10 ∧ capSlope (r eps winner a i t) = 0 := by
  have hh := (mature_activity eps winner a ha ht le_rfl
    (fun s hs k l ↦ w_global eps winner a ha hs.1 k l) i).2
  refine ⟨cap_plateau hh.le,?_⟩
  unfold capSlope
  exact max_eq_right (by linarith)

theorem other_target_zero (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    (hzero : a = 0 → winner = 0) (other : Fin 2) (hne : other ≠ winner)
    {t : ℝ} (ht : 0 ≤ t) (hlo : t < switchTime) : target eps winner a other t = 0 := by
  have hq := first_pulse eps winner a hzero ht
    (show t < releaseTime by dsimp [releaseTime]; linarith) other
  rw [ite_eq_right hne] at hq
  have hu : input t other = 1 := by simp only [input,ite_eq_left hlo]
  have hv := (Saturation.ratio_bounds
    (abs_nonneg (mindValue ((R eps winner a).state t) other 0 ()))).2.le
  change Saturation.magnitude (mindValue ((R eps winner a).state t) other 0 ()) ≤ 1 at hv
  have hd : sensory eps winner a other t ≤ 101/100 := by
    dsimp [sensory]
    rw [hq,hu]
    norm_num [drive]
    linarith
  have hw := (abs_le.mp (incoming_bound eps winner a ha ht
    (w_global eps winner a ha ht) other)).2
  have hc : charge eps winner a other t ≤ 501/100 := by
    rw [charge_eq]
    exact max_le (by linarith) (by norm_num)
  have h0 := (charge_bounds eps winner a ha ht (w_global eps winner a ha ht) 0).1
  have h1 := (charge_bounds eps winner a ha ht (w_global eps winner a ha ht) 1).1
  have hp : 0 < (100:ℝ)+∑ j,charge eps winner a j t := by
    rw [Fin.sum_univ_two]
    linarith
  have hr : charge eps winner a other t/(100+∑ j,charge eps winner a j t) ≤ 1/10 := by
    rw [div_le_iff₀ hp,Fin.sum_univ_two]
    linarith
  exact max_eq_right (sub_nonpos.mpr hr)

end
end MindFormal.A695LearningValue.Large
