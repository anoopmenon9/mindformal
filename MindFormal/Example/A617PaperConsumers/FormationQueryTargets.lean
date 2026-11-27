import MindFormal.Example.A617PaperConsumers.FormationQueryCalendar

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

theorem query_target_sum_cap (J : Fin 6 → ℝ) (hJ : 0 ≤ J)
    (h0 : J 0 ≤ 168 / 100) (h1 : J 1 ≤ 168 / 100) (hs : J 0 + J 1 ≤ 285 / 100) :
    normalizedTarget 1 (1 / 10) J 0 + normalizedTarget 1 (1 / 10) J 1 ≤ 55 / 100 := by
  have hp := pool_pos 1 J (by norm_num) hJ
  have hP : 1 + J 0 + J 1 ≤ pool 1 J := by
    rw [pool_six]
    have hn : 0 ≤ J 2 + J 3 + J 4 + J 5 :=
      add_nonneg (add_nonneg (add_nonneg (hJ 2) (hJ 3)) (hJ 4)) (hJ 5)
    linarith only [hn]
  have hsingle (j : Fin 6) (hu : J j ≤ 168 / 100) :
      J j / pool 1 J - 1 / 10 ≤ 55 / 100 := by
    apply (sub_le_iff_le_add).mpr
    apply (div_le_iff₀ hp).mpr
    have hPj : 1 + J j ≤ pool 1 J := by
      unfold pool
      have hj := Finset.single_le_sum (fun k _ ↦ hJ k) (Finset.mem_univ j)
      linarith only [hj]
    linarith only [hu, hPj]
  have hboth : J 0 / pool 1 J - 1 / 10 + (J 1 / pool 1 J - 1 / 10) ≤ 55 / 100 := by
    rw [show J 0 / pool 1 J - 1 / 10 + (J 1 / pool 1 J - 1 / 10) =
      (J 0 + J 1) / pool 1 J - 2 / 10 by ring]
    apply (sub_le_iff_le_add).mpr
    apply (div_le_iff₀ hp).mpr
    linarith only [hs, hP]
  unfold normalizedTarget
  by_cases hz0 : 0 ≤ J 0 / pool 1 J - 1 / 10
  · rw [max_eq_left hz0]
    by_cases hz1 : 0 ≤ J 1 / pool 1 J - 1 / 10
    · rw [max_eq_left hz1]
      exact hboth
    · rw [max_eq_right (le_of_not_ge hz1), add_zero]
      exact hsingle 0 h0
  · rw [max_eq_right (le_of_not_ge hz0), zero_add]
    by_cases hz1 : 0 ≤ J 1 / pool 1 J - 1 / 10
    · rw [max_eq_left hz1]
      exact hsingle 1 h1
    · rw [max_eq_right (le_of_not_ge hz1)]
      norm_num

variable {Ω : Type*} [MeasurableSpace Ω]
    {B : EquationGround Ω Coord} {hB : CompletedEquationGround B}
    {stage : Fin 3} {w : Word} {ω : Ω} (Q : Tube B hB stage w ω)
local notation "G" => fixedPath B hB stage w ω
include Q

theorem retained_query_loads {t : ℝ} (ht : t ∈ Icc ready (horizon : ℝ))
    (R : QuietBox G ready t) {r : ℝ} (hr : r ∈ Icc ready t)
    (i : Fin 6) (hi : i.val < 2) :
    (G).input r i + 135 / 100 * ((G).x r 0 + (G).x r 1) - 1 / 100000 ≤ (G).J r i ∧
      (G).J r i ≤ (G).input r i + 145 / 100 * ((G).x r 0 + (G).x r 1) +
        (G).pulse r i / 100 + (G).r r i () / 1000 +
          4 * (401 / 100) * (2 * innovationAllowance) + deliveryAmplitude / 40 := by
  have hr0 : 0 ≤ r := (by norm_num [ready] : (0 : ℝ) ≤ ready).trans hr.1
  have hrH : r ∈ Icc (0 : ℝ) horizon := ⟨hr0, hr.2.trans ht.2⟩
  have hout := box_outside Q
    ⟨(by norm_num [ready] : (0 : ℝ) ≤ ready).trans ht.1, ht.2⟩ R.global
  have hp := prediction_block ((G).W r i) ((G).x r) (by norm_num : (0 : ℝ) ≤ 401 / 100)
    (fun k ↦ (Q.caps r hrH k).1.1)
    (fun k hk ↦ (hout.2 r ⟨hr0, hr.2⟩ k hk).1)
    (fun k hk ↦ R.block r hr i k hi hk)
    (fun k _ ↦ R.global.absW r ⟨hr0, hr.2⟩ i k)
  have hd := drive_small_values delivery_pos.le ((G).input_nonneg r i)
    ((G).pulse_mem r i) ((G).v r i) (Q.values r hrH i)
  have hq : 0 ≤ (G).pulse r i := by
    have h := (G).pulse_mem r i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h <;> simp [h]
  have hrn := (Q.caps r hrH i).2.1
  rw [raw_formula deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω]
  constructor
  · apply le_trans ?_ (le_max_left _ _)
    norm_num [innovationAllowance, deliveryAmplitude] at hp
    linarith only [hp.1, hd.1, hq, hrn]
  · apply max_le ?_ ?_
    · linarith only [hp.2, hd.2]
    · have hu0 : 0 ≤ (G).input r i := (G).input_nonneg r i
      have hS0 := add_nonneg (Q.caps r hrH 0).1.1 (Q.caps r hrH 1).1.1
      have hb := allowance_pos.le
      have he := delivery_pos.le
      positivity

theorem retained_query_target_cap {t : ℝ} (ht : t ∈ Icc ready (horizon : ℝ))
    (R : QuietBox G ready t) {r : ℝ} (hr : r ∈ Icc ready t) :
    (G).target 0 r + (G).target 1 r ≤ 55 / 100 := by
  have h0 := (retained_query_loads Q ht R hr 0 (by norm_num)).2
  have h1 := (retained_query_loads Q ht R hr 1 (by norm_num)).2
  have hrH : r ∈ Icc (0 : ℝ) horizon :=
    ⟨(by norm_num [ready] : (0 : ℝ) ≤ ready).trans hr.1, hr.2.trans ht.2⟩
  have hu0 := (query_input_bounds Q ⟨hr.1, hrH.2⟩ 0 (by norm_num)).2
  have hu1 := (query_input_bounds Q ⟨hr.1, hrH.2⟩ 1 (by norm_num)).2
  have hus := query_input_pair Q ⟨hr.1, hrH.2⟩
  have hq (i : Fin 6) : (G).pulse r i ≤ 1 := by
    have h := (G).pulse_mem r i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h <;> simp [h]
  have hqs := actual_focus_pair_le G r hrH.1 0 1 (by norm_num)
  have hr0 := (Q.caps r hrH 0).2.2
  have hr1 := (Q.caps r hrH 1).2.2
  have hS := R.total r hr
  have hc := physical_constants deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω
  change normalizedTarget (G).data.activity.σ (G).data.activity.g ((G).J r) 0 +
    normalizedTarget (G).data.activity.σ (G).data.activity.g ((G).J r) 1 ≤ _
  rw [hc.2.1, hc.2.2.1]
  apply query_target_sum_cap ((G).J r) (fun i ↦ (G).data.transform.nonneg _)
  all_goals norm_num [innovationAllowance, deliveryAmplitude] at h0 h1
  · linarith only [h0, hu0, hq 0, hr0, hS]
  · linarith only [h1, hu1, hq 1, hr1, hS]
  · linarith only [h0, h1, hus, hqs, hr0, hr1, hS]

end
end MindFormal.A617PaperConsumers.Formation
