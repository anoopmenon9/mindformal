import MindFormal.Example.A617PaperConsumers.FormationQueryTargets
import MindFormal.Run.A617PaperConsumers.FormationPairCaps

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

theorem QuietBox.window {P : PhysicalGlobalData 6 2 Unit Unit} {a t b s : ℝ}
    (R : QuietBox P a t) (hab : a ≤ b) (hst : s ≤ t) : QuietBox P b s :=
  ⟨R.global.restrict hst,
    fun r hr i j hi hj ↦ R.block r ⟨hab.trans hr.1, hr.2.trans hst⟩ i j hi hj,
    fun r hr ↦ R.total r ⟨hab.trans hr.1, hr.2.trans hst⟩⟩

theorem min_cut_width {a b t : ℝ} (hab : a ≤ b) :
    min t b - min t a ≤ b - a := by
  by_cases ht : t ≤ a
  · rw [min_eq_left ht, min_eq_left (ht.trans hab)]
    linarith only [hab]
  · rw [min_eq_right (not_le.mp ht).le]
    exact sub_le_sub_right (min_le_right t b) a

theorem min_gap_member {a b t r : ℝ}
    (hr : r ∈ Ioo (min t a) (min t b)) : r ∈ Ioo a b := by
  refine ⟨?_, hr.2.trans_le (min_le_right t b)⟩
  by_cases ht : t ≤ a
  · rw [min_eq_left ht] at hr
    have hh := hr.2.trans_le (min_le_left t b)
    linarith only [hr.1, hh]
  · simpa only [min_eq_right (not_le.mp ht).le] using hr.1

variable {Ω : Type*} [MeasurableSpace Ω]
    {B : EquationGround Ω Coord} {hB : CompletedEquationGround B}
    {w : Word} {ω : Ω} (Q : Tube B hB 1 w ω)
local notation "G" => fixedPath B hB 1 w ω
include Q

theorem retained_start_box : QuietBox G 4000 ready :=
  initial_quiet_box Q (by norm_num [ready]) (by decide) (Or.inl (by decide))

theorem retained_start_filters (i : Fin 6) (hi : i.val < 2) :
    (G).x ready i ≤ 1 / 10 ^ 10 ∧ (G).r ready i () ≤ 1 / 10 ^ 8 := by
  apply quiet_late_filters Q (by norm_num) (by norm_num [ready])
    (by norm_num [ready, horizon]) (retained_start_box Q) ?_
    (strong_endpoint_total Q (by decide)) i hi
  intro r hr j hj
  exact blank_input Q (by norm_num [ready]) le_rfl le_rfl (Or.inl (by decide)) hr j hj

theorem retained_start_relations (i j : Fin 6) (hi : i.val < 2) (hj : j.val < 2) :
    1364 / 1000 < (G).W ready i j ∧ (G).W ready i j < 1432 / 1000 := by
  apply quiet_AB_improved Q (by norm_num [ready, horizon]) (by decide)
    (retained_start_box Q) ?_ i j hi hj
  intro r hr k hk
  exact blank_input Q (by norm_num [ready]) le_rfl le_rfl (Or.inl (by decide)) hr k hk

theorem retained_query_total {t : ℝ} (ht : t ∈ Icc ready (horizon : ℝ))
    (R : QuietBox G ready t) : (G).x t 0 + (G).x t 1 < 551 / 1000 := by
  have h0 := (retained_start_filters Q 0 (by norm_num)).1
  have h1 := (retained_start_filters Q 1 (by norm_num)).1
  have hc := physical_constants deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) 1 w) ω
  have hh := activity_pair_cap_from G (by norm_num [ready]) ht.1 hc.1
    (fun s hs i ↦ Q.noise s ⟨hs.1, hs.2.trans ht.2⟩ (.inr (.inl i)))
    (show (G).x ready 0 + (G).x ready 1 ≤ 55 / 100 by linarith only [h0, h1])
    (fun s hs ↦ retained_query_target_cap Q ht R ⟨hs.1.le, hs.2.le⟩)
  norm_num [innovationAllowance, deliveryAmplitude] at hh
  linarith only [hh]

theorem retained_small_interval_dose {t a b : ℝ} (ht : t ∈ Icc ready (horizon : ℝ))
    (R : QuietBox G ready t) (ha : ready ≤ a) (hab : a ≤ b) (hbt : b ≤ t)
    (hlen : b - a ≤ 3 / 10) :
    (∫ s in a..b, (G).x s 0 + (G).x s 1) ≤ 166 / 1000 := by
  have hc : Continuous (fun s ↦ (G).x s 0 + (G).x s 1) := by
    unfold PhysicalGlobalData.x mindActivity
    fun_prop
  have hh := intervalIntegral.integral_mono_on (μ := volume) hab
    (hc.intervalIntegrable a b) intervalIntegrable_const (fun s hs ↦
      (retained_query_total Q ⟨ha.trans hs.1, hs.2.trans (hbt.trans ht.2)⟩
        (R.restrict (hs.2.trans hbt))).le)
  norm_num [intervalIntegral.integral_const, smul_eq_mul] at hh
  linarith only [hh, hlen]

theorem retained_blank_interval_dose {t a b : ℝ} (ht : t ∈ Icc ready (horizon : ℝ))
    (R : QuietBox G ready t) (ha : ready ≤ a) (hab : a ≤ b) (hbt : b ≤ t)
    (hu : ∀ r ∈ Ioo a b, ∀ i : Fin 6, i.val < 2 → (G).input r i = 0) :
    (∫ s in a..b, (G).x s 0 + (G).x s 1) ≤ 184 / 1000 := by
  have ha0 : 0 ≤ a := (by norm_num [ready] : (0 : ℝ) ≤ ready).trans ha
  have hstart := retained_query_total Q ⟨ha, hab.trans (hbt.trans ht.2)⟩
    (R.restrict (hab.trans hbt))
  have hc := physical_constants deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) 1 w) ω
  have hh := quiet_activity_dose G ha0 hab hc.1
    (fun s hs i ↦ Q.noise s ⟨hs.1, hs.2.trans (hbt.trans ht.2)⟩ (.inr (.inl i)))
    (fun s hs ↦ quiet_prefix_targets Q ha0 hab (hbt.trans ht.2) (R.window ha hbt) hu hs)
  have hlen : b - a ≤ horizon := by linarith only [hbt, ht.2, ha0]
  have hp := mul_le_mul_of_nonneg_left hlen allowance_pos.le
  norm_num [innovationAllowance, deliveryAmplitude, horizon] at hh hp
  linarith only [hh, hp, hstart]

/-- One uniform bill covers every prefix of every word, including words
whose later apertures are empty. Five actual calendar pieces suffice. -/
theorem retained_query_dose {t : ℝ} (ht : t ∈ Icc ready (horizon : ℝ))
    (R : QuietBox G ready t) :
    (∫ s in ready..t, (G).x s 0 + (G).x s 1) ≤ 87 / 100 := by
  let c1 := min t (aperture 0 + 3 / 10)
  let c2 := min t (aperture 1)
  let c3 := min t (aperture 1 + 3 / 10)
  let c4 := min t (aperture 2)
  have h01 : ready ≤ c1 := le_min ht.1 (by norm_num [aperture])
  have h12 : c1 ≤ c2 := min_le_min_left t (by dsimp [aperture]; linarith)
  have h23 : c2 ≤ c3 := min_le_min_left t (by linarith)
  have h34 : c3 ≤ c4 := min_le_min_left t (by dsimp [aperture]; linarith)
  have h4t : c4 ≤ t := min_le_left _ _
  have h1t := h12.trans (h23.trans (h34.trans h4t))
  have h2t := h23.trans (h34.trans h4t)
  have h3t := h34.trans h4t
  have h02 := h01.trans h12
  have h03 := h02.trans h23
  have h04 := h03.trans h34
  have d1 := retained_small_interval_dose Q ht R le_rfl h01 h1t
    (show c1 - ready ≤ 3 / 10 by
      have hh := min_le_right t (aperture 0 + 3 / 10)
      have he : aperture 0 = ready := by norm_num [aperture]
      rw [he] at hh
      change min t (aperture 0 + 3 / 10) - ready ≤ 3 / 10
      rw [he]
      linarith only [hh])
  have d2 := retained_blank_interval_dose Q ht R h01 h12 h2t (by
    intro r hr i hi
    exact query_gap_input Q ⟨h01.trans hr.1.le, hr.2.le.trans (h2t.trans ht.2)⟩
      0 (min_gap_member hr) i hi)
  have d3 := retained_small_interval_dose Q ht R h02 h23 h3t
    (show c3 - c2 ≤ 3 / 10 by
      have hh := min_cut_width (a := aperture 1) (b := aperture 1 + 3 / 10) (t := t)
        (by linarith)
      dsimp only [c2, c3]
      linarith only [hh])
  have d4 := retained_blank_interval_dose Q ht R h03 h34 h4t (by
    intro r hr i hi
    exact query_gap_input Q ⟨h03.trans hr.1.le, hr.2.le.trans (h4t.trans ht.2)⟩
      1 (min_gap_member hr) i hi)
  have d5 := retained_small_interval_dose Q ht R h04 h4t le_rfl
    (show t - c4 ≤ 3 / 10 by
      have hh := min_cut_width (a := aperture 2) (b := (horizon : ℝ)) (t := t)
        (by norm_num [aperture, ready, horizon])
      rw [min_eq_left ht.2] at hh
      norm_num [c4, aperture, ready, horizon] at hh ⊢
      exact hh)
  have hi (a b : ℝ) : IntervalIntegrable (fun s ↦ (G).x s 0 + (G).x s 1) volume a b :=
    (by unfold PhysicalGlobalData.x mindActivity; fun_prop :
      Continuous fun s ↦ (G).x s 0 + (G).x s 1).intervalIntegrable a b
  have e1 := intervalIntegral.integral_add_adjacent_intervals (hi ready c1) (hi c1 c2)
  have e2 := intervalIntegral.integral_add_adjacent_intervals (hi ready c2) (hi c2 c3)
  have e3 := intervalIntegral.integral_add_adjacent_intervals (hi ready c3) (hi c3 c4)
  have e4 := intervalIntegral.integral_add_adjacent_intervals (hi ready c4) (hi c4 t)
  linarith only [d1, d2, d3, d4, d5, e1, e2, e3, e4]

end
end MindFormal.A617PaperConsumers.Formation
