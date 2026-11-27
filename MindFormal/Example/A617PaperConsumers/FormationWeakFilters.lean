import MindFormal.Example.A617PaperConsumers.FormationWeakPrefix

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]
    {B : EquationGround Ω Coord} {hB : CompletedEquationGround B}
    {w : Word} {ω : Ω} (Q : Tube B hB 2 w ω)
local notation "G" => fixedPath B hB 2 w ω
include Q

theorem weak_start_box : QuietBox G 4000 5000 :=
  initial_quiet_box Q (by norm_num [ready]) (by decide) (Or.inr le_rfl)

theorem weak_start_filters (i : Fin 6) (hi : i.val < 2) :
    (G).x 5000 i ≤ 1 / 10 ^ 10 ∧ (G).r 5000 i () ≤ 1 / 10 ^ 8 := by
  apply quiet_late_filters Q (by norm_num) (by norm_num) (by norm_num [horizon])
    (weak_start_box Q) ?_ (strong_endpoint_total Q (by decide)) i hi
  intro r hr j hj
  exact blank_input Q (by norm_num) (by norm_num [ready]) le_rfl (Or.inr le_rfl) hr j hj

theorem weak_start_relations (i j : Fin 6) (hi : i.val < 2) (hj : j.val < 2) :
    1364 / 1000 < (G).W 5000 i j ∧ (G).W 5000 i j < 1432 / 1000 := by
  apply quiet_AB_improved Q (by norm_num [horizon]) (by decide) (weak_start_box Q) ?_ i j hi hj
  intro r hr k hk
  exact blank_input Q (by norm_num) (by norm_num [ready]) le_rfl (Or.inr le_rfl) hr k hk

theorem weak_start_C (j : Fin 6) (hj : j.val < 2) :
    (G).W 5000 2 j ≤ -(1329 / 1000 : ℝ) := by
  apply quiet_C_upper Q (by norm_num) (by norm_num) (by norm_num [horizon])
    (weak_start_box Q) ?_ (strong_endpoint_total Q (by decide)) j
    (strong_C_upper_sharp Q (by norm_num) (by decide) (strong_preparation_box Q (by decide)) j hj)
  intro r hr k hk
  exact blank_input Q (by norm_num) (by norm_num [ready]) le_rfl (Or.inr le_rfl) hr k hk

theorem weak_filter_upper {t : ℝ} (ht : t ∈ Icc (5000 : ℝ) 14000)
    (R : WeakBox G t) {r : ℝ} (hr : r ∈ Icc (5000 : ℝ) t)
    (i : Fin 6) (hi : i.val < 2) :
    (G).x r i ≤ 401 / 1000 ∧ (G).r r i () ≤ 401 / 1000 := by
  have hc := physical_constants deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) 2 w) ω
  have hx {s : ℝ} (hs : s ∈ Icc (5000 : ℝ) r) : (G).x s i ≤ 401 / 1000 := by
    have hh := activity_original_band G i (by norm_num) hs.1
      (by norm_num : (0 : ℝ) ≤ 71 / 1000) (by norm_num : (0 : ℝ) ≤ 4 / 10)
      (by norm_num) allowance_pos.le
      (fun u hu ↦ (weak_prefix_targets Q ht R ⟨hu.1.le, hu.2.trans (hs.2.trans hr.2)⟩).1 i hi)
      (fun u hu ↦ Q.noise u
        ⟨by linarith only [hu.1], hu.2.trans (hs.2.trans (hr.2.trans
          (ht.2.trans (by norm_num [horizon]))))⟩ (.inr (.inl i)))
    have hstart := (weak_start_filters Q i hi).1
    have he0 := (Real.exp_pos (-(100 : ℝ) * (s - 5000))).le
    have hp := mul_nonpos_of_nonpos_of_nonneg
      (show (G).x 5000 i - 4 / 10 ≤ 0 by linarith only [hstart]) he0
    rw [hc.1] at hh
    have hhu := hh.2
    change (G).x s i ≤ 4 / 10 + ((G).x 5000 i - 4 / 10) *
      Real.exp (-100 * (s - 5000)) + 4 * innovationAllowance at hhu
    norm_num [innovationAllowance, deliveryAmplitude] at hhu hp
    linarith only [hhu, hp]
  refine ⟨hx ⟨hr.1, le_rfl⟩, ?_⟩
  have hh := trace_upper_from G i () (by norm_num : (0 : ℝ) ≤ 5000) hr.1
    (by rw [hc.2.2.2.1]; norm_num) (fun s hs ↦ hx hs)
  rw [hc.2.2.2.1] at hh
  have hstart := (weak_start_filters Q i hi).2
  have hp := mul_nonpos_of_nonpos_of_nonneg
    (show (G).r 5000 i () - 401 / 1000 ≤ 0 by linarith only [hstart])
    (Real.exp_pos (-10 * (r - 5000))).le
  change (G).r r i () ≤ 401 / 1000 + ((G).r 5000 i () - 401 / 1000) *
    Real.exp (-10 * (r - 5000)) at hh
  linarith only [hh, hp]

theorem weak_filter_lower {t : ℝ} (ht : t ∈ Icc (5001 : ℝ) 14000)
    (R : WeakBox G t) (i : Fin 6) (hi : i.val < 2) :
    7 / 100 ≤ (G).x t i ∧ 7 / 100 ≤ (G).r t i () := by
  have ht0 : t ∈ Icc (5000 : ℝ) 14000 := ⟨by linarith only [ht.1], ht.2⟩
  have hc := physical_constants deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) 2 w) ω
  have hx {r : ℝ} (hr : r ∈ Icc (5000 + 1 / 5 : ℝ) t) :
      709 / 10000 ≤ (G).x r i := by
    have hh := activity_original_band G i (by norm_num) (by linarith only [hr.1])
      (by norm_num : (0 : ℝ) ≤ 71 / 1000) (by norm_num : (0 : ℝ) ≤ 4 / 10)
      (by norm_num) allowance_pos.le
      (fun s hs ↦ (weak_prefix_targets Q ht0 R ⟨hs.1.le, hs.2.trans hr.2⟩).1 i hi)
      (fun s hs ↦ Q.noise s
        ⟨by linarith only [hs.1], hs.2.trans (hr.2.trans
          (ht.2.trans (by norm_num [horizon])))⟩ (.inr (.inl i)))
    rw [hc.1] at hh
    have hhl := hh.1
    change 71 / 1000 + ((G).x 5000 i - 71 / 1000) *
      Real.exp (-100 * (r - 5000)) - 4 * innovationAllowance ≤ (G).x r i at hhl
    have he : Real.exp (-100 * (r - 5000)) ≤ 1 / 20000 :=
      (Real.exp_le_exp.mpr (by linarith only [hr.1])).trans PageBank.exp_neg_ten_bound.le
    have hx0 := (Q.caps 5000 (by norm_num [horizon]) i).1.1
    have hp := mul_nonneg hx0 (Real.exp_pos (-100 * (r - 5000))).le
    norm_num [innovationAllowance, deliveryAmplitude] at hhl he hp
    nlinarith only [hhl, he, hp]
  refine ⟨by linarith only [hx ⟨by linarith only [ht.1], le_rfl⟩], ?_⟩
  have hh := trace_lower_from G i () (by norm_num : (0 : ℝ) ≤ 5000 + 1 / 5)
    (by linarith only [ht.1] : (5000 + 1 / 5 : ℝ) ≤ t)
    (by rw [hc.2.2.2.1]; norm_num) (fun s hs ↦ hx hs)
  rw [hc.2.2.2.1] at hh
  have he : Real.exp (-10 * (t - (5000 + 1 / 5))) ≤ 1 / 2000 :=
    (Real.exp_le_exp.mpr (by linarith only [ht.1])).trans exp_neg_eight.le
  have hr0 := (Q.caps (5000 + 1 / 5) (by norm_num [horizon]) i).2.1
  have hp := mul_nonneg hr0 (Real.exp_pos (-10 * (t - (5000 + 1 / 5)))).le
  change 709 / 10000 + ((G).r (5000 + 1 / 5) i () - 709 / 10000) *
    Real.exp (-10 * (t - (5000 + 1 / 5))) ≤ (G).r t i () at hh
  nlinarith only [hh, he, hp]

theorem weak_total_improved {t : ℝ} (ht : t ∈ Icc (5000 : ℝ) 14000)
    (R : WeakBox G t) : (G).x t 0 + (G).x t 1 < 537 / 1000 := by
  have hc := physical_constants deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) 2 w) ω
  have h0 := (weak_start_filters Q 0 (by norm_num)).1
  have h1 := (weak_start_filters Q 1 (by norm_num)).1
  have hh := activity_pair_cap_from G (by norm_num) ht.1 hc.1
    (fun s hs i ↦ Q.noise s ⟨hs.1, hs.2.trans (ht.2.trans (by norm_num [horizon]))⟩
      (.inr (.inl i)))
    (show (G).x 5000 0 + (G).x 5000 1 ≤ 536 / 1000 by linarith only [h0, h1])
    (fun s hs ↦ (weak_prefix_targets Q ht R ⟨hs.1.le, hs.2.le⟩).2)
  norm_num [innovationAllowance, deliveryAmplitude] at hh
  linarith only [hh]

end
end MindFormal.A617PaperConsumers.Formation
