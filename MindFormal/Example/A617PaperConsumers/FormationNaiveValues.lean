import MindFormal.Example.A617PaperConsumers.FormationLearnedValues

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]
    {B : EquationGround Ω Coord} {hB : CompletedEquationGround B}
    {w : Word} {ω : Ω} (Q : Tube B hB 0 w ω)
local notation "G" => fixedPath B hB 0 w ω
include Q

theorem naive_quiet_filters {t : ℝ} (ht : t ∈ Icc (0 : ℝ) ready) (i : Fin 6) :
    (G).x t i ≤ 18 * innovationAllowance ∧ (G).r t i () ≤ 18 * innovationAllowance := by
  have R := small_blank_box Q le_rfl
    (show ready ∈ Icc (0 : ℝ) ready by norm_num [ready]) (Or.inl rfl) naive_seed
  have hquiet {s : ℝ} (hs : s ∈ Icc (0 : ℝ) ready) :
      (G).x s i ≤ 18 * innovationAllowance := by
    by_cases hi : i.val < 2
    · have hh := small_blank_decay Q le_rfl hs.1 (hs.2.trans (by norm_num [ready, horizon]))
        (R.window le_rfl hs.2) (fun r hr k hk ↦
          small_calendar_blank Q le_rfl hs.2 (Or.inl rfl) hr k hk)
      have h0 : (G).x 0 0 = 0 := initial_x deliveryAmplitude fixedNoise delivery_pos
        fixed_noise_pos B hB 
          (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) 0 w) ω 0
      have h1 : (G).x 0 1 = 0 := initial_x deliveryAmplitude fixedNoise delivery_pos
        fixed_noise_pos B hB 
          (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) 0 w) ω 1
      rw [h0, h1] at hh
      have he : Real.exp (-32 * (s - 0)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith only [hs.1])
      have hp := mul_le_mul_of_nonneg_left he (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
        allowance_pos.le)
      have hsum : (G).x s i ≤ (G).x s 0 + (G).x s 1 := by
        have hx0 := (Q.caps s ⟨hs.1, hs.2.trans (by norm_num [ready, horizon])⟩ 0).1.1
        have hx1 := (Q.caps s ⟨hs.1, hs.2.trans (by norm_num [ready, horizon])⟩ 1).1.1
        have heq : i = 0 ∨ i = 1 := by omega
        rcases heq with rfl | rfl <;> linarith only [hx0, hx1]
      nlinarith only [hh, hp, hsum, allowance_pos.le]
    · exact ((box_outside Q (show ready ∈ Icc (0 : ℝ) horizon by
        norm_num [ready, horizon]) R.global).2 s ⟨hs.1, hs.2⟩ i (by omega)).1.trans
          (by nlinarith only [allowance_pos.le])
  refine ⟨hquiet ht, ?_⟩
  apply single_trace_cap G i () le_rfl ht.1 ?_ (fun s hs ↦ hquiet ⟨hs.1, hs.2.trans ht.2⟩)
  rw [initial_r deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) 0 w) ω i]
  exact mul_nonneg (by norm_num) allowance_pos.le

theorem naive_quiet_value_drift {t : ℝ} (ht : t ∈ Icc (0 : ℝ) ready) (a : ValueRows) :
    |assembledDrift (G).data ((G).input t) ((G).pulse t) ((G).state t) (valueRow a)| ≤
      innovationAllowance / 100000 := by
  rcases a with ⟨i, b, u⟩
  cases u
  have htH : t ∈ Icc (0 : ℝ) horizon := ⟨ht.1, ht.2.trans (by norm_num [ready, horizon])⟩
  have hc := correction_bound ((G).state t) delivery_pos.le
    (fun k ↦ (Q.caps t htH k).1) (fun k ↦ (Q.caps t htH k).2) (Q.values t htH) b
  have hu : |(G).input t (port b)| ≤ 2 * deliveryAmplitude := by
    rw [Q.primary t htH b]
    split_ifs <;> norm_num [deliveryAmplitude]
  have hδ : |assembledResidual (G).data ((G).input t) ((G).state t) () b| ≤
      62 * deliveryAmplitude := by
    change |assembledResidual (canonicalPresenceData (mind deliveryAmplitude fixedNoise).drift)
      ((G).input t) ((G).state t) () b| ≤ _
    rw [residual_eq deliveryAmplitude fixedNoise ((G).input t) ((G).state t)
      ((G).realPath t).property]
    exact (abs_add_le _ _).trans ((add_le_add hu hc).trans_eq (by ring))
  rw [value_writer_formula, abs_mul, abs_mul,
    abs_of_nonneg (Q.caps t htH i).2.1]
  have hη : |if b = 0 then (1 / 10 ^ 6 : ℝ) else 2 / 10 ^ 6| ≤ 2 / 10 ^ 6 := by
    split_ifs <;> norm_num
  have hp := mul_le_mul (naive_quiet_filters Q ht i).2 hη (abs_nonneg _)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 18) allowance_pos.le)
  have hh := mul_le_mul hp hδ (abs_nonneg _)
    (mul_nonneg (mul_nonneg (by norm_num) allowance_pos.le) (by norm_num) :
      (0 : ℝ) ≤ 18 * innovationAllowance * (2 / 10 ^ 6))
  norm_num [deliveryAmplitude, innovationAllowance] at hh ⊢
  linarith only [hh]

theorem naive_prepared_values (i : Fin 6) (b : Fin 2) :
    |(G).v ready i b ()| ≤ 2 * innovationAllowance := by
  have hexp : Real.exp ((1 / 10 ^ 8) * ready) ≤ 1 + 1 / 5000 := by
    apply (Real.exp_bound_div_one_sub_of_interval (by norm_num [ready] :
      (0 : ℝ) ≤ (1 / 10 ^ 8) * ready) (by norm_num [ready])).trans
    norm_num [ready]
  have hh := (G).nonfloor_linear_from valueRow (fun _ ↦ rfl) le_rfl
    (by norm_num [ready] : (0 : ℝ) ≤ ready) (W := 0) (b := innovationAllowance)
    (F := innovationAllowance / 100000) (c := 1 / 10 ^ 8) le_rfl allowance_pos.le
    (div_nonneg allowance_pos.le (by norm_num)) (by norm_num)
    (fun a ↦ by
      change |mindValue ((G).state 0) a.1 a.2.1 ()| ≤ 0
      rw [initial_v deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
        (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) 0 w) ω]
      norm_num)
    (fun r hr a ↦ by
      simpa only [Real.toNNReal_zero, (G).driver_zero, Pi.zero_apply, sub_zero, billedRow, valueRow]
        using Q.noise r ⟨hr.1, hr.2.trans (by norm_num [ready, horizon])⟩ (.inr (.inr a)))
    (fun r hr a ↦ (naive_quiet_value_drift Q ⟨hr.1.le, hr.2⟩ a).trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (norm_nonneg _)))) (i, b, ())
  change |(G).v ready i b ()| ≤ _ at hh
  have h1 := mul_le_mul_of_nonneg_left hexp allowance_pos.le
  have h2 := mul_le_mul_of_nonneg_left (sub_le_sub_right hexp 1)
    (div_nonneg allowance_pos.le (by norm_num) : 0 ≤ innovationAllowance / 100000)
  norm_num at hh h1 h2
  nlinarith only [hh, h1, h2, allowance_pos.le]

end
end MindFormal.A617PaperConsumers.Formation
