import MindFormal.Example.A617PaperConsumers.FormationRetention

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]
    {B : EquationGround Ω Coord} {hB : CompletedEquationGround B}
    {stage : Fin 3} {w : Word} {ω : Ω} (Q : Tube B hB stage w ω)
local notation "G" => fixedPath B hB stage w ω
include Q

theorem formed_startup (hstage : stage ≠ 0) {r : ℝ} (hr : r ∈ Icc (1 : ℝ) 4000) :
    ∀ i : Fin 6, i.val < 2 → 378 / 1000 ≤ (G).x r i ∧ 378 / 1000 ≤ (G).r r i () := by
  have R := strong_preparation_box Q hstage
  have hf := strong_box_facts Q (show (4000 : ℝ) ∈ Icc (0 : ℝ) 4000 by norm_num) hstage R
  exact strong_filter_startup deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω hr.1
    allowance_pos.le (by norm_num [innovationAllowance, deliveryAmplitude])
    (fun s hs' i ↦ Q.noise s ⟨hs'.1, hs'.2.trans (hr.2.trans (by norm_num [horizon]))⟩ (.inr (.inl
        i)))
    (fun s hs' i hi ↦ hf.2.2 s ⟨hs'.1, hs'.2.trans hr.2⟩ i hi)

/-- The first long contraction is obtained from the complete actual F1
forcing and loss, with the original signed relation innovation. -/
theorem strong_middle (hstage : stage ≠ 0) {t : ℝ} (ht : t ∈ Icc (2000 : ℝ) 4000)
    (i j : Fin 6) (hi : i.val < 2) (hj : j.val < 2) :
    118 / 100 ≤ (G).W t i j ∧ (G).W t i j ≤ 171 / 100 := by
  have R := strong_preparation_box Q hstage
  have h1t : (1 : ℝ) ≤ t := by linarith only [ht.1]
  have hh := phase_receiving_band Q i j (by norm_num : (0 : ℝ) ≤ 1) h1t
    (ht.2.trans (by norm_num [horizon]))
    (lo := 119 / 100) (hi := 170 / 100)
    (fun s hs' ↦ strong_forcing_band Q (show (4000 : ℝ) ∈ Icc (0 : ℝ) 4000 by norm_num)
      hstage R ⟨hs'.1, hs'.2.trans ht.2⟩ i j hi hj)
  have hR := phase_retention_exp (B := B) (hB := hB) (stage := stage) (w := w) (ω := ω)
    i (by norm_num : (0 : ℝ) ≤ 1) h1t (by norm_num : (0 : ℝ) ≤ 378 / 1000)
    (fun s hs' ↦ (formed_startup Q hstage ⟨hs'.1, hs'.2.trans ht.2⟩ i hi).1)
  have he : Real.exp (-(99 / 10000) * (378 / 1000) * (t - 1)) ≤ 1 / 1000 :=
    (Real.exp_le_exp.mpr (by linarith only [ht.1])).trans exp_neg_seven.le
  have hR1 := hR.trans he
  have hR0 := (phase_retention_bounds (B := B) (hB := hB) (stage := stage)
    (w := w) (ω := ω) i h1t).1
  have hstart := abs_le.mp (R.absW 1 (by norm_num) i j)
  have hL := mul_le_mul_of_nonneg_right hstart.1 hR0
  have hU := mul_le_mul_of_nonneg_right hstart.2 hR0
  norm_num [innovationAllowance, deliveryAmplitude] at hh
  constructor <;> nlinarith only [hh.1, hh.2, hL, hU, hR1]

/-- The narrowed learned block sharpens the complete A/B numerators,
without dropping outside loads from the common normalization pool. -/
theorem strong_refined_targets (hstage : stage ≠ 0) {t : ℝ}
    (ht : t ∈ Icc (2000 : ℝ) 4000) :
    ∀ i : Fin 6, i.val < 2 → 395 / 1000 ≤ (G).target i t ∧ (G).target i t ≤ 401 / 1000 := by
  have R := strong_preparation_box Q hstage
  have ht0 : 0 ≤ t := (by norm_num : (0 : ℝ) ≤ 2000).trans ht.1
  have htH : t ∈ Icc (0 : ℝ) horizon := ⟨ht0, ht.2.trans (by norm_num [horizon])⟩
  have hf := strong_box_facts Q (show (4000 : ℝ) ∈ Icc (0 : ℝ) 4000 by norm_num) hstage R
  have hs := formed_startup Q hstage (show t ∈ Icc (1 : ℝ) 4000 from ⟨by linarith only [ht.1],
      ht.2⟩)
  have hload i (hi : i.val < 2) : 10089 / 100 ≤ (G).J t i ∧ (G).J t i ≤ 10155 / 100 := by
    have hp := prediction_block ((G).W t i) ((G).x t) (by norm_num : (0 : ℝ) ≤ 401 / 100)
      (fun k ↦ (Q.caps t htH k).1.1) (fun k hk ↦ (hf.1 t ⟨ht0, ht.2⟩ k hk).1)
      (fun k hk ↦ strong_middle Q hstage ht i k hi hk) (fun k _ ↦ R.absW t ⟨ht0, ht.2⟩ i k)
    have hD := drive_small_values delivery_pos.le ((G).input_nonneg t i)
      ((G).pulse_mem t i) ((G).v t i) (Q.values t htH i)
    rw [Q.strong_input hstage t ⟨ht0, ht.2⟩ i hi] at hD
    have hq : 0 ≤ (G).pulse t i ∧ (G).pulse t i ≤ 1 := by
      rcases (G).pulse_mem t i with he | he <;> (rw [he]; norm_num)
    have hxl0 := (hs 0 (by norm_num)).1
    have hxl1 := (hs 1 (by norm_num)).1
    have hxu0 := (hf.2.1 t ⟨ht0, ht.2⟩ 0).1
    have hxu1 := (hf.2.1 t ⟨ht0, ht.2⟩ 1).1
    have hr0 := (Q.caps t htH i).2.1
    have hru := (hf.2.1 t ⟨ht0, ht.2⟩ i).2
    rw [raw_formula deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
      (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω t i,
      Q.strong_input hstage t ⟨ht0, ht.2⟩ i hi]
    norm_num [innovationAllowance, deliveryAmplitude] at hp hD
    constructor
    · have hh : 10089 / 100 ≤ drive 100 ((G).pulse t i) ((G).v t i) + (G).r t i () / 1000 +
          ∑ k, (G).W t i k * (G).x t k := by
        nlinarith only [hp.1, hD.1, hq.1, hxl0, hxl1, hr0]
      exact hh.trans (le_max_left _ _)
    · apply max_le ?_ (by norm_num)
      nlinarith only [hp.2, hD.2, hq.2, hxu0, hxu1, hru]
  have hq i (hi : 2 ≤ i.val) : (G).pulse t i = 0 := outside_pulse_zero
    deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω
    (by norm_num : (0 : ℝ) ≤ 4000) R.quiet ⟨ht0, ht.2⟩ i hi
  have hout := outside_load_small Q htH hq (R.outsideW t ⟨ht0, ht.2⟩)
  exact strong_target_from_loads deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω hload hout
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end
end MindFormal.A617PaperConsumers.Formation
