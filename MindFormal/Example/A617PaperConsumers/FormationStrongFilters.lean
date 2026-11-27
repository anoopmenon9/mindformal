import MindFormal.Example.A617PaperConsumers.FormationStrongMiddle

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]
    {B : EquationGround Ω Coord} {hB : CompletedEquationGround B}
    {stage : Fin 3} {w : Word} {ω : Ω} (Q : Tube B hB stage w ω)
local notation "G" => fixedPath B hB stage w ω
include Q

/-- Tight activity bounds after the first long relation contraction. -/
theorem strong_late_activity (hstage : stage ≠ 0) {t : ℝ}
    (ht : t ∈ Icc (2001 : ℝ) 4000) (i : Fin 6) (hi : i.val < 2) :
    19749 / 50000 ≤ (G).x t i ∧ (G).x t i ≤ 40101 / 100000 := by
  have R := strong_preparation_box Q hstage
  have hf := strong_box_facts Q (show (4000 : ℝ) ∈ Icc (0 : ℝ) 4000 by norm_num) hstage R
  have hν := (physical_constants deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω).1
  have hh := activity_original_band (G) i (by norm_num : (0 : ℝ) ≤ 2000)
    (by linarith only [ht.1] : (2000 : ℝ) ≤ t)
    (by norm_num : (0 : ℝ) ≤ 395 / 1000) (by norm_num : (0 : ℝ) ≤ 401 / 1000)
    (by norm_num : (395 / 1000 : ℝ) ≤ 401 / 1000) allowance_pos.le
    (fun s hs' ↦ strong_refined_targets Q hstage ⟨hs'.1.le, hs'.2.trans ht.2⟩ i hi)
    (fun s hs' ↦ Q.noise s ⟨by linarith only [hs'.1],
      hs'.2.trans (ht.2.trans (by norm_num [horizon]))⟩ (.inr (.inl i)))
  have hx0 := (Q.caps 2000 (by norm_num [horizon]) i).1.1
  have hxu := (hf.2.1 2000 (by norm_num) i).1
  rw [hν] at hh
  dsimp only [referenceActivity] at hh
  have he : Real.exp (-(100 : ℝ) * (t - 2000)) ≤ 1 / 20000 :=
    (Real.exp_le_exp.mpr (by linarith only [ht.1])).trans PageBank.exp_neg_ten_bound.le
  have he0 := (Real.exp_pos (-(100 : ℝ) * (t - 2000))).le
  norm_num [innovationAllowance, deliveryAmplitude] at hh
  norm_num at he he0
  dsimp only [PhysicalGlobalData.x] at hx0 hxu ⊢
  constructor <;> nlinarith only [hh.1, hh.2, hx0, hxu, he, he0]

/-- D4 retains the phase-start trace and follows the sharpened activity. -/
theorem strong_late_filters (hstage : stage ≠ 0) {t : ℝ}
    (ht : t ∈ Icc (2002 : ℝ) 4000) (i : Fin 6) (hi : i.val < 2) :
    (3949 / 10000 ≤ (G).x t i ∧ (G).x t i ≤ 4011 / 10000) ∧
      (3949 / 10000 ≤ (G).r t i () ∧ (G).r t i () ≤ 4011 / 10000) := by
  have hx := strong_late_activity Q hstage
    (show t ∈ Icc (2001 : ℝ) 4000 from ⟨by linarith only [ht.1], ht.2⟩) i hi
  refine ⟨⟨by linarith only [hx.1], by linarith only [hx.2]⟩, ?_⟩
  have R := strong_preparation_box Q hstage
  have hf := strong_box_facts Q (show (4000 : ℝ) ∈ Icc (0 : ℝ) 4000 by norm_num) hstage R
  have hrate := (physical_constants deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω).2.2.2.1
  have hl := trace_lower_from (G) i () (by norm_num : (0 : ℝ) ≤ 2001)
    (by linarith only [ht.1] : (2001 : ℝ) ≤ t) (by rw [hrate]; norm_num)
    (fun s hs' ↦ (strong_late_activity Q hstage ⟨hs'.1, hs'.2.trans ht.2⟩ i hi).1)
  have hu := trace_upper_from (G) i () (by norm_num : (0 : ℝ) ≤ 2001)
    (by linarith only [ht.1] : (2001 : ℝ) ≤ t) (by rw [hrate]; norm_num)
    (fun s hs' ↦ (strong_late_activity Q hstage ⟨hs'.1, hs'.2.trans ht.2⟩ i hi).2)
  have hr0 := (Q.caps 2001 (by norm_num [horizon]) i).2.1
  have hru := (hf.2.1 2001 (by norm_num) i).2
  rw [hrate] at hl hu
  have he : Real.exp (-(10 : ℝ) * (t - 2001)) ≤ 1 / 20000 :=
    (Real.exp_le_exp.mpr (by linarith only [ht.1])).trans PageBank.exp_neg_ten_bound.le
  have he0 := (Real.exp_pos (-(10 : ℝ) * (t - 2001))).le
  dsimp only [PhysicalGlobalData.r] at hr0 hru ⊢
  constructor <;> nlinarith only [hl, hu, hr0, hru, he, he0]

end
end MindFormal.A617PaperConsumers.Formation
