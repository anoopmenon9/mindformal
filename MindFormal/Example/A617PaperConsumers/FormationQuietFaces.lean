import MindFormal.Example.A617PaperConsumers.FormationQuietC
import MindFormal.Example.A617PaperConsumers.FormationBoxFaces
import MindFormal.Example.A617PaperConsumers.FormationBoxLower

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

theorem strong_endpoint_total (hstage : stage ≠ 0) :
    (G).x 4000 0 + (G).x 4000 1 ≤ 8022 / 10000 := by
  have h0 := (strong_late_filters Q hstage (t := 4000) (by norm_num) 0 (by norm_num)).1.2
  have h1 := (strong_late_filters Q hstage (t := 4000) (by norm_num) 1 (by norm_num)).1.2
  linarith only [h0, h1]

theorem quiet_AB_improved {t : ℝ} (ht : t ∈ Icc (4000 : ℝ) horizon)
    (hstage : stage ≠ 0) (R : QuietBox G 4000 t)
    (hu : ∀ r ∈ Ioo 4000 t, ∀ i : Fin 6, i.val < 2 → (G).input r i = 0)
    (i j : Fin 6) (hi : i.val < 2) (hj : j.val < 2) :
    1364 / 1000 < (G).W t i j ∧ (G).W t i j < 1432 / 1000 := by
  have hh := quiet_relation_variation Q (by norm_num) ht.1 ht.2 R hu
    (strong_endpoint_total Q hstage) i j hi hj
  have hstart := strong_endpoint Q hstage i j hi hj
  constructor <;> linarith only [(abs_lt.mp hh).1, (abs_lt.mp hh).2, hstart.1, hstart.2]

theorem quiet_all_upper {t : ℝ} (ht : t ∈ Icc (4000 : ℝ) horizon)
    (hstage : stage ≠ 0) (R : QuietBox G 4000 t)
    (hu : ∀ r ∈ Ioo 4000 t, ∀ i : Fin 6, i.val < 2 → (G).input r i = 0)
    (i j : Fin 6) : (G).W t i j < strongCap i j := by
  have ht0 : 0 ≤ t := (by norm_num : (0 : ℝ) ≤ 4000).trans ht.1
  have hout := box_outside Q ⟨ht0, ht.2⟩ R.global
  by_cases hi : i.val < 2
  · by_cases hj : j.val < 2
    · have hh := (R.block t ⟨ht.1, le_rfl⟩ i j hi hj).2
      simp only [strongCap, hi, hj, and_self, ite_true]
      exact hh.trans_lt (by norm_num)
    · have hn : ¬ (i = 2 ∧ j.val < 2) := by omega
      simpa only [strongCap, hi, hj, and_false, ite_false, hn] using
        box_quiet_columns Q ⟨ht0, ht.2⟩ R.global i j (by omega)
  by_cases hj : j.val < 2
  · by_cases hi2 : i = 2
    · subst i
      have hC := strong_C_upper_sharp Q
        (show (4000 : ℝ) ∈ Icc (0 : ℝ) 4000 by norm_num) hstage
        (strong_preparation_box Q hstage) j hj
      have hh := quiet_C_upper Q (by norm_num) ht.1 ht.2 R hu
        (strong_endpoint_total Q hstage) j hC
      simp only [strongCap, hi, hj, false_and, ite_false, true_and, ite_true]
      exact hh.trans_lt (by norm_num)
    · have hh := quiet_rows_small Q ⟨ht0, ht.2⟩
        (fun s hs k hk ↦ (hout.2 s hs k (by omega)).1)
        (fun s hs k hk ↦ outside_pulse_zero deliveryAmplitude fixedNoise
          delivery_pos fixed_noise_pos B hB
          (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω
          ht0 R.global.quiet hs k (by omega)) i (by omega) j
      have hcap : strongCap i j = 1 / 10^6 := by simp [strongCap, hi, hi2]
      rw [hcap]
      exact ((le_abs_self _).trans hh).trans_lt (by norm_num)
  · have hn : ¬ (i = 2 ∧ j.val < 2) := by omega
    simpa only [strongCap, hi, hj, false_and, and_false, ite_false, hn] using
      box_quiet_columns Q ⟨ht0, ht.2⟩ R.global i j (by omega)

theorem quiet_all_lower {t : ℝ} (ht : t ∈ Icc (4000 : ℝ) horizon)
    (R : QuietBox G 4000 t) (i j : Fin 6) : -(401 / 100 : ℝ) < (G).W t i j := by
  by_cases hi : i.val < 2
  · by_cases hj : j.val < 2
    · exact (by norm_num : -(401 / 100 : ℝ) < 135 / 100).trans_le
        (R.block t ⟨ht.1, le_rfl⟩ i j hi hj).1
    · exact box_lower_inactive Q
        ⟨(by norm_num : (0 : ℝ) ≤ 4000).trans ht.1, ht.2⟩ R.global i j (Or.inr (by omega))
  · exact box_lower_inactive Q
      ⟨(by norm_num : (0 : ℝ) ≤ 4000).trans ht.1, ht.2⟩ R.global i j (Or.inl (by omega))

theorem quiet_total_strict {t : ℝ} (ht : t ∈ Icc (4000 : ℝ) horizon)
    (hstage : stage ≠ 0) (R : QuietBox G 4000 t)
    (hu : ∀ r ∈ Ioo 4000 t, ∀ i : Fin 6, i.val < 2 → (G).input r i = 0) :
    (G).x t 0 + (G).x t 1 < 803 / 1000 := by
  have hh := quiet_prefix_decay Q (by norm_num) ht.1 ht.2 R hu
  have hstart := strong_endpoint_total Q hstage
  have he : Real.exp (-3 * (t - 4000)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [ht.1])
  have hentry0 : 0 ≤ (G).x 4000 0 + (G).x 4000 1 + 4 * innovationAllowance := by
    have h0 := (Q.caps 4000 (by norm_num [horizon]) 0).1.1
    have h1 := (Q.caps 4000 (by norm_num [horizon]) 1).1.1
    have hb := allowance_pos.le
    linarith only [h0, h1, hb]
  have hp := mul_le_mul_of_nonneg_left he hentry0
  norm_num [innovationAllowance, deliveryAmplitude] at hh hp
  linarith only [hh, hp, hstart]

end
end MindFormal.A617PaperConsumers.Formation
