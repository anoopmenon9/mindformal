import MindFormal.Example.A617PaperConsumers.FormationStrongFilters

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

theorem strong_late_error (hstage : stage ≠ 0) {t : ℝ}
    (ht : t ∈ Icc (2002 : ℝ) 4000) (i : Fin 6) (hi : i.val < 2) :
    9862 / 100 ≤ actualError G i t ∧ actualError G i t ≤ 9908 / 100 := by
  have R := strong_preparation_box Q hstage
  have hf := strong_box_facts Q (show (4000 : ℝ) ∈ Icc (0 : ℝ) 4000 by norm_num) hstage R
  have ht0 : 0 ≤ t := by linarith only [ht.1]
  have htH : t ∈ Icc (0 : ℝ) horizon := ⟨ht0, ht.2.trans (by norm_num [horizon])⟩
  have hp := prediction_block ((G).W t i) ((G).x t) (by norm_num : (0 : ℝ) ≤ 401 / 100)
    (fun k ↦ (Q.caps t htH k).1.1) (fun k hk ↦ (hf.1 t ⟨ht0, ht.2⟩ k hk).1)
    (fun k hk ↦ strong_middle Q hstage ⟨by linarith only [ht.1], ht.2⟩ i k hi hk)
    (fun k _ ↦ R.absW t ⟨ht0, ht.2⟩ i k)
  have hD := drive_small_values delivery_pos.le ((G).input_nonneg t i)
    ((G).pulse_mem t i) ((G).v t i) (Q.values t htH i)
  have h0 := (strong_late_filters Q hstage ht 0 (by norm_num)).1
  have h1 := (strong_late_filters Q hstage ht 1 (by norm_num)).1
  rw [Q.strong_input hstage t ⟨ht0, ht.2⟩ i hi] at hD
  have hq : 0 ≤ (G).pulse t i ∧ (G).pulse t i ≤ 1 := by
    rcases (G).pulse_mem t i with he | he <;> (rw [he]; norm_num)
  rw [error_formula deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω,
    Q.strong_input hstage t ⟨ht0, ht.2⟩ i hi]
  norm_num [innovationAllowance, deliveryAmplitude] at hp hD
  constructor <;> nlinarith only [hp.1, hp.2, hD.1, hD.2, hq.1, hq.2, h0.1, h0.2, h1.1, h1.2]

theorem strong_late_forcing (hstage : stage ≠ 0) {t : ℝ}
    (ht : t ∈ Icc (2002 : ℝ) 4000) (i j : Fin 6) (hi : i.val < 2) (hj : j.val < 2) :
    ProjectedHistory.loss G i t * (1375 / 1000) ≤ receivingForcing G i j t ∧
      receivingForcing G i j t ≤ ProjectedHistory.loss G i t * (1419 / 1000) := by
  have he := strong_late_error Q hstage ht i hi
  have hx := (strong_late_filters Q hstage ht i hi).1
  have hr := (strong_late_filters Q hstage ht j hj).2
  have hx0 : 0 ≤ (G).x t i := (by norm_num : (0 : ℝ) ≤ 3949 / 10000).trans hx.1
  have hE0 : 0 ≤ actualError G i t := (by norm_num : (0 : ℝ) ≤ 9862 / 100).trans he.1
  have hEl := mul_le_mul he.1 hr.1 (by norm_num : (0 : ℝ) ≤ 3949 / 10000) hE0
  have hEu := mul_le_mul he.2 hr.2
    ((by norm_num : (0 : ℝ) ≤ 3949 / 10000).trans hr.1) (by norm_num : (0 : ℝ) ≤ 9908 / 100)
  have hxl := mul_le_mul_of_nonneg_left hr.1 hx0
  have hxu := mul_le_mul_of_nonneg_left hr.2 hx0
  apply forcing_band deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω
  · nlinarith only [hEl, hxl, hx.2]
  · nlinarith only [hEu, hxu, hx.1]

/-- Strong native pairing acquires all four active relations with the
source's strict interval, before any subsequent blank or word stimulus. -/
theorem strong_endpoint (hstage : stage ≠ 0) (i j : Fin 6)
    (hi : i.val < 2) (hj : j.val < 2) :
    1374 / 1000 ≤ (G).W 4000 i j ∧ (G).W 4000 i j ≤ 142 / 100 := by
  have hh := phase_receiving_band Q i j (by norm_num : (0 : ℝ) ≤ 2002)
    (by norm_num : (2002 : ℝ) ≤ 4000) (by norm_num [horizon])
    (fun s hs' ↦ strong_late_forcing Q hstage hs' i j hi hj)
  have hR := phase_retention_exp (B := B) (hB := hB) (stage := stage) (w := w) (ω := ω)
    i (by norm_num : (0 : ℝ) ≤ 2002) (by norm_num : (2002 : ℝ) ≤ 4000)
    (by norm_num : (0 : ℝ) ≤ 3949 / 10000)
    (fun s hs' ↦ (strong_late_filters Q hstage hs' i hi).1.1)
  have he : Real.exp (-(99 / 10000 : ℝ) * (3949 / 10000) * (4000 - 2002)) ≤ 1 / 1000 :=
    (Real.exp_le_exp.mpr (by norm_num)).trans exp_neg_seven.le
  have hR1 := hR.trans he
  have hR0 := (phase_retention_bounds (B := B) (hB := hB) (stage := stage)
    (w := w) (ω := ω) i (by norm_num : (2002 : ℝ) ≤ 4000)).1
  have hstart := strong_middle Q hstage (show (2002 : ℝ) ∈ Icc (2000 : ℝ) 4000 by norm_num)
    i j hi hj
  have hL := mul_le_mul_of_nonneg_right hstart.1 hR0
  have hU := mul_le_mul_of_nonneg_right hstart.2 hR0
  norm_num [innovationAllowance, deliveryAmplitude] at hh
  constructor <;> nlinarith only [hh.1, hh.2, hL, hU, hR1]

end
end MindFormal.A617PaperConsumers.Formation
