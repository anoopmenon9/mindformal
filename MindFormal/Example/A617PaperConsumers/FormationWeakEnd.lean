import MindFormal.Example.A617PaperConsumers.FormationWeakMiddle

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

theorem weak_late_filters {t : ℝ} (ht : t ∈ Icc (10502 : ℝ) 14000)
    (i : Fin 6) (hi : i.val < 2) :
    (1 / 10 ≤ (G).x t i ∧ (G).x t i ≤ 3 / 10) ∧
      (1 / 10 ≤ (G).r t i () ∧ (G).r t i () ≤ 3 / 10) := by
  have htW : t ∈ Icc (5000 : ℝ) 14000 := ⟨by linarith only [ht.1], ht.2⟩
  have R := weak_preparation_box Q htW
  have hc := physical_constants deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) 2 w) ω
  have hx {r : ℝ} (hr : r ∈ Icc (10500 + 1 / 5 : ℝ) t) :
      109 / 1000 ≤ (G).x r i ∧ (G).x r i ≤ 291 / 1000 := by
    have hh := activity_original_band G i (by norm_num : (0 : ℝ) ≤ 10500)
      (by linarith only [hr.1] : (10500 : ℝ) ≤ r)
      (by norm_num : (0 : ℝ) ≤ 11 / 100) (by norm_num : (0 : ℝ) ≤ 29 / 100)
      (by norm_num) allowance_pos.le
      (fun s hs ↦ weak_late_targets Q ⟨hs.1.le, hs.2.trans (hr.2.trans ht.2)⟩ i hi)
      (fun s hs ↦ Q.noise s
        ⟨by linarith only [hs.1], hs.2.trans (hr.2.trans
          (ht.2.trans (by norm_num [horizon])))⟩ (.inr (.inl i)))
    rw [hc.1] at hh
    change 11 / 100 + ((G).x 10500 i - 11 / 100) *
      Real.exp (-100 * (r - 10500)) - 4 * innovationAllowance ≤ (G).x r i ∧
      (G).x r i ≤ 29 / 100 + ((G).x 10500 i - 29 / 100) *
        Real.exp (-100 * (r - 10500)) + 4 * innovationAllowance at hh
    have he : Real.exp (-100 * (r - 10500)) ≤ 1 / 20000 :=
      (Real.exp_le_exp.mpr (by linarith only [hr.1])).trans PageBank.exp_neg_ten_bound.le
    have he0 := (Real.exp_pos (-100 * (r - 10500))).le
    have hentry0 := (Q.caps 10500 (by norm_num [horizon]) i).1.1
    have hentry := (weak_filter_upper Q htW R
      (show (10500 : ℝ) ∈ Icc (5000 : ℝ) t by constructor <;> linarith only [ht.1]) i hi).1
    have hp0 := mul_nonneg hentry0 he0
    have hp1 := mul_le_mul_of_nonneg_right hentry he0
    norm_num [innovationAllowance, deliveryAmplitude] at hh he hp0 hp1
    constructor <;> nlinarith only [hh.1, hh.2, he, hp0, hp1]
  have hxt := hx (show t ∈ Icc (10500 + 1 / 5 : ℝ) t by
    exact ⟨by linarith only [ht.1], le_rfl⟩)
  refine ⟨⟨by linarith only [hxt.1], by linarith only [hxt.2]⟩, ?_⟩
  have hlow := trace_lower_from G i () (by norm_num : (0 : ℝ) ≤ 10500 + 1 / 5)
    (by linarith only [ht.1] : (10500 + 1 / 5 : ℝ) ≤ t)
    (by rw [hc.2.2.2.1]; norm_num) (fun s hs ↦ (hx hs).1)
  have hupp := trace_upper_from G i () (by norm_num : (0 : ℝ) ≤ 10500 + 1 / 5)
    (by linarith only [ht.1] : (10500 + 1 / 5 : ℝ) ≤ t)
    (by rw [hc.2.2.2.1]; norm_num) (fun s hs ↦ (hx hs).2)
  rw [hc.2.2.2.1] at hlow hupp
  change 109 / 1000 + ((G).r (10500 + 1 / 5) i () - 109 / 1000) *
    Real.exp (-10 * (t - (10500 + 1 / 5))) ≤ (G).r t i () at hlow
  change (G).r t i () ≤ 291 / 1000 + ((G).r (10500 + 1 / 5) i () - 291 / 1000) *
    Real.exp (-10 * (t - (10500 + 1 / 5))) at hupp
  have he : Real.exp (-10 * (t - (10500 + 1 / 5))) ≤ 1 / 20000 :=
    (Real.exp_le_exp.mpr (by linarith only [ht.1])).trans PageBank.exp_neg_ten_bound.le
  have he0 := (Real.exp_pos (-10 * (t - (10500 + 1 / 5)))).le
  have hentry0 := (Q.caps (10500 + 1 / 5) (by norm_num [horizon]) i).2.1
  have hentry := (weak_filter_upper Q htW R
    (show (10500 + 1 / 5 : ℝ) ∈ Icc (5000 : ℝ) t by
      constructor <;> linarith only [ht.1]) i hi).2
  have hp0 := mul_nonneg hentry0 he0
  have hp1 := mul_le_mul_of_nonneg_right hentry he0
  constructor <;> nlinarith only [hlow, hupp, he, hp0, hp1]

theorem weak_terminal_forcing {t : ℝ} (ht : t ∈ Icc (10502 : ℝ) 14000)
    (i j : Fin 6) (hi : i.val < 2) (hj : j.val < 2) :
    ProjectedHistory.loss G i t * 0 ≤ receivingForcing G i j t ∧
      receivingForcing G i j t ≤ ProjectedHistory.loss G i t * (32 / 100) := by
  have htW : t ∈ Icc (5000 : ℝ) 14000 := ⟨by linarith only [ht.1], ht.2⟩
  have R := weak_preparation_box Q htW
  have htH : t ∈ Icc (0 : ℝ) horizon :=
    ⟨by linarith only [ht.1], ht.2.trans (by norm_num [horizon])⟩
  have he := (weak_prefix_loads Q htW R ⟨htW.1, le_rfl⟩ i hi).2
  have hxi := (weak_late_filters Q ht i hi).1.1
  have hrj := (weak_late_filters Q ht j hj).2.2
  have hx0 := (Q.caps t htH i).1.1
  have hr0 := (Q.caps t htH j).2.1
  have hl := mul_nonneg
    (show 0 ≤ actualError G i t + 99 * (G).x t i by linarith only [he.1, hxi]) hr0
  have hE := mul_le_mul he.2 hrj hr0 (by norm_num : (0 : ℝ) ≤ 511 / 1000)
  have hxr := mul_le_mul_of_nonneg_left hrj hx0
  apply forcing_band deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) 2 w) ω
  · simpa only [mul_zero] using hl
  · nlinarith only [hE, hxr, hxi]

/-- The full native weak preparation reaches the source's terminal
relation interval with all original innovations and both II writers. -/
theorem weak_endpoint (i j : Fin 6) (hi : i.val < 2) (hj : j.val < 2) :
    -(1 / 1000 : ℝ) < (G).W 14000 i j ∧ (G).W 14000 i j < 33 / 100 := by
  have hstart := weak_middle_relations Q
    (show (10502 : ℝ) ∈ Icc (10500 : ℝ) 14000 by norm_num) i j hi hj
  have hh := phase_receiving_band Q i j (by norm_num : (0 : ℝ) ≤ 10502)
    (by norm_num : (10502 : ℝ) ≤ 14000) (by norm_num [horizon])
    (fun s hs ↦ weak_terminal_forcing Q hs i j hi hj)
  have hr := phase_retention_bounds (B := B) (hB := hB) (stage := 2) (w := w) (ω := ω)
    i (by norm_num : (10502 : ℝ) ≤ 14000)
  have he := phase_retention_exp (B := B) (hB := hB) (stage := 2) (w := w) (ω := ω)
    i (by norm_num : (0 : ℝ) ≤ 10502) (by norm_num : (10502 : ℝ) ≤ 14000)
    (by norm_num : (0 : ℝ) ≤ 1 / 10) (fun s hs ↦ (weak_late_filters Q hs i hi).1.1)
  have hsmall : phaseRetention G i 10502 14000 ≤ 1 / 20 :=
    he.trans ((Real.exp_le_exp.mpr (by norm_num)).trans exp_neg_three.le)
  have hp := mul_le_mul_of_nonneg_right
    (show (G).W 10502 i j - 32 / 100 ≤ 1 / 2 - 32 / 100 by linarith only [hstart.2]) hr.1
  have hp' := mul_le_mul_of_nonneg_left hsmall
    (by norm_num : (0 : ℝ) ≤ 1 / 2 - 32 / 100)
  have hl := (weak_AB_improved Q (show (14000 : ℝ) ∈ Icc (5000 : ℝ) 14000 by norm_num)
    (weak_preparation_box Q (by norm_num)) i j hi hj).1
  refine ⟨hl, ?_⟩
  norm_num [innovationAllowance, deliveryAmplitude] at hh
  linarith only [hh.2, hp, hp']

end
end MindFormal.A617PaperConsumers.Formation
