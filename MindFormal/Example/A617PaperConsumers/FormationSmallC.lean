import MindFormal.Example.A617PaperConsumers.FormationSmallPrefix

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

theorem small_C_drift {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (ht : t ≤ horizon) (R : BroadBox G t) {r : ℝ} (hr : r ∈ Icc a t) (j : Fin 6) :
    assembledDrift (G).data ((G).input r) ((G).pulse r) ((G).state r) (.inl (2, j)) ≤
      (1 / 2500) * ((G).x r 0 + (G).x r 1) + deliveryAmplitude := by
  have hrH : r ∈ Icc (0 : ℝ) horizon := ⟨ha.trans hr.1, hr.2.trans ht⟩
  have hout := box_outside Q ⟨ha.trans hat, ht⟩ R
  have hp := prediction_block ((G).W r 2) ((G).x r) (by norm_num : (0 : ℝ) ≤ 401 / 100)
    (fun k ↦ (Q.caps r hrH k).1.1)
    (fun k hk ↦ (hout.2 r ⟨hrH.1, hr.2⟩ k hk).1)
    (fun k _ ↦ abs_le.mp (R.absW r ⟨hrH.1, hr.2⟩ 2 k))
    (fun k _ ↦ R.absW r ⟨hrH.1, hr.2⟩ 2 k)
  have hq := outside_pulse_zero deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω
    (ha.trans hat) R.quiet ⟨hrH.1, hr.2⟩ 2 (by norm_num)
  have hd := drive_small_values delivery_pos.le ((G).input_nonneg r 2)
    ((G).pulse_mem r 2) ((G).v r 2) (Q.values r hrH 2)
  rw [hq] at hd
  have hu := Q.outside_input r hrH 2 (by norm_num)
  have hE : actualError G 2 r ≤ (401 / 100) * ((G).x r 0 + (G).x r 1) +
      4 * (401 / 100) * (2 * innovationAllowance) + 3 * deliveryAmplitude := by
    rw [error_formula deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
      (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω, hq]
    linarith only [hp.1, hd.2, hu, delivery_pos]
  have hS : 0 ≤ (G).x r 0 + (G).x r 1 :=
    add_nonneg (Q.caps r hrH 0).1.1 (Q.caps r hrH 1).1.1
  have hpres := (Q.caps r hrH j).2
  have hx := (hout.2 r ⟨hrH.1, hr.2⟩ 2 (by norm_num)).1
  have hx0 := (Q.caps r hrH 2).1.1
  have hw := R.lower r ⟨hrH.1, hr.2⟩ 2 j
  have hA := mul_le_mul_of_nonneg_left hE hpres.1
  have hPS := mul_le_mul_of_nonneg_right hpres.2 hS
  have hsmall := mul_le_mul_of_nonneg_left
    (show (G).r r j () - (G).W r 2 j ≤ 901 / 1000 + 401 / 100 by
      linarith only [hpres.2, hw]) hx0
  have hbinding : (99 / 100) * (G).x r 2 * ((G).r r j () - (G).W r 2 j) ≤
      (99 / 100) * (2 * innovationAllowance) * (901 / 1000 + 401 / 100) := by
    nlinarith only [hsmall, hx]
  have hm := gain_cap (B := B) (hB := hB) (stage := stage) (w := w) (ω := ω) r
  have hsum : (1 / 100) * (G).r r j () * actualError G 2 r +
      (99 / 100) * (G).x r 2 * ((G).r r j () - (G).W r 2 j) ≤
      (365 / 10000) * ((G).x r 0 + (G).x r 1) + deliveryAmplitude := by
    norm_num [innovationAllowance, deliveryAmplitude] at hA hbinding ⊢
    nlinarith only [hA, hbinding, hPS, hpres.2, hS]
  have hgS := mul_le_mul_of_nonneg_right hm.2 hS
  have hh := mul_le_mul_of_nonneg_left hsum hm.1
  rw [relation_drift]
  change (G).gain r * ((1 / 100) * (G).r r j () * actualError G 2 r +
    (99 / 100) * (G).x r 2 * ((G).r r j () - (G).W r 2 j)) ≤ _
  norm_num [deliveryAmplitude] at hh ⊢
  nlinarith only [hh, hgS, hm.2, hS]


end
end MindFormal.A617PaperConsumers.Formation
