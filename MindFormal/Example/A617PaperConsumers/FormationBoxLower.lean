import MindFormal.Example.A617PaperConsumers.FormationBox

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

/-- Every relation outside the active A/B block keeps its initial lower
margin over the whole finite history. Both II writers remain present. -/
theorem box_lower_inactive {t : ℝ} (ht : t ∈ Icc (0 : ℝ) horizon)
    (R : BroadBox G t) (i j : Fin 6) (hij : 2 ≤ i.val ∨ 2 ≤ j.val) :
    -(401 / 100 : ℝ) < (G).W t i j := by
  have hout := box_outside Q ht R
  have hu0 : (initialRelation i j : ℝ) ≤ 0 := by
    unfold initialRelation
    split_ifs <;> norm_num
  have huL : -(4 : ℝ) ≤ (initialRelation i j : ℝ) := by
    unfold initialRelation
    split_ifs <;> norm_num
  have hh := coordinate_lower_face (G) (.inl (i, j)) rfl le_rfl ht.1
    (u := (initialRelation i j : ℝ)) (b := innovationAllowance)
    (by
      change (initialRelation i j : ℝ) ≤ mindRelation ((G).state 0) i j
      rw [initial_W deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
        (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω])
    (fun s hs ↦ Q.noise s ⟨hs.1, hs.2.trans ht.2⟩ (.inl (i, j)))
    (fun _ ↦ 1 / 10 ^ 8) intervalIntegrable_const (fun _ _ ↦ by norm_num) ?_
  · simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hh
    change _ ≤ (G).W t i j at hh
    have htH : t ≤ 140183 / 10 := ht.2
    norm_num [innovationAllowance, deliveryAmplitude] at hh
    linarith only [hh, huL, htH]
  intro s hs hface
  have hsH : s ∈ Icc (0 : ℝ) horizon := ⟨hs.1, hs.2.trans ht.2⟩
  have hr := (Q.caps s hsH j).2
  have hx0 := (Q.caps s hsH i).1.1
  have hw0 : (G).W s i j ≤ 0 := hface.le.trans hu0
  have hA : -(1 / 10 ^ 7 : ℝ) ≤ (1 / 100) * (G).r s j () * actualError G i s := by
    rcases hij with hi | hj
    · have hE := box_outside_error_lower Q ht R hs i hi
      have hp := mul_le_mul_of_nonneg_left hE hr.1
      nlinarith only [hp, hr.2]
    · have hE := (box_error_bounds Q ht R hs i).1
      have hsmall := (hout.2 s hs j hj).2
      have hp := mul_le_mul_of_nonneg_left hE hr.1
      norm_num [innovationAllowance, deliveryAmplitude] at hsmall
      nlinarith only [hp, hsmall]
  have hbinding : 0 ≤ (99 / 100) * (G).x s i * ((G).r s j () - (G).W s i j) := by
    apply mul_nonneg (mul_nonneg (by norm_num) hx0)
    linarith only [hr.1, hw0]
  have hm := gain_cap (B := B) (hB := hB) (stage := stage) (w := w) (ω := ω) s
  have hsum := mul_le_mul_of_nonneg_left
    (show - (1 / 10 ^ 7 : ℝ) ≤ (1 / 100) * (G).r s j () * actualError G i s +
      (99 / 100) * (G).x s i * ((G).r s j () - (G).W s i j) by linarith only [hA, hbinding]) hm.1
  rw [relation_drift]
  change - (1 / 10 ^ 8 : ℝ) ≤ (G).gain s * ((1 / 100) * (G).r s j () * actualError G i s +
    (99 / 100) * (G).x s i * ((G).r s j () - (G).W s i j))
  nlinarith only [hsum, hm.2]

end
end MindFormal.A617PaperConsumers.Formation
