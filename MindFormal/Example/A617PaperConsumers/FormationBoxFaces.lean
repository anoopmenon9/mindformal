import MindFormal.Example.A617PaperConsumers.FormationBox

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]
    {B : EquationGround Ω Coord} {hB : CompletedEquationGround B}
    {stage : Fin 3} {w : Word} {ω : Ω} (Q : Tube B hB stage w ω)
local notation "G" => fixedPath B hB stage w ω
include Q

/-- All quiet source columns keep their complete receiving writer. Their
small actual presences give the upper estimate without discarding a column. -/
theorem box_quiet_columns {t : ℝ} (ht : t ∈ Icc (0 : ℝ) horizon)
    (R : BroadBox G t) (i j : Fin 6) (hj : 2 ≤ j.val) :
    (G).W t i j < 1 / 10 ^ 6 := by
  have hf := box_outside Q ht R
  have hh := coordinate_upper_face (G) (.inl (i, j)) rfl le_rfl ht.1
    (u := 0) (b := innovationAllowance)
    (by
      change mindRelation ((G).state 0) i j ≤ 0
      rw [initial_W deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
        (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω]
      unfold initialRelation
      split_ifs <;> norm_num)
    (fun s hs' ↦ Q.noise s ⟨hs'.1, hs'.2.trans (ht.2.trans (by norm_num [horizon]))⟩ (.inl (i, j)))
    (fun _ ↦ innovationAllowance) intervalIntegrable_const (fun _ _ ↦ allowance_pos.le) ?_
  · simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, zero_add] at hh
    change (G).W t i j ≤ _ at hh
    have htime := mul_le_mul_of_nonneg_right ht.2 allowance_pos.le
    norm_num [innovationAllowance, deliveryAmplitude, horizon] at hh htime
    linarith only [hh, htime]
  intro s hs' hface
  have hhor : s ∈ Icc (0 : ℝ) horizon :=
    ⟨hs'.1, hs'.2.trans (ht.2.trans (by norm_num [horizon]))⟩
  have he := (box_error_bounds Q ht R hs' i).2
  have hr : 0 ≤ (G).r s j () ∧ (G).r s j () ≤ 2 * innovationAllowance :=
    ⟨(Q.caps s hhor j).2.1, (hf.2 s hs' j hj).2⟩
  have hx : 0 ≤ (G).x s i ∧ (G).x s i ≤ 901 / 1000 :=
    ⟨(Q.caps s hhor i).1.1, (Q.caps s hhor i).1.2⟩
  have hw : 0 ≤ (G).W s i j := hface.le
  have hA : (1 / 100) * (G).r s j () * actualError G i s ≤ (123 / 100) * (2 * innovationAllowance)
      := by
    have hh := mul_le_mul_of_nonneg_left he hr.1
    nlinarith only [hh, hr.2]
  have hbinding : (99 / 100) * (G).x s i * ((G).r s j () - (G).W s i j) ≤
      (99 / 100) * (901 / 1000) * (2 * innovationAllowance) := by
    have hh := mul_le_mul_of_nonneg_left
      (show (G).r s j () - (G).W s i j ≤ 2 * innovationAllowance by linarith only [hr.2, hw]) hx.1
    have hu := mul_le_mul_of_nonneg_right hx.2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
        allowance_pos.le)
    nlinarith only [hh, hu]
  have hm := gain_cap (B := B) (hB := hB) (stage := stage) (w := w) (ω := ω) s
  have hh := mul_le_mul_of_nonneg_left (add_le_add hA hbinding) hm.1
  rw [relation_drift]
  change (G).gain s * ((1 / 100) * (G).r s j () * actualError G i s +
    (99 / 100) * (G).x s i * ((G).r s j () - (G).W s i j)) ≤ innovationAllowance
  norm_num [innovationAllowance, deliveryAmplitude] at hh ⊢
  nlinarith only [hh, hm.2]

end
end MindFormal.A617PaperConsumers.Formation
