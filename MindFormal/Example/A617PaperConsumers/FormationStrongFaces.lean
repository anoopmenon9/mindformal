import MindFormal.Example.A617PaperConsumers.FormationStrongBox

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

theorem strong_outside_error {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 4000)
    (hstage : stage ≠ 0) (R : StrongBox G t)
    {r : ℝ} (hr : r ∈ Icc 0 t) (i : Fin 6) (hi : 2 ≤ i.val) :
    -(3 / 10 ^ 6 : ℝ) ≤ actualError G i r ∧ actualError G i r ≤ 361 / 100 := by
  have hf := strong_box_facts Q ht hstage R
  have hhor : r ∈ Icc (0 : ℝ) horizon :=
    ⟨hr.1, hr.2.trans (ht.2.trans (by norm_num [horizon]))⟩
  have hq : (G).pulse r i = 0 := outside_pulse_zero
    deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω
    ht.1 R.quiet hr i hi
  have hD := drive_small_values delivery_pos.le ((G).input_nonneg r i)
    ((G).pulse_mem r i) ((G).v r i) (Q.values r hhor i)
  rw [hq] at hD
  have hu0 : (0 : ℝ) ≤ (G).input r i := (G).input_nonneg r i
  have hu := Q.outside_input r hhor i hi
  have hp := prediction_block ((G).W r i) ((G).x r) (by norm_num : (0 : ℝ) ≤ 401 / 100)
    (fun j ↦ (Q.caps r hhor j).1.1) (fun j hj ↦ (hf.1 r hr j hj).1)
    (fun j _ ↦ abs_le.mp (R.absW r hr i j)) (fun j _ ↦ R.absW r hr i j)
  have hpU := prediction_upper ((G).W r i) ((G).x r)
    (fun j ↦ ⟨(Q.caps r hhor j).1.1, (hf.2.1 r hr j).1⟩)
    (R.outsideW r hr i hi) (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 6)
  have hx0 := (hf.2.1 r hr 0).1
  have hx1 := (hf.2.1 r hr 1).1
  change - (3 / 10 ^ 6 : ℝ) ≤ drive ((G).input r i) ((G).pulse r i) ((G).v r i) -
    (∑ k, (G).W r i k * (G).x r k) ∧
    drive ((G).input r i) ((G).pulse r i) ((G).v r i) -
      (∑ k, (G).W r i k * (G).x r k) ≤ 361 / 100
  rw [hq]
  norm_num [innovationAllowance, deliveryAmplitude] at hp hD hu
  constructor <;> nlinarith only [hp.1, hpU, hD.1, hD.2, hu0, hu, hx0, hx1]

/-- All signed relation coordinates retain their initial lower margin.
The outside receiving errors, rather than a binding-only writer, are paid. -/
theorem strong_lower_face {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 4000)
    (hstage : stage ≠ 0) (R : StrongBox G t) (i j : Fin 6) :
    -(401 / 100 : ℝ) < (G).W t i j := by
  have hf := strong_box_facts Q ht hstage R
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
    (fun s hs' ↦ Q.noise s ⟨hs'.1, hs'.2.trans (ht.2.trans (by norm_num [horizon]))⟩ (.inl (i, j)))
    (fun _ ↦ 1 / 10 ^ 8) intervalIntegrable_const (fun _ _ ↦ by norm_num) ?_
  · simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hh
    change _ ≤ (G).W t i j at hh
    norm_num [innovationAllowance, deliveryAmplitude] at hh
    linarith only [hh, huL, ht.2]
  intro s hs' hface
  have hhor : s ∈ Icc (0 : ℝ) horizon :=
    ⟨hs'.1, hs'.2.trans (ht.2.trans (by norm_num [horizon]))⟩
  have hE : -(3 / 10 ^ 6 : ℝ) ≤ actualError G i s := by
    by_cases hi : i.val < 2
    · exact (by norm_num : -(3 / 10 ^ 6 : ℝ) ≤ 9639 / 100).trans
        (strong_error_band Q ht hstage R hs' i hi).1
    · exact (strong_outside_error Q ht hstage R hs' i (by omega)).1
  have hr : 0 ≤ (G).r s j () ∧ (G).r s j () ≤ 45 / 100 :=
    ⟨(Q.caps s hhor j).2.1, (hf.2.1 s hs' j).2⟩
  have hx0 := (Q.caps s hhor i).1.1
  have hw0 : (G).W s i j ≤ 0 := hface.le.trans hu0
  have hA : -(1 / 10 ^ 7 : ℝ) ≤ (1 / 100) * (G).r s j () * actualError G i s := by
    have hp := mul_le_mul_of_nonneg_left hE hr.1
    nlinarith only [hp, hr.2]
  have hC : 0 ≤ (99 / 100) * (G).x s i * ((G).r s j () - (G).W s i j) := by
    apply mul_nonneg (mul_nonneg (by norm_num) hx0)
    linarith only [hr.1, hw0]
  have hm := gain_cap (B := B) (hB := hB) (stage := stage) (w := w) (ω := ω) s
  have hsm := mul_le_mul_of_nonneg_left (show - (1 / 10 ^ 7 : ℝ) ≤
    (1 / 100) * (G).r s j () * actualError G i s +
      (99 / 100) * (G).x s i * ((G).r s j () - (G).W s i j) by linarith only [hA, hC]) hm.1
  rw [relation_drift]
  change - (1 / 10 ^ 8 : ℝ) ≤ (G).gain s * ((1 / 100) * (G).r s j () * actualError G i s +
    (99 / 100) * (G).x s i * ((G).r s j () - (G).W s i j))
  nlinarith only [hsm, hm.2]

/-- The C receiving row remains strictly negative during strong pairing.
The complete receiving and binding drifts are both included. -/
theorem strong_C_upper_sharp {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 4000)
    (hstage : stage ≠ 0) (R : StrongBox G t) (j : Fin 6) (hj : j.val < 2) :
    (G).W t 2 j ≤ -(133 / 100 : ℝ) := by
  have hf := strong_box_facts Q ht hstage R
  have hu : (initialRelation 2 j : ℝ) ≤ -2 := by
    have he : j = 0 ∨ j = 1 := by fin_cases j <;> simp_all
    rcases he with rfl | rfl <;> norm_num [initialRelation]
  have hh := coordinate_upper_face (G) (.inl (2, j)) rfl le_rfl ht.1
    (u := (initialRelation 2 j : ℝ)) (b := innovationAllowance)
    (by
      change mindRelation ((G).state 0) 2 j ≤ (initialRelation 2 j : ℝ)
      rw [initial_W deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
        (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω])
    (fun s hs' ↦ Q.noise s ⟨hs'.1, hs'.2.trans (ht.2.trans (by norm_num [horizon]))⟩ (.inl (2, j)))
    (fun _ ↦ 165 / 10 ^ 6) intervalIntegrable_const (fun _ _ ↦ by norm_num) ?_
  · simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hh
    change (G).W t 2 j ≤ _ at hh
    norm_num [innovationAllowance, deliveryAmplitude] at hh
    linarith only [hh, hu, ht.2]
  intro s hs' _
  have hhor : s ∈ Icc (0 : ℝ) horizon :=
    ⟨hs'.1, hs'.2.trans (ht.2.trans (by norm_num [horizon]))⟩
  have he := (strong_outside_error Q ht hstage R hs' 2 (by norm_num)).2
  have hr : 0 ≤ (G).r s j () ∧ (G).r s j () ≤ 45 / 100 :=
    ⟨(Q.caps s hhor j).2.1, (hf.2.1 s hs' j).2⟩
  have hx := hf.1 s hs' 2 (by norm_num)
  have hx0 := (Q.caps s hhor 2).1.1
  have hw := R.lower s hs' 2 j
  have hA : (1 / 100) * (G).r s j () * actualError G 2 s ≤ (1 / 100) * (45 / 100) * (361 / 100) :=
      by
    have hh := mul_le_mul_of_nonneg_left he hr.1
    nlinarith only [hh, hr.2]
  have hbinding : (99 / 100) * (G).x s 2 * ((G).r s j () - (G).W s 2 j) ≤
      (99 / 100) * (2 * innovationAllowance) * (45 / 100 + 401 / 100) := by
    have hh := mul_le_mul_of_nonneg_left (show (G).r s j () - (G).W s 2 j ≤
      45 / 100 + 401 / 100 by linarith only [hr.2, hw]) hx0
    nlinarith only [hh, hx.1]
  have hm := gain_cap (B := B) (hB := hB) (stage := stage) (w := w) (ω := ω) s
  have hh := mul_le_mul_of_nonneg_left (add_le_add hA hbinding) hm.1
  rw [relation_drift]
  change (G).gain s * ((1 / 100) * (G).r s j () * actualError G 2 s +
    (99 / 100) * (G).x s 2 * ((G).r s j () - (G).W s 2 j)) ≤ 165 / 10 ^ 6
  norm_num [innovationAllowance, deliveryAmplitude] at hh
  nlinarith only [hh, hm.2]

/-- The sharp C-row estimate also closes the strong box's coarser face. -/
theorem strong_C_upper {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 4000)
    (hstage : stage ≠ 0) (R : StrongBox G t) (j : Fin 6) (hj : j.val < 2) :
    (G).W t 2 j < -1 :=
  (strong_C_upper_sharp Q ht hstage R j hj).trans_lt (by norm_num)

end
end MindFormal.A617PaperConsumers.Formation
