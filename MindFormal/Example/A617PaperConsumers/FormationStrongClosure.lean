import MindFormal.Example.A617PaperConsumers.FormationStrongUpper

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
theorem strong_quiet_columns {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 4000)
    (hstage : stage ≠ 0) (R : StrongBox G t) (i j : Fin 6) (hj : 2 ≤ j.val) :
    (G).W t i j < 1 / 10 ^ 6 := by
  have hf := strong_box_facts Q ht hstage R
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
    norm_num [innovationAllowance, deliveryAmplitude] at hh htime
    linarith only [hh, htime]
  intro s hs' hface
  have hhor : s ∈ Icc (0 : ℝ) horizon :=
    ⟨hs'.1, hs'.2.trans (ht.2.trans (by norm_num [horizon]))⟩
  have he : actualError G i s ≤ 104 := by
    by_cases hi : i.val < 2
    · exact (strong_error_band Q ht hstage R hs' i hi).2.trans (by norm_num)
    · exact (strong_outside_error Q ht hstage R hs' i (by omega)).2.trans (by norm_num)
  have hr : 0 ≤ (G).r s j () ∧ (G).r s j () ≤ 2 * innovationAllowance :=
    ⟨(Q.caps s hhor j).2.1, (hf.1 s hs' j hj).2⟩
  have hx : 0 ≤ (G).x s i ∧ (G).x s i ≤ 45 / 100 :=
    ⟨(Q.caps s hhor i).1.1, (hf.2.1 s hs' i).1⟩
  have hw : 0 ≤ (G).W s i j := hface.le
  have hA : (1 / 100) * (G).r s j () * actualError G i s ≤ (104 / 100) * (2 * innovationAllowance)
      := by
    have hh := mul_le_mul_of_nonneg_left he hr.1
    nlinarith only [hh, hr.2]
  have hbinding : (99 / 100) * (G).x s i * ((G).r s j () - (G).W s i j) ≤
      (99 / 100) * (45 / 100) * (2 * innovationAllowance) := by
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

theorem strong_all_upper {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 4000)
    (hstage : stage ≠ 0) (R : StrongBox G t) (i j : Fin 6) :
    (G).W t i j < strongCap i j := by
  by_cases hi : i.val < 2
  · by_cases hj : j.val < 2
    · simpa only [strongCap, hi, hj, and_self, ite_true] using strong_AB_upper Q ht hstage R i j
        hi hj
    · have hn : ¬ (i = 2 ∧ j.val < 2) := by omega
      simpa only [strongCap, hi, hj, and_false, ite_false, hn] using
        strong_quiet_columns Q ht hstage R i j (by omega)
  by_cases hj : j.val < 2
  · by_cases hi2 : i = 2
    · subst i
      simpa only [strongCap, hi, hj, false_and, ite_false, true_and, ite_true] using
        strong_C_upper Q ht hstage R j hj
    · have hf := strong_box_facts Q ht hstage R
      have hh := quiet_rows_small Q
        (show t ∈ Icc (0 : ℝ) horizon from ⟨ht.1, ht.2.trans (by norm_num [horizon])⟩)
        (fun s hs' k hk ↦ (hf.1 s hs' k (by omega)).1)
        (fun s hs' k hk ↦ outside_pulse_zero deliveryAmplitude fixedNoise delivery_pos
            fixed_noise_pos B hB
          (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω
          ht.1 R.quiet hs' k (by omega)) i (by omega) j
      have hcap : strongCap i j = 1 / 10 ^ 6 := by simp [strongCap, hi, hi2]
      rw [hcap]
      exact ((le_abs_self _).trans hh).trans_lt (by norm_num)
  · have hn : ¬ (i = 2 ∧ j.val < 2) := by omega
    simpa only [strongCap, hi, hj, false_and, and_false, ite_false, hn] using
      strong_quiet_columns Q ht hstage R i j (by omega)

abbrev StrongFace := (Fin 6 × Fin 6) ⊕ ((Fin 6 × Fin 6) ⊕ Fin 6)

def strongFaceValue (P : PhysicalGlobalData 6 2 Unit Unit) (s : ℝ≥0) : StrongFace → ℝ
  | .inl ij => P.W s ij.1 ij.2
  | .inr (.inl ij) => -P.W s ij.1 ij.2
  | .inr (.inr i) => if 2 ≤ i.val then P.x s i else 0

def strongFaceCap : StrongFace → ℝ
  | .inl ij => strongCap ij.1 ij.2
  | .inr (.inl _) => 401 / 100
  | .inr (.inr _) => 1 / 100

omit Q in
theorem strong_box_of_faces {t : ℝ≥0}
    (h : ∀ s ≤ t, ∀ c, strongFaceValue G s c ≤ strongFaceCap c) : StrongBox G t := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hr i j
    have hh := h r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2) (.inr (.inl (i, j)))
    change - (G).W (r.toNNReal : ℝ) i j ≤ 401 / 100 at hh
    rw [Real.coe_toNNReal r hr.1] at hh
    linarith only [hh]
  · intro r hr i j
    have hh := h r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2) (.inl (i, j))
    change (G).W (r.toNNReal : ℝ) i j ≤ strongCap i j at hh
    simpa only [Real.coe_toNNReal r hr.1] using hh
  · intro r hr i hi
    have hh := h r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2) (.inr (.inr i))
    change (if 2 ≤ i.val then (G).x (r.toNNReal : ℝ) i else 0) ≤ 1 / 100 at hh
    simpa only [Real.coe_toNNReal r hr.1, hi, ite_true] using hh

/-- The complete strong phase is on the original native run. The finite
first-exit box is discharged by strict closure of every coordinate face. -/
theorem strong_preparation_box (hstage : stage ≠ 0) : StrongBox G 4000 := by
  have hc (c : StrongFace) : Continuous (fun s : ℝ≥0 ↦ strongFaceValue G s c) := by
    rcases c with c | (c | i)
    · unfold strongFaceValue PhysicalGlobalData.W mindRelation
      fun_prop
    · unfold strongFaceValue PhysicalGlobalData.W mindRelation
      fun_prop
    · by_cases hi : 2 ≤ i.val
      · simp only [strongFaceValue, hi, ite_true]
        unfold PhysicalGlobalData.x mindActivity
        fun_prop
      · simp only [strongFaceValue, hi, ite_false]
        fun_prop
  have h0 (c : StrongFace) : strongFaceValue G 0 c ≤ strongFaceCap c := by
    rcases c with ⟨i, j⟩ | (⟨i, j⟩ | i)
    · change mindRelation ((G).state 0) i j ≤ strongCap i j
      rw [initial_W deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
        (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω]
      fin_cases i <;> fin_cases j <;> norm_num [initialRelation, strongCap]
    · change - mindRelation ((G).state 0) i j ≤ 401 / 100
      rw [initial_W deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
        (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω]
      unfold initialRelation
      split_ifs <;> norm_num
    · change (if 2 ≤ i.val then mindActivity ((G).state 0) i else 0) ≤ 1 / 100
      rw [initial_x deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
        (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω i]
      split_ifs <;> norm_num
  have hall := continuous_prefix_barrier (T := 4000) (strongFaceValue G) strongFaceCap hc h0
    (by
      intro t ht hprefix s hs c
      have R := strong_box_of_faces hprefix
      have hs4 : (s : ℝ) ∈ Icc (0 : ℝ) 4000 := ⟨s.coe_nonneg, by exact_mod_cast hs.trans ht⟩
      have Rs := R.restrict (show (s : ℝ) ≤ t by exact_mod_cast hs)
      rcases c with ⟨i, j⟩ | (⟨i, j⟩ | i)
      · exact strong_all_upper Q hs4 hstage Rs i j
      · change - (G).W s i j < 401 / 100
        linarith only [strong_lower_face Q hs4 hstage Rs i j]
      · change (if 2 ≤ i.val then (G).x s i else 0) < 1 / 100
        split_ifs with hi
        · have hh := (strong_box_facts Q hs4 hstage Rs).1 s ⟨s.coe_nonneg, le_rfl⟩ i hi
          exact hh.1.trans_lt (by norm_num [innovationAllowance, deliveryAmplitude])
        · norm_num)
  exact strong_box_of_faces (fun s hs c ↦ (hall s hs c).le)

end
end MindFormal.A617PaperConsumers.Formation
