import MindFormal.Example.A617PaperConsumers.FormationSmallQuietReads

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def other (i : Fin 2) : Fin 2 := ⟨1 - i.val, by omega⟩

theorem other_ne (i : Fin 2) : other i ≠ i := by fin_cases i <;> decide

theorem pair_letter_sum (f : Fin 6 → ℝ) (i : Fin 2) :
    f 0 + f 1 = f (letter i) + f (letter (other i)) := by
  fin_cases i <;> norm_num [letter, other]
  all_goals ring

theorem prediction_diagonal_lower (W : Fin 6 → ℝ) (x : Fin 6 → ℝ) (i : Fin 2)
    {b z : ℝ} (_hb : 0 ≤ b) (hx : ∀ k, 0 ≤ x k)
    (ho : x (letter i) ≤ 301 / 1000) (hu : x (letter (other i)) ≤ z)
    (hout : ∀ k : Fin 6, 2 ≤ k.val → x k ≤ 2 * b)
    (hd : -(1 / 1000) ≤ W (letter i))
    (hw : ∀ k, |W k| ≤ 401 / 100) :
    -(1 / 1000) * (301 / 1000) - 401 / 100 * z - 4 * (401 / 100) * (2 * b) ≤
      ∑ k, W k * x k := by
  have hdiag := mul_le_mul_of_nonneg_right hd (hx (letter i))
  have hother := mul_le_mul_of_nonneg_right (abs_le.mp (hw (letter (other i)))).1
    (hx (letter (other i)))
  have hquiet (k : Fin 6) (hk : 2 ≤ k.val) :
      -(401 / 100) * (2 * b) ≤ W k * x k := by
    have hh := mul_le_mul_of_nonneg_right (abs_le.mp (hw k)).1 (hx k)
    linarith only [hh, hout k hk]
  rw [sum_six]
  have h2 := hquiet 2 (by norm_num)
  have h3 := hquiet 3 (by norm_num)
  have h4 := hquiet 4 (by norm_num)
  have h5 := hquiet 5 (by norm_num)
  fin_cases i <;> norm_num [letter, other] at ho hu hdiag hother <;>
    linarith only [ho, hu, hdiag, hother, h2, h3, h4, h5]

variable {Ω : Type*} [MeasurableSpace Ω]
    {B : EquationGround Ω Coord} {hB : CompletedEquationGround B}
    {stage : Fin 3} {w : Word} {ω : Ω} (Q : Tube B hB stage w ω)
local notation "G" => fixedPath B hB stage w ω
include Q

theorem aperture_input (j : Fin w.1.val) {t : ℝ}
    (ht : t ∈ Icc (aperture j.val) (aperture j.val + 3 / 10)) (i : Fin 2) :
    (G).input t (letter i) = if i = w.2 j then 1 / 2 else 0 := by
  have hab := aperture_bounds w j
  rw [Q.input t ⟨(by norm_num [ready] : (0 : ℝ) ≤ ready).trans (hab.1.trans ht.1),
    ht.2.trans hab.2⟩]
  have he : letter i = letter (w.2 j) ↔ i = w.2 j := by
    constructor
    · intro h; exact Fin.ext (congrArg (fun k : Fin 6 ↦ k.val) h)
    · exact congrArg letter
  simpa only [he] using (received_aperture deliveryAmplitude (1 / 10000) stage w j
    (t, actionPast t (nativeActionHistory ((G).native horizon false))) ht (letter i) i.isLt)

theorem small_offered_load (hs : stage ≠ 1) (j : Fin w.1.val) {t z : ℝ}
    (ht : t ∈ Icc (aperture j.val) (aperture j.val + 3 / 10))
    (hu : (G).x t (letter (other (w.2 j))) ≤ z) :
    1 / 2 - (1 / 1000) * (301 / 1000) - 401 / 100 * z -
      4 * (401 / 100) * (2 * innovationAllowance) ≤ (G).J t (letter (w.2 j)) := by
  have hab := aperture_bounds w j
  have htq : t ∈ Icc ready (horizon : ℝ) := ⟨hab.1.trans ht.1, ht.2.trans hab.2⟩
  have htH : t ∈ Icc (0 : ℝ) horizon :=
    ⟨(by norm_num [ready] : (0 : ℝ) ≤ ready).trans htq.1, htq.2⟩
  have R := small_complete_query Q hs htq
  have hout := (box_outside Q htH R.global).2 t ⟨htH.1, le_rfl⟩
  have hsum := R.total t ⟨htq.1, le_rfl⟩
  rw [pair_letter_sum _ (w.2 j)] at hsum
  have hown : (G).x t (letter (w.2 j)) ≤ 301 / 1000 := by
    have hn := (Q.caps t htH (letter (other (w.2 j)))).1.1
    linarith only [hsum, hn]
  have hp := prediction_diagonal_lower ((G).W t (letter (w.2 j))) ((G).x t) (w.2 j)
    allowance_pos.le (fun k ↦ (Q.caps t htH k).1.1) hown hu
    (fun k hk ↦ (hout k hk).1) (small_query_diagonal Q hs htq _ (w.2 j).isLt).le
    (R.global.absW t ⟨htH.1, le_rfl⟩ _)
  have hd := (drive_small_values delivery_pos.le ((G).input_nonneg t (letter (w.2 j)))
    ((G).pulse_mem t (letter (w.2 j))) ((G).v t (letter (w.2 j)))
    (Q.values t htH (letter (w.2 j)))).1
  have hq : 0 ≤ (G).pulse t (letter (w.2 j)) := by
    have hh := (G).pulse_mem t (letter (w.2 j))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hh
    rcases hh with hh | hh <;> simp [hh]
  rw [aperture_input Q j ht, ite_eq_left rfl] at hd
  have hr := (Q.caps t htH (letter (w.2 j))).2.1
  rw [raw_formula deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω]
  rw [aperture_input Q j ht, ite_eq_left rfl]
  apply le_trans ?_ (le_max_left _ _)
  linarith only [hp, hd, hq, hr]

end
end MindFormal.A617PaperConsumers.Formation
