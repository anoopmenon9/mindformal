import MindFormal.Example.A617PaperConsumers.NORArithmetic
import MindFormal.Example.PageBankTargets

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Moving.NOR
noncomputable section
open Set
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def label {N : ℕ} (hN : 5 ≤ N) (i : Fin 3) : Fin N := i.castLE (by omega)

def display {N : ℕ} (hN : 5 ≤ N) (U : ℝ) (a b : Bool) (i : Fin N) : ℝ :=
  (if i = label hN 0 then (if a then 10 * U else 0) else 0) +
  (if i = label hN 1 then (if b then 10 * U else 0) else 0) +
  (if i = label hN 2 then U else 0)

def correct {N : ℕ} (hN : 5 ≤ N) (a b : Bool) (i : Fin N) : Prop :=
  ∃ j : Fin 3, label hN j = i ∧ PageBank.correct a b j

/-- Two pre-existing literal receivers follow an accepting final mark.
Without those receivers, and on refusal, the spacer is the gate content. -/
def readbackSet {N : ℕ} (hN : 5 ≤ N) (accept : Bool) : Finset (Fin N) :=
  if accept ∧ 7 ≤ N then Finset.univ.filter (fun i ↦ i.val = 5 ∨ i.val = 6)
  else {label hN 2}

def readbackDisplay {N : ℕ} (hN : 5 ≤ N) (U : ℝ) (accept : Bool) (i : Fin N) : ℝ :=
  if i ∈ readbackSet hN accept then U else 0

theorem readback_nonnegative {N : ℕ} (hN : 5 ≤ N) {U : ℝ} (hU : 0 ≤ U)
    (a : Bool) : 0 ≤ readbackDisplay hN U a := by
  intro i; dsimp [readbackDisplay]; split_ifs <;> positivity

theorem readback_at_port {N : ℕ} (hN : 5 ≤ N) (U : ℝ) (a : Bool) (b : Fin 2) :
    readbackDisplay hN U a (port hN b) = 0 := by
  by_cases ha : a ∧ 7 ≤ N <;> fin_cases b <;>
    simp [readbackDisplay, readbackSet, ha, port, label, Fin.ext_iff]

theorem readback_le {N : ℕ} (hN : 5 ≤ N) {U : ℝ} (hU : 0 ≤ U)
    (a : Bool) (i : Fin N) : readbackDisplay hN U a i ≤ U := by
  dsimp [readbackDisplay]; split_ifs <;> linarith

theorem correct_exists {N : ℕ} (hN : 5 ≤ N) (a b : Bool) :
    ∃ i, correct hN a b i := by
  obtain ⟨j, hj⟩ := PageBank.correct_exists a b
  exact ⟨label hN j, j, rfl, hj⟩

theorem correct_decodes {N : ℕ} (hN : 5 ≤ N) (a b : Bool) (i : Fin N)
    (hi : correct hN a b i) : (i == label hN 2) = !(a || b) := by
  obtain ⟨j, rfl, hj⟩ := hi
  have he : (label hN j == label hN 2) = (j == 2) := by fin_cases j <;> rfl
  rw [he]
  exact PageBank.correct_decodes a b j hj

theorem display_sum {N : ℕ} (hN : 5 ≤ N) (U : ℝ) (a b : Bool) :
    (∑ i, display hN U a b i) = (if a then 10 * U else 0) + (if b then 10 * U else 0) + U := by
  simp [display, Finset.sum_add_distrib]

theorem display_nonneg {N : ℕ} (hN : 5 ≤ N) {U : ℝ} (hU : 0 ≤ U) (a b : Bool) :
    0 ≤ display hN U a b := by
  intro i
  dsimp [display]
  split_ifs <;> positivity

/-- Dimension-scaled coordinate error gives a total-pool error of .012U.
All unused literal and primary coordinates remain in this sum. -/
theorem pool_error {N : ℕ} (hN : 5 ≤ N) {U : ℝ} (a b : Bool)
    (J : Fin N → ℝ)
    (hp : ∀ i, |J i - display hN U a b i| ≤ ((12 / 1000) / N) * U) :
    |(∑ i, J i) - (∑ i, display hN U a b i)| ≤ (12 / 1000) * U := by
  have hn0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  rw [ ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum fun i _ ↦ hp i).trans_eq
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem coordinate_error {N : ℕ} (hN : 5 ≤ N) {U : ℝ} (hU : 0 ≤ U) (a b : Bool)
    (J : Fin N → ℝ)
    (hp : ∀ i, |J i - display hN U a b i| ≤ ((12 / 1000) / N) * U) (i : Fin N) :
    |J i - display hN U a b i| ≤ (24 / 10000) * U := by
  have hn : (5 : ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : 0 < (N : ℝ) := by linarith
  exact (hp i).trans (mul_le_mul_of_nonneg_right
    ((div_le_iff₀ hn0).mpr (by linarith)) hU)

/-- CO1.20--21's three cases, for the full N-content normalization pool. -/
theorem gate_target_correct {N : ℕ} (hN : 5 ≤ N) {U : ℝ} (hU : 600 ≤ U)
    (a b : Bool) (J : Fin N → ℝ) (hJ : 0 ≤ J)
    (hp : ∀ i, |J i - display hN U a b i| ≤ ((12 / 1000) / N) * U)
    (i : Fin N) (hi : correct hN a b i) :
    (37 / 100 : ℝ) < normalizedTarget 1 (1 / 10) J i := by
  have htot := abs_le.mp (pool_error hN a b J hp)
  rw [display_sum] at htot
  have hc := abs_le.mp (coordinate_error hN (show 0 ≤ U by linarith) a b J hp i)
  obtain ⟨j, rfl, hj⟩ := hi
  have hnum : (47 / 100 : ℝ) * pool 1 J < J (label hN j) := by
    cases a <;> cases b <;> fin_cases j <;> norm_num [PageBank.correct] at hj <;>
      norm_num [display, label, pool] at hc htot ⊢ <;> linarith
  have hh := (lt_div_iff₀ (pool_pos 1 J (by norm_num) hJ)).mpr hnum
  exact lt_of_lt_of_le (by linarith) (le_max_left _ _)

theorem gate_target_wrong {N : ℕ} (hN : 5 ≤ N) {U : ℝ} (hU : 600 ≤ U)
    (a b : Bool) (J : Fin N → ℝ) (hJ : 0 ≤ J)
    (hp : ∀ i, |J i - display hN U a b i| ≤ ((12 / 1000) / N) * U)
    (i : Fin N) (hi : ¬correct hN a b i) :
    normalizedTarget 1 (1 / 10) J i = 0 := by
  have htot := abs_le.mp (pool_error hN a b J hp)
  rw [display_sum] at htot
  have hc := abs_le.mp (coordinate_error hN (show 0 ≤ U by linarith) a b J hp i)
  have hnum : J i < (1 / 10 : ℝ) * pool 1 J := by
    by_cases h0 : i = label hN 0
    · subst i
      have hbad : ¬PageBank.correct a b 0 := fun h ↦ hi ⟨0, rfl, h⟩
      cases a <;> cases b <;> norm_num [PageBank.correct] at hbad <;>
        norm_num [display, label, pool] at hc htot ⊢ <;> linarith
    · by_cases h1 : i = label hN 1
      · subst i
        have hbad : ¬PageBank.correct a b 1 := fun h ↦ hi ⟨1, rfl, h⟩
        cases a <;> cases b <;> norm_num [PageBank.correct] at hbad <;>
          norm_num [display, label, pool] at hc htot ⊢ <;> linarith
      · by_cases h2 : i = label hN 2
        · subst i
          have hbad : ¬PageBank.correct a b 2 := fun h ↦ hi ⟨2, rfl, h⟩
          cases a <;> cases b <;> norm_num [PageBank.correct] at hbad <;>
            norm_num [display, label, pool] at hc htot ⊢ <;> linarith
        · simp only [display, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2,
            add_zero, sub_zero] at hc
          cases a <;> cases b <;> norm_num [pool] at htot ⊢ <;> linarith
  apply max_eq_right
  have hh := (div_lt_iff₀ (pool_pos 1 J (by norm_num) hJ)).mpr hnum
  linarith

theorem header_target {N : ℕ} (hN : 5 ≤ N) {U : ℝ} (hU : 600 ≤ U)
    (J : Fin N → ℝ) (hJ : 0 ≤ J)
    (hp : ∀ i, |J i - display hN U false false i| ≤ ((12 / 1000) / N) * U) :
    (88 / 100 : ℝ) < normalizedTarget 1 (1 / 10) J (label hN 2) := by
  have htot := abs_le.mp (pool_error hN false false J hp)
  rw [display_sum] at htot
  have hc := abs_le.mp (coordinate_error hN (show 0 ≤ U by linarith)
    false false J hp (label hN 2))
  have hnum : (98 / 100 : ℝ) * pool 1 J < J (label hN 2) := by
    norm_num [display, label, pool] at hc htot ⊢
    linarith
  have hh := (lt_div_iff₀ (pool_pos 1 J (by norm_num) hJ)).mpr hnum
  exact lt_of_lt_of_le (by linarith) (le_max_left _ _)

end
end MindFormal.A617PaperConsumers.Moving.NOR
