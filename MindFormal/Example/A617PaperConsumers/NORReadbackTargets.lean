import MindFormal.Example.A617PaperConsumers.NORTargets

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Moving.NOR
noncomputable section
open Set
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem readback_card {N : ℕ} (hN : 5 ≤ N) (a : Bool) :
    1 ≤ (readbackSet hN a).card ∧ (readbackSet hN a).card ≤ 2 := by
  by_cases ha : a ∧ 7 ≤ N
  · let l : Fin N := ⟨5, by omega⟩
    let r : Fin N := ⟨6, by omega⟩
    have he : readbackSet hN a = {l, r} := by
      ext i
      simp [readbackSet, ha, l, r, Fin.ext_iff]
    rw [he]
    have hne : l ≠ r := by intro he; have := congrArg Fin.val he; norm_num [l, r] at this
    simp [hne]
  · simp [readbackSet, ha]

theorem readback_sum {N : ℕ} (hN : 5 ≤ N) (U : ℝ) (a : Bool) :
    (∑ i, readbackDisplay hN U a i) = (readbackSet hN a).card * U := by
  simp [readbackDisplay]

theorem readback_sum_bounds {N : ℕ} (hN : 5 ≤ N) {U : ℝ} (hU : 0 ≤ U) (a : Bool) :
    U ≤ (∑ i, readbackDisplay hN U a i) ∧ (∑ i, readbackDisplay hN U a i) ≤ 2 * U := by
  have hc := readback_card hN a
  have hcl : (1 : ℝ) ≤ (readbackSet hN a).card := by exact_mod_cast hc.1
  have hcu : ((readbackSet hN a).card : ℝ) ≤ 2 := by exact_mod_cast hc.2
  rw [readback_sum]
  constructor <;> nlinarith

theorem readback_pool_error {N : ℕ} (hN : 5 ≤ N) {U : ℝ}
    (a : Bool) (J : Fin N → ℝ)
    (hp : ∀ i, |J i - readbackDisplay hN U a i| ≤ ((12 / 1000) / N) * U) :
    |(∑ i, J i) - (∑ i, readbackDisplay hN U a i)| ≤ (12 / 1000) * U := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  rw [ ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum fun i _ ↦ hp i).trans_eq
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem readback_coordinate_error {N : ℕ} (hN : 5 ≤ N) {U : ℝ} (hU : 0 ≤ U)
    (a : Bool) (J : Fin N → ℝ)
    (hp : ∀ i, |J i - readbackDisplay hN U a i| ≤ ((12 / 1000) / N) * U) (i : Fin N) :
    |J i - readbackDisplay hN U a i| ≤ (24 / 10000) * U := by
  have hn : (5 : ℝ) ≤ N := by exact_mod_cast hN
  exact (hp i).trans (mul_le_mul_of_nonneg_right
    ((div_le_iff₀ (by linarith : (0 : ℝ) < N)).mpr (by linarith)) hU)

theorem readback_target_correct {N : ℕ} (hN : 5 ≤ N) {U : ℝ} (hU : 600 ≤ U)
    (a : Bool) (J : Fin N → ℝ) (hJ : 0 ≤ J)
    (hp : ∀ i, |J i - readbackDisplay hN U a i| ≤ ((12 / 1000) / N) * U)
    (i : Fin N) (hi : i ∈ readbackSet hN a) :
    (37 / 100 : ℝ) < normalizedTarget 1 (1 / 10) J i := by
  have htot := abs_le.mp (readback_pool_error hN a J hp)
  have hsum := readback_sum_bounds hN (show 0 ≤ U by linarith) a
  have hc := abs_le.mp (readback_coordinate_error hN (show 0 ≤ U by linarith) a J hp i)
  simp only [readbackDisplay, ite_eq_left hi] at hc
  have hnum : (47 / 100 : ℝ) * pool 1 J < J i := by dsimp [pool]; linarith
  have hh := (lt_div_iff₀ (pool_pos 1 J (by norm_num) hJ)).mpr hnum
  exact lt_of_lt_of_le (by linarith) (le_max_left _ _)

theorem readback_target_hidden {N : ℕ} (hN : 5 ≤ N) {U : ℝ} (hU : 600 ≤ U)
    (a : Bool) (J : Fin N → ℝ) (hJ : 0 ≤ J)
    (hp : ∀ i, |J i - readbackDisplay hN U a i| ≤ ((12 / 1000) / N) * U)
    (i : Fin N) (hi : i ∉ readbackSet hN a) :
    normalizedTarget 1 (1 / 10) J i = 0 := by
  have htot := abs_le.mp (readback_pool_error hN a J hp)
  have hsum := readback_sum_bounds hN (show 0 ≤ U by linarith) a
  have hc := abs_le.mp (readback_coordinate_error hN (show 0 ≤ U by linarith) a J hp i)
  simp only [readbackDisplay, ite_eq_right hi, sub_zero] at hc
  have hnum : J i < (1 / 10 : ℝ) * pool 1 J := by dsimp [pool]; linarith
  apply max_eq_right
  have hh := (div_lt_iff₀ (pool_pos 1 J (by norm_num) hJ)).mpr hnum
  linarith

end
end MindFormal.A617PaperConsumers.Moving.NOR
