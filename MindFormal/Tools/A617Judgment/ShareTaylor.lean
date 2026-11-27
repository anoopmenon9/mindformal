import Mathlib
set_option linter.style.header false

namespace MindFormal.A617Judgment.ShareTaylor
noncomputable section
open scoped BigOperators
variable {N : ℕ}

def total (σ : ℝ) (z : Fin N → ℝ) : ℝ := σ+∑ i, z i
def differential (σ : ℝ) (z d : Fin N → ℝ) (i : Fin N) : ℝ :=
  (d i-z i/total σ z*(∑ j, d j))/total σ z

theorem total_ge {σ : ℝ} {z : Fin N → ℝ} (hz : ∀ i, 0 ≤ z i) : σ ≤ total σ z := by
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hz i)

theorem total_coord {σ : ℝ} (hσ : 0 < σ) {z : Fin N → ℝ}
    (hz : ∀ i, 0 ≤ z i) (i : Fin N) : z i ≤ total σ z := by
  have h := Finset.single_le_sum (s := Finset.univ) (fun j _ ↦ hz j) (Finset.mem_univ i)
  exact h.trans (le_add_of_nonneg_left hσ.le)

theorem sum_bound {D : ℝ} (d : Fin N → ℝ) (hd : ∀ i, |d i| ≤ D) :
    |∑ i, d i| ≤ (N : ℝ)*D := by
  calc
    _ ≤ ∑ i, |d i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin N, D := Finset.sum_le_sum fun i _ ↦ hd i
    _ = _ := by simp

theorem differential_bound {σ D : ℝ} (hσ : 0 < σ) (hD : 0 ≤ D)
    (z d : Fin N → ℝ) (hz : ∀ i, 0 ≤ z i) (hd : ∀ i, |d i| ≤ D) (i : Fin N) :
    |differential σ z d i| ≤ ((N : ℝ)+1)*D/σ := by
  have hP : 0 < total σ z := hσ.trans_le (total_ge hz)
  have hratio : 0 ≤ z i/total σ z := div_nonneg (hz i) hP.le
  have hratio1 : z i/total σ z ≤ 1 := (div_le_one hP).mpr (total_coord hσ hz i)
  have hnum : |d i-z i/total σ z*(∑ j, d j)| ≤ ((N : ℝ)+1)*D := by
    calc
      _ ≤ |d i|+|z i/total σ z*(∑ j, d j)| := abs_sub _ _
      _ = |d i|+(z i/total σ z)*|∑ j, d j| := by rw [abs_mul,abs_of_nonneg hratio]
      _ ≤ D+1*((N : ℝ)*D) := by
        exact add_le_add (hd i) (mul_le_mul hratio1 (sum_bound d hd) (abs_nonneg _) zero_le_one)
      _ = _ := by ring
  rw [differential,abs_div,abs_of_pos hP]
  exact (div_le_div_of_nonneg_right hnum hP.le).trans
    (div_le_div_of_nonneg_left (by positivity) hσ (total_ge hz))

/-- An exact rational identity supplies the quadratic pooled-share error.
No second-derivative bound or response conclusion is assumed. -/
theorem remainder_bound {σ D : ℝ} (hσ : 0 < σ) (hD : 0 ≤ D)
    (z w : Fin N → ℝ) (hz : ∀ i, 0 ≤ z i) (hw : ∀ i, 0 ≤ w i)
    (hd : ∀ i, |w i - z i| ≤ D) (i : Fin N) :
    |w i/total σ w-z i/total σ z-differential σ z (w-z) i| ≤
      (N : ℝ)*((N : ℝ)+1)*D^2/σ^2 := by
  have hP : 0 < total σ z := hσ.trans_le (total_ge hz)
  have hQ : 0 < total σ w := hσ.trans_le (total_ge hw)
  have hsum : total σ w=total σ z+∑ j, (w-z) j := by
    simp only [total,Pi.sub_apply,Finset.sum_sub_distrib]
    ring
  have he : w i/total σ w-z i/total σ z-differential σ z (w-z) i =
      -((∑ j, (w-z) j)/total σ w)*differential σ z (w-z) i := by
    unfold differential
    simp only [Pi.sub_apply]
    have hsum' : total σ w=total σ z+∑ j, (w j-z j) := hsum
    field_simp [ne_of_gt hP,ne_of_gt hQ]
    rw [hsum']
    ring
  have hS : |∑ j, (w-z) j|/total σ w ≤ (N : ℝ)*D/σ :=
    (div_le_div_of_nonneg_right (sum_bound (w-z) hd) hQ.le).trans
      (div_le_div_of_nonneg_left (by positivity) hσ (total_ge hw))
  calc
    _ = (|∑ j, (w-z) j|/total σ w)*|differential σ z (w-z) i| := by
      rw [he,abs_mul,abs_neg,abs_div,abs_of_pos hQ]
    _ ≤ ((N : ℝ)*D/σ)*(((N : ℝ)+1)*D/σ) :=
      mul_le_mul hS (differential_bound hσ hD z (w-z) hz hd i) (abs_nonneg _)
        (by positivity)
    _ = _ := by ring

end
end MindFormal.A617Judgment.ShareTaylor
