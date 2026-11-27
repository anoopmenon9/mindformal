/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Tools.ActivityConvolution

/-! Full signed rows, both mixed writers, and finite affine trace banks. -/
namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory
open scoped BigOperators

variable {C Λ : Type*} [Fintype C] [Fintype Λ]

def mixedWriter (M β c e x W prediction : ℝ) : ℝ :=
  M * ((1 - β) * c * (e - prediction) + β * x * (c - W))

theorem mixed_writer_bound {M β P E X W : ℝ}
    (hM : 0 ≤ M) (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hP : 0 ≤ P) (hX : 0 ≤ X) (hW : 0 ≤ W)
    (c e x w : ℝ) (row activity : C → ℝ)
    (hc : |c| ≤ P) (he : |e| ≤ E) (hx : |x| ≤ X) (hw : |w| ≤ W)
    (hrow : ∀ j, |row j| ≤ W) (ha : ∀ j, |activity j| ≤ X) :
    |mixedWriter M β c e x w (∑ j, row j * activity j)| ≤
      M * ((1 - β) * P * (E + Fintype.card C * W * X) + β * X * (P + W)) := by
  have hp : |∑ j, row j * activity j| ≤ Fintype.card C * W * X := by
    calc
      _ ≤ ∑ j, |row j * activity j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : C, W * X := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (hrow j) (ha j) (abs_nonneg _) hW
      _ = _ := by simp; ring
  have he' : |e - ∑ j, row j * activity j| ≤ E + Fintype.card C * W * X :=
    (abs_sub _ _).trans (add_le_add he hp)
  have hw' : |c - w| ≤ P + W := (abs_sub _ _).trans (add_le_add hc hw)
  unfold mixedWriter
  rw [abs_mul, abs_of_nonneg hM]
  apply mul_le_mul_of_nonneg_left _ hM
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hβ,
    abs_of_nonneg (sub_nonneg.mpr hβ1)]
  exact add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hβ1)) he'
      (abs_nonneg _) (mul_nonneg (sub_nonneg.mpr hβ1) hP))
    (mul_le_mul (mul_le_mul_of_nonneg_left hx hβ) hw' (abs_nonneg _)
      (mul_nonneg hβ hX))

/-- The complete row error retains every signed entering link and sender.
The affine residue constant and fixed external drive cancel algebraically. -/
theorem affine_raw_input_error (e Γ : ℝ) (γ : Λ → ℝ)
    (r rstar δr : Λ → ℝ) (W Wstar x xstar δx : C → ℝ) {δW : ℝ}
    (hδW : 0 ≤ δW) (hxstar : ∀ j, 0 ≤ xstar j)
    (hr : ∀ l, |r l - rstar l| ≤ δr l)
    (hw : ∀ j, |W j - Wstar j| ≤ δW)
    (hx : ∀ j, |x j - xstar j| ≤ δx j) :
    |(e + Γ + ∑ l, γ l * r l) + (∑ j, W j * x j) -
      ((e + Γ + ∑ l, γ l * rstar l) + (∑ j, Wstar j * xstar j))| ≤
      (∑ l, |γ l| * δr l) + (∑ j, |Wstar j| * δx j) +
        δW * ∑ j, (xstar j + δx j) := by
  have hdx (j : C) : 0 ≤ δx j := (abs_nonneg _).trans (hx j)
  have hxa (j : C) : |x j| ≤ xstar j + δx j := by
    have hh := abs_add_le (x j - xstar j) (xstar j)
    rw [sub_add_cancel, abs_of_nonneg (hxstar j)] at hh
    linarith [hx j]
  have hlink (j : C) : |W j * x j - Wstar j * xstar j| ≤
      |Wstar j| * δx j + δW * (xstar j + δx j) := by
    rw [show W j * x j - Wstar j * xstar j =
      Wstar j * (x j - xstar j) + (W j - Wstar j) * x j by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _))
      (mul_le_mul (hw j) (hxa j) (abs_nonneg _) hδW)
  have hre : |(∑ l, γ l * r l) - ∑ l, γ l * rstar l| ≤ ∑ l, |γ l| * δr l := by
    rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro l _
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (hr l) (abs_nonneg _)
  have hwe : |(∑ j, W j * x j) - ∑ j, Wstar j * xstar j| ≤
      (∑ j, |Wstar j| * δx j) + δW * ∑ j, (xstar j + δx j) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hlink j)
  rw [show (e + Γ + ∑ l, γ l * r l) + (∑ j, W j * x j) -
      ((e + Γ + ∑ l, γ l * rstar l) + (∑ j, Wstar j * xstar j)) =
      ((∑ l, γ l * r l) - ∑ l, γ l * rstar l) +
        ((∑ j, W j * x j) - ∑ j, Wstar j * xstar j) by ring]
  exact (abs_add_le _ _).trans (by linarith [hre, hwe])

theorem linear_presence_bound (γ R r : Λ → ℝ)
    (hγ : ∀ l, 0 ≤ γ l) (hr : ∀ l, 0 ≤ r l ∧ r l ≤ R l) :
    |∑ l, γ l * r l| ≤ ∑ l, γ l * R l := by
  rw [abs_of_nonneg (Finset.sum_nonneg fun l _ ↦ mul_nonneg (hγ l) (hr l).1)]
  exact Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (hr l).2 (hγ l)

end
end MindFormal.A716RecallConsumers
