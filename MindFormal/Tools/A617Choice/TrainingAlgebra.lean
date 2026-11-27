import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

set_option linter.style.header false

namespace MindFormal.A617Choice.Training
noncomputable section
open Finset
open scoped BigOperators

variable {I : Type*} [Fintype I] [Nonempty I]

def mean (v : I → ℝ) : ℝ := (∑ i, v i) / (Fintype.card I : ℝ)

theorem mean_const (a : ℝ) : mean (fun _ : I ↦ a) = a := by
  have hcard : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [mean, hcard]

omit [Nonempty I] in
theorem mean_add (v w : I → ℝ) : mean (fun i ↦ v i + w i) = mean v + mean w := by
  simp [mean, Finset.sum_add_distrib, add_div]

omit [Nonempty I] in
theorem mean_sub (v w : I → ℝ) : mean (fun i ↦ v i - w i) = mean v - mean w := by
  simp [mean, Finset.sum_sub_distrib, sub_div]

omit [Nonempty I] in
theorem mean_div (v : I → ℝ) (a : ℝ) : mean (fun i ↦ v i / a) = mean v / a := by
  unfold mean
  rw [ ← Finset.sum_div]
  ring

def bank (m c : ℝ) (dose : I → ℝ) (i : I) : ℝ :=
  m * mean dose + c * (dose i - mean dose)

def inverseDose (m c : ℝ) (v : I → ℝ) (i : I) : ℝ :=
  mean v / m + (v i - mean v) / c

/-- RT1.10's exact finite mean/contrast inverse, without identifying an
averaged-coefficient reference with the expectation of a coupled bank. -/
theorem inverse_bank {m c : ℝ} (hm : m ≠ 0) (hc : c ≠ 0) (v : I → ℝ) :
    mean (inverseDose m c v) = mean v / m ∧
      ∀ i, bank m c (inverseDose m c v) i = v i := by
  have hav : mean (inverseDose m c v) = mean v / m := by
    change mean (fun i ↦ mean v / m + (v i - mean v) / c) = mean v / m
    simp only [mean_add, mean_const, mean_div, mean_sub, sub_self,
      zero_div, add_zero]
  refine ⟨hav, fun i ↦ ?_⟩
  dsimp only [bank]
  rw [hav]
  dsimp only [inverseDose]
  field_simp
  ring

omit [Nonempty I] in
/-- The nonnegative-delivery condition is necessary and sufficient,
pointwise; on a finite catalogue this is the printed minimum test. -/
theorem inverse_nonnegative {m c : ℝ} (hm : 0 < m) (hc : 0 < c) (v : I → ℝ) (i : I) :
    0 ≤ inverseDose m c v i ↔ (1 - c / m) * mean v ≤ v i := by
  have hid : inverseDose m c v i * c = v i - (1 - c / m) * mean v := by
    dsimp only [inverseDose]
    field_simp
    ring
  rw [ ← mul_nonneg_iff_of_pos_right hc, hid, sub_nonneg]

omit [Fintype I] [Nonempty I] in
/-- Positive support/requirement profiles admit two strictly positive
target banks with the prescribed signed local requirement, using one
common positive drive floor and common positive read coefficients. -/
theorem positive_target_banks [Finite I] (z b : I → ℝ) (hz : ∀ i, 0 < z i) (hb : ∀ i, 0 < b i) :
    ∃ ε₀ γ : ℝ, 0 < ε₀ ∧ 0 < γ ∧
      ∀ i, ε₀ < z i ∧ 0 < b i - 1 + γ * (z i - ε₀) ∧
        1 - γ * (z i - ε₀) + (b i - 1 + γ * (z i - ε₀)) = b i := by
  let := Fintype.ofFinite I
  let S := ∑ i, 1 / z i
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ div_nonneg (by norm_num) (hz i).le
  let ε₀ := 1 / (1 + S)
  have he : 0 < ε₀ := by dsimp [ε₀]; positivity
  have hzi (i) : ε₀ < z i := by
    have hi : 1 / z i ≤ S := Finset.single_le_sum
      (f := fun j ↦ 1 / z j) (fun j _ ↦ div_nonneg (by norm_num) (hz j).le)
      (Finset.mem_univ i)
    have hh : 1 ≤ S * z i := (div_le_iff₀ (hz i)).mp hi
    dsimp [ε₀]
    exact (div_lt_iff₀ (by positivity)).2 (by nlinarith [hz i])
  let T := ∑ i, 1 / (z i - ε₀)
  have hT : 0 ≤ T := Finset.sum_nonneg fun i _ ↦
    div_nonneg (by norm_num) (sub_pos.mpr (hzi i)).le
  let γ := 1 + T
  refine ⟨ε₀, γ, he, by dsimp [γ]; positivity, fun i ↦ ⟨hzi i, ?_, by ring⟩⟩
  have hi : 1 / (z i - ε₀) ≤ T := Finset.single_le_sum (f := fun j ↦ 1 / (z j - ε₀))
    (fun j _ ↦ div_nonneg (by norm_num) (sub_pos.mpr (hzi j)).le) (Finset.mem_univ i)
  have hh : 1 ≤ T * (z i - ε₀) := (div_le_iff₀ (sub_pos.mpr (hzi i))).mp hi
  dsimp [γ]
  nlinarith [hb i, hzi i]

/-- RT1.11's exponential convolution, including the resonant branch. -/
def responseKernel (a b t : ℝ) : ℝ :=
  if a = b then t * Real.exp (-b * t)
  else (Real.exp (-b * t) - Real.exp (-a * t)) / (a - b)

theorem response_kernel_zero (a b : ℝ) : responseKernel a b 0 = 0 := by
  simp [responseKernel]

theorem response_kernel_derivative (a b t : ℝ) :
    HasDerivAt (responseKernel a b) (Real.exp (-b * t) - a * responseKernel a b t) t := by
  have ha := ((hasDerivAt_id t).const_mul (-a)).exp
  have hb := ((hasDerivAt_id t).const_mul (-b)).exp
  by_cases hab : a = b
  · subst b
    convert (hasDerivAt_id t).mul ha using 1
    · funext s; simp [responseKernel]
    · simp only [responseKernel, ite_true, id_eq]
      ring
  · convert (hb.sub ha).div_const (a - b) using 1
    · funext s; simp [responseKernel, hab]
    · simp only [responseKernel, ite_eq_right hab, id_eq]
      field_simp [sub_ne_zero.mpr hab]
      ring

end
end MindFormal.A617Choice.Training
