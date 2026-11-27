/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic

/-! A finite nonnegative activity budget bounds the expected number above
a positive bar and its upper tail. Dependence between coordinates is unrestricted. -/

namespace MindFormal.CompanionBounds
noncomputable section
open Set MeasureTheory
open scoped BigOperators

variable {C Ω : Type*} [Fintype C] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The count, written as a real finite sum of indicator functions. -/
def numberAbove (X : C → Ω → ℝ) (α : ℝ) (ω : Ω) : ℝ :=
  ∑ i, {z | α ≤ X i z}.indicator (fun _ ↦ (1 : ℝ)) ω

omit [MeasurableSpace Ω] in
theorem numberAbove_eq_card (X : C → Ω → ℝ) (α : ℝ) (ω : Ω) :
    numberAbove X α ω = ((Finset.univ.filter (fun i ↦ α ≤ X i ω)).card : ℝ) := by
  classical
  simp [numberAbove, Set.indicator, Finset.sum_boole]

omit [MeasurableSpace Ω] in
theorem numberAbove_bounds (X : C → Ω → ℝ) {α : ℝ}
    (ω : Ω) (hX : ∀ i, 0 ≤ X i ω) :
    0 ≤ numberAbove X α ω ∧ numberAbove X α ω ≤ Fintype.card C ∧
      α * numberAbove X α ω ≤ ∑ i, X i ω := by
  classical
  have hi (i : C) : 0 ≤ {z | α ≤ X i z}.indicator (fun _ ↦ (1 : ℝ)) ω ∧
      {z | α ≤ X i z}.indicator (fun _ ↦ (1 : ℝ)) ω ≤ 1 ∧
      α * {z | α ≤ X i z}.indicator (fun _ ↦ (1 : ℝ)) ω ≤ X i ω := by
    by_cases h : α ≤ X i ω
    · simp [h]
    · simp [h, hX i]
  refine ⟨Finset.sum_nonneg (fun i _ ↦ (hi i).1), ?_, ?_⟩
  · simpa only [numberAbove, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ (hi i).2.1)
  · simpa only [numberAbove, Finset.mul_sum] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ (hi i).2.2)

theorem numberAbove_integrable (X : C → Ω → ℝ) (α : ℝ)
    (hX : ∀ i, Measurable (X i)) : Integrable (numberAbove X α) μ := by
  apply integrable_finsetSum
  intro i _
  exact (integrable_const (1 : ℝ)).indicator (measurableSet_le measurable_const (hX i))

/-- Only an actual first-moment budget and nonnegativity enter. -/
theorem expected_count_le (X : C → Ω → ℝ) {α U : ℝ} (hα : 0 < α)
    (hX : ∀ i, Measurable (X i)) (hi : ∀ i, Integrable (X i) μ)
    (h0 : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ X i ω) (hU : (∫ ω, ∑ i, X i ω ∂μ) ≤ U) :
    (∫ ω, numberAbove X α ω ∂μ) ≤ min (Fintype.card C : ℝ) (U / α) := by
  have hn := numberAbove_integrable (μ := μ) X α hX
  apply le_min
  · simpa using integral_mono_ae hn (integrable_const (Fintype.card C : ℝ))
      (h0.mono fun ω hω ↦ (numberAbove_bounds X ω hω).2.1)
  · apply (le_div_iff₀ hα).mpr
    rw [mul_comm, ← integral_const_mul]
    exact (integral_mono_ae (hn.const_mul α) (integrable_finsetSum _ (fun i _ ↦ hi i))
      (h0.mono fun ω hω ↦ (numberAbove_bounds X ω hω).2.2)).trans hU

/-- Markov's inequality for a count threshold, with the probability cap. -/
theorem count_tail_le (X : C → Ω → ℝ) {α U : ℝ} (hα : 0 < α)
    (hX : ∀ i, Measurable (X i)) (hi : ∀ i, Integrable (X i) μ)
    (h0 : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ X i ω) (hU : (∫ ω, ∑ i, X i ω ∂μ) ≤ U)
    (m : ℕ) (hm : 1 ≤ m) :
    μ.real {ω | (m : ℝ) ≤ numberAbove X α ω} ≤ min 1 (U / ((m : ℝ) * α)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (Nat.zero_lt_of_lt hm)
  apply le_min
  · exact measureReal_le_one
  · have he := (le_min_iff.mp (expected_count_le X hα hX hi h0 hU)).2
    have hb := mul_meas_ge_le_integral_of_nonneg
      (h0.mono fun ω hω ↦ (numberAbove_bounds X ω hω).1)
      (numberAbove_integrable (μ := μ) X α hX) (m : ℝ)
    apply (le_div_iff₀ (mul_pos hm0 hα)).mpr
    have he' := (le_div_iff₀ hα).mp he
    nlinarith

end
end MindFormal.CompanionBounds
