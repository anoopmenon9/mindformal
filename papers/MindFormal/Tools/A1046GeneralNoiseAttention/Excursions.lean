/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Tools.BoxNoise
set_option linter.style.header false
set_option linter.style.longLine false

/-! Finite simultaneous excursions for original predictable coefficients stopped at their
own stopping times. Coefficients can depend on the entire past, including the evolving mind.
There is no independence premise between rows and no uncharged localization exit. -/

namespace MindFormal.A1046GeneralNoiseAttention
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set ItoFiltration
open scoped NNReal

variable {Ω J D : Type*} [MeasurableSpace Ω] [Fintype J] [Fintype D]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
  {B : J → ℝ≥0 → Ω → ℝ}

/-- The simultaneous stopped innovation corridor has the same exponential price for
bounded predictable coefficients as for constant ones. No row independence is required. -/
theorem stopped_excursions (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    (f : D → J → Lp ℝ 2 (predMeasure ℱ μ H)) (τ : D → Ω → WithTop ℝ≥0)
    (hτ : ∀ d, IsStoppingTime ℱ (τ d)) (h G : D → ℝ)
    (hh : ∀ d, 0 < h d) (hG : ∀ d, 0 < G d)
    (hbound : ∀ d, ∀ᵐ z ∂predMeasure ℱ μ H, z ∈ stopSet (τ d) →
      ∑ j, (f d j z) ^ 2 ≤ G d ^ 2) :
    1 - ∑ d, 2 * Real.exp (-(h d ^ 2 / (2 * G d ^ 2 * H))) ≤
      μ.real {ω | ∀ d, ∀ t ≤ H,
        |stoppedProcess (itoVecCont B H (f d)) (τ d) t ω| < h d} := by
  classical
  let good := {ω | ∀ d, ∀ t ≤ H,
    |stoppedProcess (itoVecCont B H (f d)) (τ d) t ω| < h d}
  have hbad : μ.real goodᶜ ≤ ∑ d, 2 * Real.exp (-(h d ^ 2 / (2 * G d ^ 2 * H))) := by
    have hs : goodᶜ ⊆ ⋃ d, {ω | ∃ t ≤ H,
        h d ≤ |stoppedProcess (itoVecCont B H (f d)) (τ d) t ω|} := by
      intro ω hω
      simp only [good, mem_compl_iff, mem_ofPred_eq, not_forall, not_lt] at hω
      obtain ⟨d, t, ht, hh⟩ := hω
      exact mem_iUnion.mpr ⟨d, t, ht, hh⟩
    refine (measureReal_mono hs).trans ((measureReal_iUnion_fintype_le _).trans ?_)
    apply Finset.sum_le_sum
    intro d _
    simpa only [neg_div, mul_assoc] using
      itoVecCont_exp_stopped hB (f d) (hτ d) (hG d) (hbound d) H (hh d)
  have hsplit : 1 ≤ μ.real good + μ.real goodᶜ := by
    rw [← probReal_univ (μ := μ), ← union_compl_self good]
    exact measureReal_union_le _ _
  linarith

/-- Globally bounded coefficients are the same estimate with no localization exit. -/
theorem bounded_excursions (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    (f : D → J → Lp ℝ 2 (predMeasure ℱ μ H)) (h G : D → ℝ)
    (hh : ∀ d, 0 < h d) (hG : ∀ d, 0 < G d)
    (hbound : ∀ d, ∀ᵐ z ∂predMeasure ℱ μ H, ∑ j, (f d j z) ^ 2 ≤ G d ^ 2) :
    1 - ∑ d, 2 * Real.exp (-(h d ^ 2 / (2 * G d ^ 2 * H))) ≤
      μ.real {ω | ∀ d, ∀ t ≤ H, |itoVecCont B H (f d) t ω| < h d} := by
  have hb := stopped_excursions hB H f (fun _ _ ↦ ⊤)
    (fun _ t ↦ by simp) h G hh hG
    (fun d ↦ (hbound d).mono fun _ hz _ ↦ hz)
  simpa only [stoppedProcess_const_top] using hb

end
end MindFormal.A1046GeneralNoiseAttention
