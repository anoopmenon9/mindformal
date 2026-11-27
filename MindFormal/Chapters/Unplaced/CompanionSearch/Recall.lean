/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.CompanionSearch.RecallMargins
import MindTag

/-! The same signed native writer can preserve settings during detail replacement. -/
namespace MindFormal.CompanionSearch
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory CompanionAttention
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Under the printed complete signed binding and omission conditions, the full native II
difference satisfies 22.1 over all measurable recall episodes and gaps. On the very same run
and horizon every setting connection retains any initial excess beyond its complete drift and
original-innovation bill. A positive final detail bound certifies replacement while those
setting links survive. All relations, values, traces, world and IV/V clocks continue; no
desired acquisition or endpoint is supplied. -/
@[clause "05.22" 4]
theorem result_05_22_4 (floor : A674GeneralNoise.FloorOnly E) :
    ∀ᵐ ω ∂μ, ∀ k a (H : ℝ≥0), H ≤ (E.equations.window k).time ω →
      ∀ (e d c : Fin (N a)) (S : Set ℝ), MeasurableSet S →
      ∀ aLo pLo pHi wHi error prediction inactive mLo gaps be bd : ℝ,
      (∀ u ∈ Icc (0 : ℝ) H, u ∈ S →
        BindingEnclosure E a ω e c u.toNNReal u.toNNReal aLo pLo pHi wHi error mLo) →
      (∀ u ∈ Icc (0 : ℝ) H, u ∈ S →
        OmissionEnclosure E a ω d c u.toNNReal u.toNNReal pLo pHi prediction inactive mLo) →
      -gaps ≤ (∫ u in (0 : ℝ)..H, Sᶜ.indicator (fun v ↦
        writer E a ω v.toNNReal (.inl (e, c)) - writer E a ω v.toNNReal (.inl (d, c))) u) →
      |innovation E k a (.inl (e, c)) ω H - innovation E k a (.inl (e, c)) ω 0| ≤ be →
      |innovation E k a (.inl (d, c)) ω H - innovation E k a (.inl (d, c)) ω 0| ≤ bd →
      let bill := mLo *
        (bindingMargin (E.observed.member a).β aLo pLo pHi wHi error +
          omissionMargin (E.observed.member a).β pLo pHi prediction inactive) *
        (∫ u in (0 : ℝ)..H, S.indicator (fun _ ↦ (1 : ℝ)) u) - be - bd - gaps
      (mindRelation (E.observed.path a 0 ω) e c - mindRelation (E.observed.path a 0 ω) d c +
          bill ≤ mindRelation (E.observed.path a H ω) e c -
            mindRelation (E.observed.path a H ω) d c) ∧
      (∀ (i j : Fin (N a)) (F b threshold : ℝ),
        (∀ u ∈ Icc (0 : ℝ) H, |writer E a ω u.toNNReal (.inl (i, j))| ≤ F) →
        |innovation E k a (.inl (i, j)) ω H - innovation E k a (.inl (i, j)) ω 0| ≤ b →
        threshold + F * H + b ≤ mindRelation (E.observed.path a 0 ω) i j →
        threshold ≤ mindRelation (E.observed.path a H ω) i j) := by
  exact native_recall_bank E floor

end
end MindFormal.CompanionSearch
