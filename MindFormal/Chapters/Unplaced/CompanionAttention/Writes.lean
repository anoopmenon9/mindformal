/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindTag
import MindFormal.Run.CompanionAttention.WriteBounds

/-! B, O, W and finite retention for arbitrary complete native episodes.
The enclosures concern the full changing state and actual drive and gain.
The episode itself is a printed premise, not an asserted construction. -/

namespace MindFormal.CompanionAttention
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- 04.17.1: the complete signed II writer under B yields W, with the
original relation innovation charged once on the native writing interval. -/
@[clause "04.17" 1]
theorem result_04_17_1 (floor : A674GeneralNoise.FloorOnly E) :
    ∀ᵐ ω ∂μ, ∀ k a (H : ℝ≥0), H ≤ (E.equations.window k).time ω →
      ∀ (i j : Fin (N a)) (s t : ℝ≥0), s ≤ t → t ≤ H →
      ∀ aLo pLo pHi wHi error mLo b : ℝ,
      BindingEnclosure E a ω i j s t aLo pLo pHi wHi error mLo →
      |innovation E k a (.inl (i, j)) ω t - innovation E k a (.inl (i, j)) ω s| ≤ b →
      mLo * bindingMargin (E.observed.member a).β aLo pLo pHi wHi error *
          ((t : ℝ) - s) - b ≤
        mindRelation (E.observed.path a t ω) i j - mindRelation (E.observed.path a s ω) i j :=
  native_binding E floor

/-- 04.17.2: a zero-drive receiver with positive full prediction loses its
cue relation under O, retaining both signed II terms and its original noise. -/
@[clause "04.17" 2]
theorem result_04_17_2 (floor : A674GeneralNoise.FloorOnly E) :
    ∀ᵐ ω ∂μ, ∀ k a (H : ℝ≥0), H ≤ (E.equations.window k).time ω →
      ∀ (i j : Fin (N a)) (s t : ℝ≥0), s ≤ t → t ≤ H →
      ∀ pLo pHi prediction inactive mLo b : ℝ,
      OmissionEnclosure E a ω i j s t pLo pHi prediction inactive mLo →
      |innovation E k a (.inl (i, j)) ω t - innovation E k a (.inl (i, j)) ω s| ≤ b →
      mLo * omissionMargin (E.observed.member a).β pLo pHi prediction inactive *
          ((t : ℝ) - s) - b ≤
        mindRelation (E.observed.path a s ω) i j - mindRelation (E.observed.path a t ω) i j :=
  native_omission E floor

/-- 04.17.3: either signed mark retains its earlier margin minus elapsed
time times the full II drift budget and one original innovation allowance.
A positive remaining margin gives the corresponding strict retained mark. -/
@[clause "04.17" 3]
theorem result_04_17_3 (floor : A674GeneralNoise.FloorOnly E) :
    ∀ᵐ ω ∂μ, ∀ k a (H : ℝ≥0), H ≤ (E.equations.window k).time ω →
      ∀ (i j : Fin (N a)) (s t : ℝ≥0), s ≤ t → t ≤ H → ∀ F b : ℝ,
      (∀ u ∈ Icc (s : ℝ) t, |writer E a ω u.toNNReal (.inl (i, j))| ≤ F) →
      |innovation E k a (.inl (i, j)) ω t - innovation E k a (.inl (i, j)) ω s| ≤ b →
      ∀ W₀ margin : ℝ,
      (margin ≤ mindRelation (E.observed.path a s ω) i j - W₀ →
        margin - (F * ((t : ℝ) - s) + b) ≤
          mindRelation (E.observed.path a t ω) i j - W₀) ∧
      (margin ≤ W₀ - mindRelation (E.observed.path a s ω) i j →
        margin - (F * ((t : ℝ) - s) + b) ≤
          W₀ - mindRelation (E.observed.path a t ω) i j) := by
  filter_upwards [native_retention E floor]
    with ω he k a H hH i j s t hst ht F b hd hn W₀ margin
  have hb := abs_le.mp (he k a H hH i j s t hst ht F b hd hn)
  constructor <;> intro hm <;> linarith [hb.1, hb.2]

end
end MindFormal.CompanionAttention
