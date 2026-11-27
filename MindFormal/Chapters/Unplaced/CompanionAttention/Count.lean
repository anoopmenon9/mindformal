/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindTag
import MindFormal.Run.CompanionAttention.Count

/-! Native expected count advantage, with the exceptional paths charged. -/

namespace MindFormal.CompanionAttention
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- 04.29.4, ORDER L866. For the complete native experiment, the full
first-search activity, score, rival and original-noise certificate on G
and the separate conditional release margins give the literal focus
records and count advantage. The exceptional paths cost at most the
native refractory count cap. The stated probability and epsilon ratio
therefore give the displayed positive expectation of the count difference.
Neither a realized first winner nor its successful return count is
supplied as a premise; they are derived on G from those finite budgets. -/
@[clause "04.29" 4]
theorem result_04_29_4_L866 (a : A) (H : ℝ≥0) (i j : Fin (N a))
    (hlo : ∀ l, l = i ∨ l = j → (E.normal.range a).lower (.inr (.inl l)) = some 0)
    (hup : ∀ l, l = i ∨ l = j → (E.normal.range a).upper (.inr (.inl l)) = none)
    (G : Set Ω) (hG : MeasurableSet G) (z : ℝ) (Klo Khi Rlo Rhi : Fin (N a) → ℝ)
    (b d ε : ℝ)
    (hfirst : ∀ ω ∈ G, FirstCaptureBudget E a H ω i j z Klo Khi Rlo Rhi b d)
    (hreturn : ∀ ω ∈ G, ∀ t₀ ∈ Icc (0 : ℝ) d,
      ((nativeClock E a H ω true).search 0).event = some (t₀, i) →
      ReleaseBudget E a H ω i t₀)
    (hprob : 1 - ε ≤ μ.real G)
    (hε : ε <
      (1 + (⌊((H : ℝ) - d) / (E.observed.member a).pause true⌋₊ : ℝ)) /
      ((1 + (⌊((H : ℝ) - d) / (E.observed.member a).pause true⌋₊ : ℝ)) +
        (1 + (⌊(H : ℝ) / (E.observed.member a).pause true⌋₊ : ℝ)))) :
    (1 + (⌊((H : ℝ) - d) / (E.observed.member a).pause true⌋₊ : ℝ)) * (1 - ε) -
        (1 + (⌊(H : ℝ) / (E.observed.member a).pause true⌋₊ : ℝ)) * ε ≤
      ∫ ω, ((nativeSelectionCount E a H ω i : ℝ) - nativeSelectionCount E a H ω j) ∂μ ∧
    0 < ∫ ω, ((nativeSelectionCount E a H ω i : ℝ) - nativeSelectionCount E a H ω j) ∂μ :=
  native_count_mean E a H i j hlo hup G hG z Klo Khi Rlo Rhi b d ε hfirst hreturn hprob hε

end
end MindFormal.CompanionAttention
