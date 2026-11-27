/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindTag
import MindFormal.Run.CompanionSearch.Calendar

/-! Total event ceiling of the literal native focus schedule. -/
namespace MindFormal.CompanionSearch
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- 05.20.4, ORDER L869. Every finite horizon of every complete native
experiment has at most 1+floor(H/rho) focus events, including a possible
event at zero. The bound counts all labels of the literal IV schedule,
retains signed II/III, D4, both clocks and world, and is independent of
values, targets, attention scores and the original noise realization. -/
@[clause "05.20" 4]
theorem result_05_20_4
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (H : ℝ≥0) (ω : Ω) :
    nativeFocusCount E a H ω ≤ 1 + ⌊(H : ℝ) / (E.observed.member a).pause true⌋₊ :=
  native_focus_count_cap E a H ω

end
end MindFormal.CompanionSearch
