/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.CompanionAttention.NativeClock
import MindFormal.Equations.CompanionAttention.RepeatedExposure

/-! Total literal focus count, with the original native release clock. -/
namespace MindFormal.CompanionSearch
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def nativeFocusCount (a : A) (H : ℝ≥0) (ω : Ω) : ℕ :=
  {k : ℕ | ∃ t i, ((CompanionAttention.nativeClock E a H ω true).search k).event =
    some (t, i)}.ncard

theorem native_focus_count_cap (a : A) (H : ℝ≥0) (ω : Ω) :
    nativeFocusCount E a H ω ≤ 1 + ⌊(H : ℝ) / (E.observed.member a).pause true⌋₊ := by
  unfold nativeFocusCount
  have hs : {k : ℕ | ∃ t i,
      ((CompanionAttention.nativeClock E a H ω true).search k).event = some (t, i)} ⊆
      Iio (⌊(H : ℝ) / (E.observed.member a).pause true⌋₊ + 1) := by
    rintro k ⟨t, i, he⟩
    exact Nat.lt_succ_of_le (native_event_index_cap _ he)
  simpa [Nat.add_comm] using ncard_le_ncard hs (finite_Iio _)

end
end MindFormal.CompanionSearch
