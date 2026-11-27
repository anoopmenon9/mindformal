/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindTag
import MindFormal.Run.CompanionAttention.FirstCapture

/-! V2 and V3 imply the actual first IV winner, retaining both clocks and all original noises. -/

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

/-- 04.29.2, ORDER L866. For a complete admitted native experiment,
the printed V2 full-target, initial-state and original activity-noise
bounds and V3 strict time separation imply that search zero of the
literal IV schedule selects the designated content by d. Every rival
guard, the inherited release, the actual signed value score and the
zero-only activity floor are retained. This constructs the first event
from the finite certificate, including the rival infinite-hit branch;
neither a desired selection nor a reset activity path is assumed. -/
@[clause "04.29" 2]
theorem result_04_29_2_L866 (a : A) (H : ℝ≥0) (i j : Fin (N a))
    (hlo : ∀ l, l = i ∨ l = j → (E.normal.range a).lower (.inr (.inl l)) = some 0)
    (hup : ∀ l, l = i ∨ l = j → (E.normal.range a).upper (.inr (.inl l)) = none) :
    ∀ᵐ ω ∂μ, ∀ z (Klo Khi Rlo Rhi : Fin (N a) → ℝ) b d,
      FirstCaptureBudget E a H ω i j z Klo Khi Rlo Rhi b d →
      ∃ t ∈ Icc (0 : ℝ) d, ((nativeClock E a H ω true).search 0).event = some (t, i) :=
  native_first_capture E a H i j hlo hup

end
end MindFormal.CompanionAttention
