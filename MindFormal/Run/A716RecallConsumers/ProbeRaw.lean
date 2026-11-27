/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Run.A716RecallConsumers.ProbeNominal

/-! The probe's nominal signed raw rows are the complete literal inputs. -/
namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0} {star : MindState (Fin (N a)) (n a) (V a) (Λ a)} {δ : ℝ}

theorem ProbeControls.ofEntry_raw (C : ProbeControls E a H star δ)
    (entry : Set Ω) (hm : MeasurableSet entry) (ε : ℝ) (hμ : 1 - ε ≤ μ.real entry)
    (he : ∀ ω ∈ entry, ‖memoryState E a 0 ω - star ∘ memoryIndex‖ ≤ δ)
    (i : Fin (N a)) :
    (C.ofEntry entry hm ε hμ he).Istar i =
      rawInput (fun j ↦ (E.observed.member a).drive (C.drive j) 0 (mindValue star j))
        (fun j ↦ (E.observed.member a).residue (mindTrace star j))
        (mindRelation star) (mindActivity star) i := by
  change C.drive i + C.coefficients.residueConstant +
    (∑ l, C.coefficients.residueWeight l * mindTrace star i l) +
    (∑ j, mindRelation star i j * mindActivity star j) = _
  simp only [rawInput]
  change _ = (E.observed.member a).drift.drive (C.drive i) 0 (mindValue star i) +
    (E.observed.member a).drift.residue (mindTrace star i) +
    (∑ j, mindRelation star i j * mindActivity star j)
  rw [C.coefficients.drive, C.coefficients.residue, add_zero]
  ring

end
end MindFormal.A716RecallConsumers
