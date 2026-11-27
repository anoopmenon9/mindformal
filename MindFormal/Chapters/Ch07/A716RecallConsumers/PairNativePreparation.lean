/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Chapters.Ch07.A716RecallConsumers.PairPreparation
import MindFormal.Run.A716RecallConsumers.PreparationControls
import MindFormal.Run.A716RecallConsumers.PreparedRead

/-! The paired II/D4 identities construct the actual preparation certificate. -/
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory A699Shared
open PairingComparison
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {c i : Fin (N a)} {P : PairingSchedule}

def pairPreparation (D : PairingComparison (E.observed.member a) c i P) {xh : ℝ}
    (hx : 0 ≤ xh)
    (K : PreparationControls E a ⟨P.prep, prep_nonneg P⟩ (pairReference D xh) D.input) :
    PreparationData E a ⟨P.prep, prep_nonneg P⟩ :=
  K.ofExact (fun t _ j ↦ pairReference_nonneg D hx t j)
    (fun t ht j k ↦ by
      simpa only [referenceWriter, memoryIndex, Function.comp_apply] using
        pairReference_relations D xh ht.1 j k)
    (fun t ht j l ↦ by
      simpa only [referenceWriter, memoryIndex, Function.comp_apply] using
        pairReference_traces D xh ht.1 j l)

end
end MindFormal.A716RecallConsumers
