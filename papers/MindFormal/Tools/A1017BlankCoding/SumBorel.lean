/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Constructions.SumProd
set_option linter.style.header false

/-! The disjoint union of two Borel spaces is a Borel space: its measurable sets, those whose two
pieces are measurable, are exactly the Borel sets of the disjoint-union topology. -/

namespace MindFormal.A1017BlankCoding
open MeasureTheory Set

/-- **A disjoint union of Borel spaces is Borel.** -/
instance borelSpace_sum {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] : BorelSpace (X ⊕ Y) := by
  refine ⟨le_antisymm ?_ ?_⟩
  · intro s hs
    have hl : MeasurableSet (Sum.inl ⁻¹' s : Set X) := hs.1
    have hr : MeasurableSet (Sum.inr ⁻¹' s : Set Y) := hs.2
    let _ : MeasurableSpace (X ⊕ Y) := borel (X ⊕ Y)
    have : BorelSpace (X ⊕ Y) := ⟨rfl⟩
    have e1 : MeasurableEmbedding (Sum.inl : X → X ⊕ Y) :=
      Topology.IsOpenEmbedding.inl.measurableEmbedding
    have e2 : MeasurableEmbedding (Sum.inr : Y → X ⊕ Y) :=
      Topology.IsOpenEmbedding.inr.measurableEmbedding
    have hs' : s = Sum.inl '' (Sum.inl ⁻¹' s) ∪ Sum.inr '' (Sum.inr ⁻¹' s) := by
      ext x
      cases x <;> simp
    rw [hs']
    exact (e1.measurableSet_image.mpr hl).union (e2.measurableSet_image.mpr hr)
  · refine MeasurableSpace.generateFrom_le fun s hs ↦ ?_
    exact ⟨(hs.preimage continuous_inl).measurableSet, (hs.preimage continuous_inr).measurableSet⟩

end MindFormal.A1017BlankCoding
