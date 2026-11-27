import MindFormal.Run.ActionHistory
import Mathlib.MeasureTheory.Constructions.Polish.Basic
set_option linter.style.header false

namespace MindFormal
open Set MeasureTheory

/-- The native optional label has measurable singletons, including absence. -/
instance nativeLabelSingleton (N : ℕ) : MeasurableSingletonClass (Fin N ⊕ Unit) where
  measurableSet_singleton p := by
    cases p with
    | inl i =>
      simpa only [image_singleton] using
        (measurableSet_singleton i).inl_image (β := Unit)
    | inr u =>
      simpa only [image_singleton] using
        (measurableSet_singleton u).inr_image (α := Fin N)

/-- A timed native slot, retaining absence, is a standard Borel record. -/
instance nativeLabelStandardBorel (N : ℕ) : StandardBorelSpace (Fin N ⊕ Unit) := by
  let : TopologicalSpace (Fin N ⊕ Unit) := ⊥
  let : DiscreteTopology (Fin N ⊕ Unit) := ⟨rfl⟩
  infer_instance

end MindFormal
