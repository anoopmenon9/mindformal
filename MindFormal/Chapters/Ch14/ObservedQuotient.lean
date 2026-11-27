import Mathlib.MeasureTheory.Measure.Map
import Mathlib.LinearAlgebra.Dimension.Finite

set_option linter.style.header false

/-! The quotient uses the complete laws on the declared protocol family.
Mind/world membership, clocks, calibration and read noise are fixed by the
type of members and the given record maps. No measurable quotient is inferred. -/

namespace MindFormal.ObservedQuotient
noncomputable section
open Set MeasureTheory

variable {M P R : Type*} [MeasurableSpace R]

def equivalent (law : P → M → Measure R) (allowed : Set P) (x y : M) : Prop :=
  ∀ p ∈ allowed, law p x = law p y

def setoid (law : P → M → Measure R) (allowed : Set P) : Setoid M where
  r := equivalent law allowed
  iseqv := ⟨fun _ _ _ ↦ rfl, fun h p hp ↦ (h p hp).symm,
    fun h k p hp ↦ (h p hp).trans (k p hp)⟩

theorem quotient_exact (law : P → M → Measure R) (allowed : Set P) (x y : M) :
    Quotient.mk (setoid law allowed) x = Quotient.mk (setoid law allowed) y ↔
      equivalent law allowed x y :=
  Quotient.eq

theorem factors (law : P → M → Measure R) (allowed : Set P)
    {V : Type*} (f : M → V)
    (constant : ∀ x y, equivalent law allowed x y → f x = f y) :
    ∃ g : Quotient (setoid law allowed) → V,
      ∀ x, g (Quotient.mk (setoid law allowed) x) = f x := by
  exact ⟨Quotient.lift f constant, fun _ ↦ rfl⟩

theorem restrict (law : P → M → Measure R) {small large : Set P}
    (included : small ⊆ large) {x y : M} (h : equivalent law large x y) :
    equivalent law small x y :=
  fun p hp ↦ h p (included hp)

variable {S : Type*} [MeasurableSpace S]

theorem coarsening (rich : P → M → Measure R) (poor : P → M → Measure S)
    (allowed : Set P) (read : P → R → S)
    (retains : ∀ p ∈ allowed, ∀ x, poor p x = (rich p x).map (read p))
    {x y : M} (h : equivalent rich allowed x y) : equivalent poor allowed x y := by
  intro p hp
  rw [retains p hp x, retains p hp y, h p hp]

theorem coarsening_records {Ω : Type*} [MeasurableSpace Ω]
    (μ : P → M → Measure Ω) (rich : P → Ω → R) (read : P → R → S)
    (allowed : Set P) (hrich : ∀ p ∈ allowed, Measurable (rich p))
    (hread : ∀ p ∈ allowed, Measurable (read p)) {x y : M}
    (h : equivalent (fun p m ↦ (μ p m).map (rich p)) allowed x y) :
    equivalent (fun p m ↦ (μ p m).map (read p ∘ rich p)) allowed x y := by
  apply coarsening (fun p m ↦ (μ p m).map (rich p)) _ allowed read
  · intro p hp m
    exact (Measure.map_map (hread p hp) (hrich p hp)).symm
  · exact h

theorem coarsened_class (rich : P → M → Measure R) (poor : P → M → Measure S)
    (allowed : Set P) (read : P → R → S)
    (retains : ∀ p ∈ allowed, ∀ x, poor p x = (rich p x).map (read p)) (x : M) :
    {y | equivalent rich allowed x y} ⊆ {y | equivalent poor allowed x y} :=
  fun _ h ↦ coarsening rich poor allowed read retains h

end
end MindFormal.ObservedQuotient
