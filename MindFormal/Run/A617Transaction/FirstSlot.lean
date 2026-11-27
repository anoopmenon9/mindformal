import MindFormal.Run.ActionHistory
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A617Transaction
noncomputable section
open MeasureTheory Set
attribute [local instance] Classical.propDecidable

variable {C : Type*}

def slotExists (h : ℕ → ActionSlot C) : Prop := ∃ j, (h j).2 ≠ Sum.inr ()

theorem slotIndex_exists (h : ℕ → ActionSlot C) :
    ∃ j, (h j).2 ≠ Sum.inr () ∨ ¬slotExists h := by
  by_cases he : slotExists h
  · obtain ⟨j,hj⟩ := he
    exact ⟨j,Or.inl hj⟩
  · exact ⟨0,Or.inr he⟩

def slotIndex (h : ℕ → ActionSlot C) : ℕ := Nat.find (slotIndex_exists h)

def firstSlot (h : ℕ → ActionSlot C) : ActionSlot C :=
  if slotExists h then h (slotIndex h) else emptyActionSlot C

theorem firstSlot_first {h : ℕ → ActionSlot C} (he : slotExists h) :
    firstSlot h=h (slotIndex h) ∧ (firstSlot h).2 ≠ Sum.inr () ∧
      ∀ j < slotIndex h, (h j).2=Sum.inr () := by
  have hi : (h (slotIndex h)).2 ≠ Sum.inr () :=
    (Nat.find_spec (slotIndex_exists h)).resolve_right (not_not.mpr he)
  refine ⟨ite_eq_left he,?_,?_⟩
  · simpa only [firstSlot,ite_eq_left he] using hi
  · intro j hj
    by_contra hn
    exact (not_le_of_gt hj) (Nat.find_min' (slotIndex_exists h) (Or.inl hn))

theorem firstSlot_none {h : ℕ → ActionSlot C} (he : ¬slotExists h) :
    firstSlot h=emptyActionSlot C := ite_eq_right he

variable [MeasurableSpace C]

theorem measurable_emptyLabel : MeasurableSet ({Sum.inr ()} : Set (C ⊕ Unit)) := by
  have he : ({Sum.inr ()} : Set (C ⊕ Unit))=Set.range Sum.inr := by ext x; cases x <;> simp
  rw [he]
  exact measurableSet_range_inr

theorem measurable_slotExists : MeasurableSet {h : ℕ → ActionSlot C | slotExists h} := by
  change MeasurableSet {h : ℕ → ActionSlot C | ∃ j, (h j).2 ≠ Sum.inr ()}
  have he : {h : ℕ → ActionSlot C | ∃ j, (h j).2 ≠ Sum.inr ()}=
      ⋃ j, ((fun h : ℕ → ActionSlot C ↦ (h j).2) ⁻¹' {Sum.inr ()})ᶜ := by
    ext h
    simp
  rw [he]
  exact MeasurableSet.iUnion (fun j ↦
    ((show Measurable (fun h : ℕ → ActionSlot C ↦ (h j).2) from (measurable_pi_apply j).snd)
      measurable_emptyLabel).compl)

theorem measurable_firstSlot : Measurable (firstSlot (C := C)) := by
  have hp (j : ℕ) : MeasurableSet {h : ℕ → ActionSlot C |
      (h j).2 ≠ Sum.inr () ∨ ¬slotExists h} :=
    (((show Measurable (fun h : ℕ → ActionSlot C ↦ (h j).2) from (measurable_pi_apply j).snd)
      measurable_emptyLabel).compl).union
      measurable_slotExists.compl
  have hf : Measurable (fun h : ℕ → ActionSlot C ↦ h (slotIndex h)) :=
    Measurable.find (fun j ↦ measurable_pi_apply j) hp slotIndex_exists
  exact hf.ite measurable_slotExists measurable_const

end
end MindFormal.A617Transaction
