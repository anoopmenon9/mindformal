import MindFormal.Tools.SequentialEvents
import Mathlib.Data.Setoid.Partition

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports
noncomputable section
open Set

/-- Information partitions are fibers of the expressly retained record.
Their order is the equivalence-relation order; inf is feature refinement. -/
def recordPartition {X R:Type*} (record:X→R) : Setoid X := Setoid.ker record

theorem exact_record_cut {X R R':Type*} [Nonempty X] [Nonempty R]
    (old:X→R) (next:X→R') (cut:X→Bool) :
    recordPartition next=recordPartition old ⊓ recordPartition cut ↔
      (∃ decodeOld:R'→R,∀ x,decodeOld (next x)=old x) ∧
      (∃ decodeCut:R'→Bool,∀ x,decodeCut (next x)=cut x) ∧
      (∃ encode:R×Bool→R',∀ x,encode (old x,cut x)=next x) := by
  classical
  constructor
  · intro he
    have hf:∀ x y,next x=next y ↔ old x=old y ∧ cut x=cut y := by
      intro x y
      have hh:=Setoid.ext_iff.mp he x y
      exact hh
    refine ⟨(identifies_iff_fibers next old).mpr (fun x y h ↦ (hf x y).mp h |>.1),
      (identifies_iff_fibers next cut).mpr (fun x y h ↦ (hf x y).mp h |>.2),?_⟩
    let:Nonempty R':=⟨next (Classical.arbitrary X)⟩
    exact (identifies_iff_fibers (fun x ↦ (old x,cut x)) next).mpr (by
      intro x y h
      exact (hf x y).mpr ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩)
  · rintro ⟨⟨dO,hdO⟩,⟨dC,hdC⟩,⟨enc,henc⟩⟩
    apply Setoid.ext
    intro x y
    change next x=next y ↔ old x=old y ∧ cut x=cut y
    constructor
    · intro h
      exact ⟨by rw [← hdO x,← hdO y,h],by rw [← hdC x,← hdC y,h]⟩
    · rintro ⟨ho,hc⟩
      rw [← henc x,← henc y,ho,hc]

end
end MindFormal.A640SharedReports
