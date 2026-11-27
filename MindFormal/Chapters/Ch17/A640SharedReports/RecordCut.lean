import MindTag
import MindFormal.Tools.A640SharedReports.RecordCut

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports
noncomputable section

/-- P: the actual old and new retained-record instruments on the declared
positive-mass finite history factor, and one shared buffered cut. H: a
nonempty factor and record carriers. Steps: none. C: exact new-partition
refinement by ONLY the old record plus that cut is equivalent to retaining
both decoders and adding no further distinction. This condition must be
checked for each actual instrument: accurate noisy classification does not
supply it, and a changed memory instrument uses its actual partition. The
Bool cut is the source's actual label; it need not equal the intended class. -/
@[clause "19.28" 53]
theorem result_19_28_53_L642 {X I:Type*} [Nonempty X]
    (R R':I→Type*) [∀ i,Nonempty (R i)]
    (old:(i:I)→X→R i) (next:(i:I)→X→R' i) (cut:X→Bool) :
    (∀ i,recordPartition (next i)=recordPartition (old i) ⊓ recordPartition cut) ↔
    (∀ i,(∃ decodeOld:R' i→R i,∀ x,decodeOld (next i x)=old i x) ∧
      (∃ decodeCut:R' i→Bool,∀ x,decodeCut (next i x)=cut x) ∧
      (∃ encode:R i×Bool→R' i,∀ x,encode (old i x,cut x)=next i x)) := by
  simp_rw [exact_record_cut]

end
end MindFormal.A640SharedReports
