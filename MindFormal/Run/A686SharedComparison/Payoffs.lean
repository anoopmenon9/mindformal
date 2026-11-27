import MindFormal.Run.A686SharedComparison.ScoredProtocol

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A686SharedComparison.ScoredProtocol
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A640Standards.NativeRows
attribute [local instance] Classical.decEq Classical.propDecidable

variable {D : NativeSetting} (S : ScoredProtocol D)

/-- Full native free acts and a declared finite observation of their actual
complete record. Both missing acts and off-menu labels remain None; the
feedback channel is read from the same paths/receipts/costs as the score. -/
def stage {C F : Type*} [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    (decode : (a : D.A) → Fin (D.N a) → Option C)
    (feedback : D.Record → D.A → F) (hf : Measurable feedback) (null : F) :
    StageFlow (NativeMark D.A D.N F) D.A (Option C) F where
  marks := law (S.p.kernel S.E) S.π (recordMark S.p.round S.p.index S.p.free feedback)
    (recordMark_measurable _ _ _ _ S.p.free_measurable hf)
  instrument := instrument decode null
  positive := by
    rw [accepted_integral]
    exact S.positive_free

end
end MindFormal.A686SharedComparison.ScoredProtocol
