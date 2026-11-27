import MindFormal.Run.A617Transaction.SourceQuery
import MindFormal.Example.OmissionTests.CompensatedRows
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.A617Transaction
noncomputable section
open Set MeasureTheory
open scoped BigOperators
/-- The exact compensated-row read against the CURRENT query activity.
Its examination cancellation holds only at the old activity ratio. This
identity retains every column and exhibits the term that must be exposed
by native context suppression before transferring a source-rate turn. -/
theorem compensated_query_prediction {C : Type*} [Fintype C] [DecidableEq C]
    (m β : ℝ) (x y : C → ℝ) (e xi D t : ℝ) (cue context : C) :
    (∑ j,OmissionTests.compensatedRow m β x e xi
      (OmissionTests.twoColumnDeficit x cue context D) t j*y j)-
      (∑ j,OmissionTests.equilibriumRow β x e xi j*y j)=
      -D*Real.exp (-m*β*xi*t)*(y cue-x cue/x context*y context) := by
  simp only [OmissionTests.compensatedRow,add_mul,Finset.sum_add_distrib,
    add_sub_cancel_left]
  have hs : (∑ j,OmissionTests.twoColumnDeficit x cue context D j*y j)=
      -D*y cue+(D*x cue/x context)*y context := by
    simp only [OmissionTests.twoColumnDeficit,add_mul,ite_mul,zero_mul,
      Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  calc
    _ = (∑ j,OmissionTests.twoColumnDeficit x cue context D j*y j)*Real.exp (-m*β*xi*t) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = _ := by rw [hs]; ring

end
end MindFormal.A617Transaction
