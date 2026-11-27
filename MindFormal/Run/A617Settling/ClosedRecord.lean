import MindFormal.Run.ResidualHorizon
import MindFormal.Run.GroupsWorld.ClockPrefix
set_option linter.style.header false

/-! Closed censoring retains an event at the cut, whereas the received
stream still uses the strict action past. These conventions are kept distinct. -/
namespace MindFormal.A617Settling
noncomputable section
open Set
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem native_history_closed_censor {N : ℕ}
    {g v g' v' : ℝ → Fin N → ℝ} {S T p q : ℝ}
    (s : NativeSchedule g v S p) (r : NativeSchedule g' v' T q) (H : ℝ≥0)
    (he : ∀ k, (s.search k).event = censorNativeEvent H (r.search k).event) :
    nativeActionHistory s = censorHistory H (nativeActionHistory r) := by
  apply Subtype.ext
  funext k
  rw [censorHistory_val]
  change (match (s.search k).event with
    | none => emptyActionSlot (Fin N)
    | some z => (z.1, Sum.inl z.2)) = _
  rw [he]
  cases hr : (r.search k).event with
  | none =>
    simp only [censorNativeEvent, nativeActionHistory, hr]
    split_ifs <;> rfl
  | some z =>
    simp only [censorNativeEvent, nativeActionHistory, hr, slotTime]
    simp only [WithTop.coe_le_coe, Real.toNNReal_le_iff_le_coe]
    split_ifs <;> rfl

end
end MindFormal.A617Settling
