import MindFormal.Run.PhysicalGlobalEquations
import MindFormal.Run.NativeLocality

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section
open Set MeasureTheory
open scoped NNReal

theorem native_history_one_before_pause {N : ℕ} {g v : ℝ → Fin N → ℝ} {H p : ℝ}
    (S : NativeSchedule g v H p) (hp : H<p) (i : Fin N)
    (first : (S.search 0).event=some (0,i)) :
    nativeActionHistory S=recordAction (emptyHistory (Fin N)) 0 0 i := by
  apply Subtype.ext
  funext k
  by_cases hk : k=0
  · subst k
    simp [nativeActionHistory,first,recordAction]
  · have he : (S.search k).event=none := by
      cases h : (S.search k).event with
      | none => rfl
      | some q =>
        have hlo := native_event_time_lower S k q.1 q.2 h
        have hhi := ((S.search k).attained q.1 q.2 h).2.1
        have hk1 : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
        have hmul := mul_le_mul_of_nonneg_right hk1 S.positive_pause.le
        linarith
    simp [nativeActionHistory,he,recordAction,Function.update_of_ne hk,emptyHistory]

theorem physicalGlobal_native_history {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (R : PhysicalGlobalData N n T Λ) (H : ℝ≥0) (c : Bool) :
    ((R.toFinite H).coupledHistory c).val=nativeActionHistory (R.native H c) := by
  rw [(physical_coupled_solution (R.toFinite H)).2 c]
  apply Subtype.ext
  funext k
  change (match (((R.toFinite H).observe (R.toFinite H).coupledPath c).search k).event with
    | none => emptyActionSlot (Fin N)
    | some q => (q.1,Sum.inl q.2))=_
  rw [show (((R.toFinite H).observe (R.toFinite H).coupledPath c).search k).event=
      ((R.native H c).search k).event from (physicalGlobal_native_event R H c k).symm]
  rfl

end
end MindFormal.A641Awareness
