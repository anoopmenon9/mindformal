import MindFormal.Run.A595Carried.NativeReference
import MindFormal.Run.NativeHeldFocus

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried
noncomputable section
open Set
open scoped NNReal
attribute [local instance] Classical.propDecidable Classical.decEq

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

def firstRecord (i : Fin N) : FiniteActionHistory (Fin N) :=
  ⟨fun k ↦ if k=0 then (0,Sum.inl i) else emptyActionSlot _,
    ⟨1,fun k hk ↦ by simp [show k≠0 by omega]⟩⟩

theorem past_firstRecord {guard score : ℝ → Fin N → ℝ} {H pause t : ℝ}
    (S : NativeSchedule guard score H pause) (i : Fin N)
    (he : (S.search 0).event=some (0,i)) (ht : 0<t) (hp : t≤pause) :
    actionPast t (nativeActionHistory S)=firstRecord i := by
  apply Subtype.ext
  funext k
  by_cases hk : k=0
  · subst k
    simp [actionPast,nativeActionHistory,he,firstRecord,ht]
  · cases hf : (S.search k).event with
    | none => simp [actionPast,nativeActionHistory,hf,firstRecord,hk,emptyActionSlot]
    | some p =>
      have hl := native_event_time_lower S k p.1 p.2 hf
      have hn : (1:ℝ) ≤ k := by exact_mod_cast (show 1≤k by omega)
      have hp' : pause ≤ (k:ℝ)*pause := by
        simpa using mul_le_mul_of_nonneg_right hn S.positive_pause.le
      have hpt : ¬p.1<t := not_lt_of_ge (hp.trans (hp'.trans hl))
      simp [actionPast,nativeActionHistory,hf,firstRecord,hk,hpt]

theorem finite_history_native (D : PhysicalGlobalData N n T Λ) (H : ℝ≥0) (c : Bool) :
    ((D.toFinite H).coupledHistory c).val=nativeActionHistory (D.native H c) := by
  rw [(physical_coupled_solution (D.toFinite H)).2 c]
  apply Subtype.ext
  funext k
  simp only [nativeActionHistory,physicalGlobal_native_event]
  rfl

/-- A derived first act fixes the actual strict-past record until the next
release. Every later act remains governed by its original positive pause. -/
theorem first_return (D : PhysicalGlobalData N n T Λ) (H : ℝ≥0) (i : Fin N)
    (he : ((D.native H false).search 0).event=some (0,i))
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) H) (hp : t≤D.pause false) :
    D.input t=D.read t (firstRecord i) := by
  rw [physicalGlobal_input_eq D H t ⟨ht.1.le,ht.2⟩]
  change D.read (max t 0) (actionPast (max t 0)
    ((D.toFinite H).coupledHistory false).val)=_
  rw [max_eq_left ht.1.le,finite_history_native,
    past_firstRecord _ i he ht.1 hp]

theorem first_focus (D : PhysicalGlobalData N n T Λ) (H : ℝ≥0) (i : Fin N)
    (he : ((D.native H true).search 0).event=some (0,i))
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) H) (hp : t<D.pause true) :
    D.pulse t=heldMode (some i) := by
  have hf := native_schedule_held_pulse (D.native H true) i (m := 1)
    (by
      intro k hk
      have hk0 : k=0 := by omega
      subst k
      simpa using he)
    ht.1 (by simpa using hp)
  rw [show D.pulse t=nativeFocusPulse (D.native H true) t from
    funext fun j ↦ physicalGlobal_native_focus_field D H t ht j,hf]

end
end MindFormal.A595Carried
