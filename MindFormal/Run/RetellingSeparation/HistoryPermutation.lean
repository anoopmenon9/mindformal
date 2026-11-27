import MindFormal.Run.RetellingSeparation.NativePermutation
import MindFormal.Run.ResidualClockIdentity
import MindFormal.Run.HistoryPulse
set_option linter.style.header false
namespace MindFormal.RetellingSeparation
noncomputable section
open Set RetainedClock
attribute [local instance] Classical.decEq Classical.propDecidable
variable {C : Type*}

def historyPermuted (e : C ≃ C) (h k : FiniteActionHistory C) : Prop :=
  ∀ n,k.val n=((h.val n).1,Sum.map e.symm id (h.val n).2)

theorem historyPermuted_count (e : C ≃ C) (h k : FiniteActionHistory C)
    (he : historyPermuted e h k) (t : ℝ) :
    nextIndex (actionPast t k)=nextIndex (actionPast t h) := by
  unfold nextIndex
  apply Nat.find_congr'
  intro n
  simp only [actionPast,he n]
  cases hh : (h.val n).2 with
  | inl i => split_ifs <;> simp_all [emptyActionSlot]
  | inr u => cases u; split_ifs <;> simp_all [emptyActionSlot]

theorem historyPermuted_pulse (e : C ≃ C) (h k : FiniteActionHistory C)
    (he : historyPermuted e h k) (pause t : ℝ) (i : C) :
    historyPulse pause k t i=historyPulse pause h t (e i) := by
  unfold historyPulse
  congr 1
  apply propext
  apply exists_congr
  intro n
  rw [he n]
  cases hh : (h.val n).2 with
  | inl j =>
    simp only [Sum.map_inl,Sum.inl.injEq]
    have hi : e.symm j=i ↔ j=e i := by
      constructor
      · intro hji; simpa only [Equiv.apply_symm_apply] using congrArg e hji
      · intro hji; rw [hji,Equiv.symm_apply_apply]
    simp only [hi]
  | inr u => simp []

theorem native_history_permuted {N : ℕ} {g f g' f' : ℝ → Fin N → ℝ}
    {H pause pause' : ℝ} (S : NativeSchedule g f H pause)
    (T : NativeSchedule g' f' H pause') (e : Fin N ≃ Fin N)
    (he : ∀ n, (T.search n).event = permuteEvent e (S.search n).event) :
    historyPermuted e (nativeActionHistory S) (nativeActionHistory T) := by
  intro n
  simp only [nativeActionHistory,he n]
  cases hh : (S.search n).event <;> simp [permuteEvent,emptyActionSlot]
end
end MindFormal.RetellingSeparation
