import MindFormal.Run.PegAttempt.World

set_option linter.style.header false
set_option linter.style.whitespace false

/-! Exact strict-past mechanical returns. These are deterministic decoding
lemmas; the example must identify their hypotheses with native records. -/
namespace MindFormal.PegAttempt
noncomputable section
open Set
attribute [local instance] Classical.decEq Classical.propDecidable

theorem historyReturn_empty (h : FiniteActionHistory (Fin 3))
    (hh : (h.val 0).2 = Sum.inr ()) : historyReturn h = (initial,false) := by
  let : DecidableEq (Fin 3) := fun a b ↦ Classical.propDecidable (a = b)
  have hi : RetainedClock.nextIndex h = 0 := (Nat.find_eq_zero _).mpr hh
  simp [historyReturn,hi,labelsReturn]

theorem historyReturn_one (h : FiniteActionHistory (Fin 3))
    (hh : (h.val 0).2 = Sum.inl (1 : Fin 3))
    (he : (h.val 1).2 = Sum.inr ()) : historyReturn h = (initial,true) := by
  let : DecidableEq (Fin 3) := fun a b ↦ Classical.propDecidable (a = b)
  have hi : RetainedClock.nextIndex h = 1 := by
    apply (Nat.find_eq_iff _).mpr
    refine ⟨he,?_⟩
    intro n hn
    have hn0 : n = 0 := by omega
    subst n
    simp [hh]
  simp [historyReturn,hi,labelsReturn,prefixLabels,List.ofFn_succ,hh,receive,decode,
    forbidden_return]

theorem past_before (h : FiniteActionHistory (Fin 3)) {s t : ℝ}
    (hh : (h.val 0).1 = s) (ht : t ≤ s) :
    historyReturn (actionPast t h) = (initial,false) := by
  apply historyReturn_empty
  simp [actionPast,hh,not_lt.mpr ht,emptyActionSlot]

theorem past_after (h : FiniteActionHistory (Fin 3)) {s t : ℝ}
    (hh : h.val 0 = (s,Sum.inl (1 : Fin 3)))
    (he : h.val 1 = emptyActionSlot (Fin 3)) (hst : s < t) :
    historyReturn (actionPast t h) = (initial,true) := by
  apply historyReturn_one
  · simp [actionPast,hh,hst]
  · simp [actionPast,he,emptyActionSlot]

end
end MindFormal.PegAttempt
