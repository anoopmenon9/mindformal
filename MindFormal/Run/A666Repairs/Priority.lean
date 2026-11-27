import MindFormal.Equations.NativeCore

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A666Repairs
noncomputable section
open Set

/-- D13 uses a fixed physical priority. An enumeration records this
order explicitly, rather than silently replacing a transported order by
Fin's numerical order. This is the entire native search definition. -/
structure PrioritySearch {N : ℕ} (rank : Fin N ≃ Fin N)
    (guard score : ℝ → Fin N → ℝ) (release H : ℝ) where
  continuous_guard : ∀ i, ContinuousOn (fun t ↦ guard t i) (Icc release H)
  event : Option (ℝ × Fin N)
  attained : ∀ t i, event=some (t,i) → release ≤ t ∧ t ≤ H ∧ 0 ≤ guard t i
  earliest : ∀ t i, event=some (t,i) →
    ∀ s, release ≤ s → s < t → ∀ j, guard s j < 0
  maximal : ∀ t i, event=some (t,i) → ∀ j, 0 ≤ guard t j → score t j ≤ score t i
  priority : ∀ t i, event=some (t,i) →
    ∀ j, 0 ≤ guard t j → score t j=score t i → rank i ≤ rank j
  deferred : event=none → ∀ t ∈ Icc release H, ∀ i, guard t i < 0

structure PrioritySchedule {N : ℕ} (rank : Fin N ≃ Fin N)
    (guard score : ℝ → Fin N → ℝ) (H pause : ℝ) where
  positive_pause : 0 < pause
  release : ℕ → ℝ
  initial_release : release 0=0
  search : ∀ k, PrioritySearch rank guard score (release k) H
  next_release : ∀ k t i, (search k).event=some (t,i) → release (k+1)=t+pause
  terminal : ∀ k, (search k).event=none → (search (k+1)).event=none

variable {N : ℕ} {g f : ℝ → Fin N → ℝ} {r H pause : ℝ}

theorem transported_event (e : Fin N ≃ Fin N) (ev : Option (ℝ × Fin N)) (t : ℝ) (i : Fin N) :
    ev.map (fun p ↦ (p.1,e.symm p.2))=some (t,i) ↔ ev=some (t,e i) := by
  cases ev with
  | none => simp
  | some p =>
    simp only [Option.map_some,Option.some.injEq,Prod.ext_iff]
    constructor
    · rintro ⟨ht,hi⟩
      exact ⟨ht,by simpa using congrArg e hi⟩
    · rintro ⟨ht,hi⟩
      exact ⟨ht,by simp [hi]⟩

/-- Construction transports every first hit, tie, absence and release.
There is no strict-winner or certificate restriction on this result. -/
def transportSearch (e : Fin N ≃ Fin N) (S : NativeSearch g f r H) :
    PrioritySearch e (fun t i ↦ g t (e i)) (fun t i ↦ f t (e i)) r H where
  continuous_guard := fun i ↦ S.continuous_guard (e i)
  event := S.event.map (fun p ↦ (p.1,e.symm p.2))
  attained := fun t i hi ↦ S.attained t (e i) ((transported_event e S.event t i).mp hi)
  earliest := fun t i hi s hrs hst j ↦
    S.earliest t (e i) ((transported_event e S.event t i).mp hi) s hrs hst (e j)
  maximal := fun t i hi j hj ↦
    S.maximal t (e i) ((transported_event e S.event t i).mp hi) (e j) hj
  priority := fun t i hi j hj hs ↦
    S.priority t (e i) ((transported_event e S.event t i).mp hi) (e j) hj hs
  deferred := fun he t ht i ↦ S.deferred (Option.map_eq_none_iff.mp he) t ht (e i)

def transportSchedule (e : Fin N ≃ Fin N) (S : NativeSchedule g f H pause) :
    PrioritySchedule e (fun t i ↦ g t (e i)) (fun t i ↦ f t (e i)) H pause where
  positive_pause := S.positive_pause
  release := S.release
  initial_release := S.initial_release
  search := fun k ↦ transportSearch e (S.search k)
  next_release := fun k t i he ↦
    S.next_release k t (e i) ((transported_event e (S.search k).event t i).mp he)
  terminal := by
    intro k he
    change (S.search k).event.map _=none at he
    change (S.search (k+1)).event.map _=none
    rw [S.terminal k (Option.map_eq_none_iff.mp he)]
    rfl

end
end MindFormal.A666Repairs
