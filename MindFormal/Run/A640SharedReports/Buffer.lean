import MindFormal.Run.GroupReplayClocks
import MindFormal.Run.GroupsWorld.ObservedPrimitive

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Buffer
noncomputable section
open Set MeasureTheory GroupsWorld
attribute [local instance] Classical.decEq Classical.propDecidable

variable {C:Type*}

def inWindow (entry deadline:ℝ) (h:FiniteActionHistory C) (k:ℕ):Prop:=
  entry ≤ (h.val k).1 ∧ (h.val k).1 ≤ deadline ∧ (h.val k).2 ≠ Sum.inr ()
def done (entry deadline:ℝ) (h:FiniteActionHistory C) (k:ℕ):Prop:=
  inWindow entry deadline h k ∨ (h.val k).2 = Sum.inr ()

theorem exists_done (entry deadline:ℝ) (h:FiniteActionHistory C):
    ∃ k,done entry deadline h k:=by
  obtain ⟨k,hk⟩:=RetainedClock.exists_empty h
  exact ⟨k,Or.inr hk⟩

def index (entry deadline:ℝ) (h:FiniteActionHistory C):ℕ:=
  Nat.find (exists_done entry deadline h)
def copied (entry deadline:ℝ) (h:FiniteActionHistory C):C⊕Unit:=
  (h.val (index entry deadline h)).2

variable {N:ℕ}

theorem measurable_index (entry deadline:ℝ):
    Measurable (index (C:=Fin N) entry deadline):=by
  apply measurable_find (exists_done entry deadline)
  intro k
  have hs:Measurable (fun h:FiniteActionHistory (Fin N) ↦ h.val k):=
    (measurable_pi_apply k).comp measurable_subtype_coe
  exact ((measurableSet_le measurable_const hs.fst).inter
    ((measurableSet_le hs.fst measurable_const).inter
      (measurableSet_eq_fun hs.snd measurable_const).compl)).union
        (measurableSet_eq_fun hs.snd measurable_const)

theorem measurable_copied (entry deadline:ℝ):
    Measurable (copied (C:=Fin N) entry deadline):=
  (history_slot_measurable.comp
    (measurable_id.prodMk (measurable_index entry deadline))).snd

/-- A nonempty buffered result is literally an earlier source label in
its declared send window. There is no answer-correction operation. -/
theorem copied_actual (entry deadline:ℝ) (h:FiniteActionHistory C)
    (hc:copied entry deadline h ≠ Sum.inr ()):
    inWindow entry deadline h (index entry deadline h):=by
  have hh:=Nat.find_spec (exists_done entry deadline h)
  exact hh.resolve_right hc

/-- The first qualifying source mark is copied when every earlier slot is
an actual, nonempty mark before the send window. -/
theorem copied_first (entry deadline:ℝ) (h:FiniteActionHistory C) (k:ℕ)
    (hk:inWindow entry deadline h k)
    (he:∀ j,j<k → (h.val j).1 < entry ∧ (h.val j).2 ≠ Sum.inr ()):
    copied entry deadline h=(h.val k).2:=by
  have hi:index entry deadline h=k:=by
    apply (Nat.find_eq_iff (exists_done entry deadline h)).2
    refine ⟨Or.inl hk,fun j hj hd ↦ ?_⟩
    rcases hd with hw | hempty
    · exact (not_lt_of_ge hw.1) (he j hj).1
    · exact (he j hj).2 hempty
  simp only [copied,hi]

/-- A completed absence stays absence if every earlier actual mark lies
strictly before the send window. -/
theorem copied_absent (entry deadline:ℝ) (h:FiniteActionHistory C) (k:ℕ)
    (hk:(h.val k).2=Sum.inr ())
    (he:∀ j,j<k → (h.val j).1 < entry ∧ (h.val j).2 ≠ Sum.inr ()):
    copied entry deadline h=Sum.inr ():=by
  have hi:index entry deadline h=k:=by
    apply (Nat.find_eq_iff (exists_done entry deadline h)).2
    refine ⟨Or.inr hk,fun j hj hd ↦ ?_⟩
    rcases hd with hw | hempty
    · exact (not_lt_of_ge hw.1) (he j hj).1
    · exact (he j hj).2 hempty
  simp only [copied,hi,hk]

end
end MindFormal.A640SharedReports.Buffer
