import MindFormal.Run.A640SharedReports.Buffer
import MindFormal.Run.HistorySplice
import MindFormal.Run.GroupsWorld.NativeMargins

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Buffer
noncomputable section
open Set MeasureTheory GroupsWorld
attribute [local instance] Classical.decEq Classical.propDecidable

variable {C:Type*}

def Separated (pause:ℝ) (h:FiniteActionHistory C):Prop:=
  ∀ n m c d,n < m → (h.val n).2=Sum.inl c → (h.val m).2=Sum.inl d →
    (h.val n).1+pause ≤ (h.val m).1

theorem separated_native {N:ℕ} {guard score:ℝ→Fin N→ℝ} {H pause:ℝ}
    (s:NativeSchedule guard score H pause):Separated pause (nativeActionHistory s):=by
  intro n m c d hnm hn hm
  cases hen:(s.search n).event with
  | none => simp [nativeActionHistory,hen,emptyActionSlot] at hn
  | some p =>
    cases hem:(s.search m).event with
    | none => simp [nativeActionHistory,hem,emptyActionSlot] at hm
    | some q =>
      change (match (s.search n).event with | none => emptyActionSlot (Fin N) | some z => (z.1,Sum.inl z.2)).1+pause ≤
        (match (s.search m).event with | none => emptyActionSlot (Fin N) | some z => (z.1,Sum.inl z.2)).1
      rw [hen,hem]
      exact native_event_separated s hnm hen hem

theorem copied_iff {entry deadline pause:ℝ} (h:FiniteActionHistory C)
    (hh:ChronologicalHistory h) (hs:Separated pause h) (hw:deadline-entry<pause) (c:C):
    copied entry deadline h=Sum.inl c ↔
      ∃ k,entry≤(h.val k).1 ∧ (h.val k).1≤deadline ∧ (h.val k).2=Sum.inl c:=by
  constructor
  · intro hc
    have hn:copied entry deadline h≠Sum.inr ():=by rw [hc];simp
    have hi:=copied_actual entry deadline h hn
    exact ⟨index entry deadline h,hi.1,hi.2.1,hc⟩
  · rintro ⟨k,hk0,hk1,hkc⟩
    have hfirst:=copied_first entry deadline h k
      ⟨hk0,hk1,by rw [hkc];simp⟩ (by
        intro j hj
        obtain ⟨d,hd⟩:=hh.2.2.1 j k c hj hkc
        refine ⟨?_,by rw [hd];simp⟩
        have hsep:=hs j k d c hj hd hkc
        linarith)
    exact hfirst.trans hkc

theorem window_unique {entry deadline pause:ℝ} (h:FiniteActionHistory C)
    (hs:Separated pause h) (hw:deadline-entry<pause)
    {n m:ℕ} (hn:inWindow entry deadline h n) (hm:inWindow entry deadline h m):n=m:=by
  obtain ⟨c,hc⟩:(∃ c,(h.val n).2=Sum.inl c):=by
    cases he:(h.val n).2 with
    | inl c => exact ⟨c,rfl⟩
    | inr u => cases u;exact False.elim (hn.2.2 he)
  obtain ⟨d,hd⟩:(∃ d,(h.val m).2=Sum.inl d):=by
    cases he:(h.val m).2 with
    | inl d => exact ⟨d,rfl⟩
    | inr u => cases u;exact False.elim (hm.2.2 he)
  rcases lt_trichotomy n m with hnm|he|hmn
  · have hb:=hs n m c d hnm hc hd;linarith [hn.1,hm.2.1]
  · exact he
  · have hb:=hs m n d c hmn hd hc;linarith [hm.1,hn.2.1]


theorem separated_past {pause t:ℝ} {h:FiniteActionHistory C}
    (hs:Separated pause h):Separated pause (actionPast t h):=by
  intro n m c d hnm hn hm
  have hslot {k:ℕ} {c:C} (hc:((actionPast t h).val k).2=Sum.inl c):
      (actionPast t h).val k=h.val k:=by
    simp only [actionPast] at hc ⊢
    split_ifs with ht
    · rfl
    · simp [ht,emptyActionSlot] at hc
  have hn':=hslot hn
  have hm':=hslot hm
  rw [hn'] at hn
  rw [hm'] at hm
  rw [hn',hm']
  exact hs n m c d hnm hn hm

theorem copied_past_iff {entry deadline pause t:ℝ} (h:FiniteActionHistory C)
    (hh:ChronologicalHistory h) (hs:Separated pause h) (hw:deadline-entry < pause)
    (ht:deadline < t) (c:C):
    copied entry deadline (actionPast t h)=Sum.inl c ↔ copied entry deadline h=Sum.inl c:=by
  rw [copied_iff _ (actionPast_chronological hh t) (separated_past hs) hw,
    copied_iff h hh hs hw]
  constructor
  · rintro ⟨k,hk0,hk1,hkc⟩
    have he:(actionPast t h).val k=h.val k:=by
      simp only [actionPast] at hkc ⊢
      split_ifs with hk
      · rfl
      · simp [hk,emptyActionSlot] at hkc
    rw [he] at hk0 hk1 hkc
    exact ⟨k,hk0,hk1,hkc⟩
  · rintro ⟨k,hk0,hk1,hkc⟩
    have he:(actionPast t h).val k=h.val k:=by simp [actionPast,lt_of_le_of_lt hk1 ht]
    exact ⟨k,by rwa [he],by rwa [he],by rwa [he]⟩

/-- The refractory separation bounds the actual occupied indices in any
short window. No correct-label or successful-read event is required. -/
theorem window_ncard_le_one {entry deadline pause:ℝ} (h:FiniteActionHistory C)
    (hs:Separated pause h) (hw:deadline-entry < pause):
    {k | inWindow entry deadline h k}.ncard≤1:=by
  have hsub:Set.Subsingleton {k | inWindow entry deadline h k}:=by
    intro n hn m hm
    exact window_unique h hs hw hn hm
  exact (Set.ncard_le_one hsub.finite).mpr hsub


end
end MindFormal.A640SharedReports.Buffer
