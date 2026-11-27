import MindFormal.Chapters.Ch16.A705SharedDescriptions.PairMind

set_option linter.style.header false
set_option linter.style.longLine false

/-! 19.29 part 6: the pair's 36 original sources are independent and each noisy coordinate
has its own: every link, activity and value coordinate of either mind loads exactly one
source with unit weight, traces load none, and no source is shared. -/

namespace MindFormal.A705SharedDescriptions

theorem pairSource_inj : ∀ (c c' : CoordinateIndex (Fin 3) 2 Unit Unit) (s : Fin 18),
    pairSource c = some s → pairSource c' = some s → c = c' := by decide

theorem pairLoading_binary (a : Bool) (c : CoordinateIndex (Fin 3) 2 Unit Unit) (j : Fin 36) :
    pairLoading a c j = 0 ∨ pairLoading a c j = 1 := by
  unfold pairLoading
  split
  · split_ifs <;> simp
  · simp

theorem pairLoading_trace (a : Bool) (i : Fin 3) (l : Unit) (j : Fin 36) :
    pairLoading a (.inr (.inr (.inr (i, l)))) j = 0 := rfl

theorem pairLoading_own (a : Bool) (c : CoordinateIndex (Fin 3) 2 Unit Unit)
    (hc : ∀ i l, c ≠ .inr (.inr (.inr (i, l)))) : ∃ j, pairLoading a c j = 1 := by
  obtain ⟨s, hs⟩ : ∃ s, pairSource c = some s := by
    rcases c with ⟨i, k⟩ | i | ⟨i, b, t⟩ | ⟨i, l⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact absurd rfl (hc i l)
  refine ⟨⟨s.val + (if a then 18 else 0), by have := s.isLt; split_ifs <;> omega⟩, ?_⟩
  unfold pairLoading
  rw [hs]
  simp

theorem pairLoading_ne_zero {a : Bool} {c : CoordinateIndex (Fin 3) 2 Unit Unit} {j : Fin 36}
    (h : pairLoading a c j ≠ 0) :
    ∃ s, pairSource c = some s ∧ j.val = s.val + (if a then 18 else 0) := by
  unfold pairLoading at h
  split at h
  · rename_i s hs
    refine ⟨s, hs, ?_⟩
    by_contra hne
    exact h (ite_eq_right hne)
  · exact absurd rfl h

theorem pairLoading_distinct (a a' : Bool) (c c' : CoordinateIndex (Fin 3) 2 Unit Unit) (j : Fin 36)
    (h : pairLoading a c j ≠ 0) (h' : pairLoading a' c' j ≠ 0) : a = a' ∧ c = c' := by
  obtain ⟨s, hs, hj⟩ := pairLoading_ne_zero h
  obtain ⟨s', hs', hj'⟩ := pairLoading_ne_zero h'
  have hs1 := s.isLt
  have hs2 := s'.isLt
  have ha : a = a' := by
    cases a <;> cases a' <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hj hj' <;>
      first | rfl | omega
  subst ha
  have hss : s = s' := by
    apply Fin.ext
    cases a <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hj hj' <;> omega
  subst hss
  exact ⟨rfl, pairSource_inj c c' s hs hs'⟩

end MindFormal.A705SharedDescriptions
