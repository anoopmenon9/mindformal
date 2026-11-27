import MindFormal.Equations.NativeCompletion
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set

/-- Transport equal guard, score and release descriptions without changing
the selected event. This is a representation change, not a new search. -/
def NativeSearch.reindex {N : ℕ} {g f g' f' : ℝ → Fin N → ℝ} {r r' H : ℝ}
    (S : NativeSearch g f r H) (hg : g = g') (hf : f = f') (hr : r = r') :
    NativeSearch g' f' r' H := by
  subst g' f' r'
  exact S

/-- Reindexing a search preserves its event, including deferral. -/
theorem NativeSearch.reindex_event {N : ℕ} {g f g' f' : ℝ → Fin N → ℝ} {r r' H : ℝ}
    (S : NativeSearch g f r H) (hg : g = g') (hf : f = f') (hr : r = r') :
    (S.reindex hg hf hr).event = S.event := by
  subst g' f' r'
  rfl

/-- A native event is exactly an attained first qualification and the
current maximum with fixed priority. This also handles qualified releases. -/
theorem native_event_iff {N : ℕ} {g f : ℝ → Fin N → ℝ} {r H t : ℝ}
    (S : NativeSearch g f r H) (i : Fin N) :
    S.event = some (t, i) ↔
      r ≤ t ∧ t ≤ H ∧ 0 ≤ g t i ∧
      (∀ s, r ≤ s → s < t → ∀ j, g s j < 0) ∧
      (∀ j, 0 ≤ g t j → f t j ≤ f t i) ∧
      (∀ j, 0 ≤ g t j → f t j = f t i → i ≤ j) := by
  constructor
  · intro h
    exact ⟨(S.attained t i h).1, (S.attained t i h).2.1,
      (S.attained t i h).2.2, S.earliest t i h, S.maximal t i h, S.priority t i h⟩
  · rintro ⟨hrt, htH, hq, hb, hm, hp⟩
    obtain ⟨s, j, he, hst⟩ := native_qualified_by S ⟨hrt, htH⟩ i hq
    have ha := S.attained s j he
    have hs : s = t := le_antisymm hst (by
      by_contra hn
      exact (not_lt_of_ge ha.2.2) (hb s ha.1 (lt_of_not_ge hn) j))
    subst s
    have hv : f t j = f t i := le_antisymm (hm j ha.2.2) (S.maximal t j he i hq)
    have hj : j = i := le_antisymm (S.priority t j he i hq hv.symm) (hp j ha.2.2 hv)
    simpa [hj] using he

/-- No event is equivalent to strict nonqualification throughout the
eligible interval; this includes an empty output mask and an empty interval. -/
theorem native_none_iff {N : ℕ} {g f : ℝ → Fin N → ℝ} {r H : ℝ}
    (S : NativeSearch g f r H) :
    S.event = none ↔ ∀ t ∈ Icc r H, ∀ i, g t i < 0 := by
  refine ⟨S.deferred, fun h ↦ ?_⟩
  cases he : S.event with
  | none => rfl
  | some p =>
    have ha := S.attained p.1 p.2 he
    exact False.elim ((not_lt_of_ge ha.2.2) (h p.1 ⟨ha.1,ha.2.1⟩ p.2))

/-- TX1 paragraph 4: increasing the accepting score and decreasing every
rival through a common first search preserves acceptance, including ties.
The functions are whole paths, not endpoint means. -/
theorem native_acceptance_mono {N : ℕ} (mask : Fin N → Bool) (bar : ℝ)
    {f f' : ℝ → Fin N → ℝ} {r H : ℝ}
    (S : NativeSearch (fun t i ↦ if mask i then f t i - bar else -1) f r H)
    (S' : NativeSearch (fun t i ↦ if mask i then f' t i - bar else -1) f' r H)
    (w : Fin N)
    (hw : ∀ t ∈ Icc r H, f t w ≤ f' t w)
    (hj : ∀ t ∈ Icc r H, ∀ j, j ≠ w → f' t j ≤ f t j)
    {t : ℝ} (hit : S.event = some (t, w)) :
    ∃ s ≤ t, S'.event = some (s,w) := by
  obtain ⟨hrt,htH,hq⟩ := S.attained t w hit
  have hmask : mask w = true := by
    split_ifs at hq with h
    · exact h
    · norm_num at hq
  rw [ite_eq_left hmask] at hq
  have hq' : 0 ≤ (if mask w then f' t w - bar else -1) := by
    rw [ite_eq_left hmask]
    linarith [hw t ⟨hrt,htH⟩]
  obtain ⟨s,j,he,hst⟩ := native_qualified_by S' ⟨hrt,htH⟩ w hq'
  obtain ⟨hrs,hsH,hsq⟩ := S'.attained s j he
  have hjw : j = w := by
    by_contra hne
    have hjmask : mask j = true := by
      split_ifs at hsq with h
      · exact h
      · norm_num at hsq
    rw [ite_eq_left hjmask] at hsq
    have hm := hj s ⟨hrs,hsH⟩ j hne
    have heq : s = t := by
      apply le_antisymm hst
      by_contra hn
      have hb := S.earliest t w hit s hrs (lt_of_not_ge hn) j
      rw [ite_eq_left hjmask] at hb
      linarith
    subst s
    have hmax := S.maximal t w hit j (by rw [ite_eq_left hjmask]; linarith)
    have hmax' := S'.maximal t j he w hq'
    have hinc := hw t ⟨hrt,htH⟩
    have he1 : f t j = f t w := by linarith
    have he2 : f' t w = f' t j := by linarith
    have hpr := S.priority t w hit j (by rw [ite_eq_left hjmask]; linarith) he1
    have hpr' := S'.priority t j he w hq' he2
    exact hne (le_antisymm hpr' hpr)
  subst j
  exact ⟨s,hst,he⟩

end
end MindFormal
