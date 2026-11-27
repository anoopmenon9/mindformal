import MindFormal.Equations.Foundations
set_option linter.style.header false

namespace MindFormal
noncomputable section
open MeasureTheory

/-- 02.12, IV/V: a finite-horizon native search, censored at H. `guard` is the
action score minus threshold or min(activity-awareness, attention-threshold).
`score` is the score used to rank eligible labels; Fin order is fixed priority.
These are definitions of the search, not a prescribed winning label. -/
structure NativeSearch {N : ℕ} (guard score : ℝ → Fin N → ℝ) (release H : ℝ) where
  /-- 02.12.
  Each candidate's qualification read is continuous on the search interval [release,H]. -/
  continuous_guard : ∀ i, ContinuousOn (fun t ↦ guard t i) (Set.Icc release H)
  /-- 02.12 native records: absent means deferral through H; present is time and label. -/
  event : Option (ℝ × Fin N)
  /-- 02.12 first attained hit: a recorded label qualifies within the search interval. -/
  attained : ∀ t i, event = some (t, i) → release ≤ t ∧ t ≤ H ∧ 0 ≤ guard t i
  /-- 02.12.
  Whenever an event is recorded, every candidate is strictly unqualified from release up to,
  but excluding, the recorded time. -/
  earliest : ∀ t i, event = some (t, i) →
    ∀ s, release ≤ s → s < t → ∀ j, guard s j < 0
  /-- 02.12 IV/V: at the hit the largest score among eligible candidates is selected. -/
  maximal : ∀ t i, event = some (t, i) →
    ∀ j, 0 ≤ guard t j → score t j ≤ score t i
  /-- 02.12 fixed priority resolves equal scores among eligible candidates. -/
  priority : ∀ t i, event = some (t, i) →
    ∀ j, 0 ≤ guard t j → score t j = score t i → i ≤ j
  /-- 02.12.
  An absent event requires every candidate to be strictly unqualified at every time in
  [release,H]. This field constrains that search interval. -/
  deferred : event = none → ∀ t ∈ Set.Icc release H, ∀ i, guard t i < 0

/-- 02.12: successive native searches with a positive refractory interval.
Later releases are linked to the actual earlier event, never to a nominal time.
Slots after deferral remain deferred. Focus and action use separate instances. -/
structure NativeSchedule {N : ℕ} (guard score : ℝ → Fin N → ℝ) (H pause : ℝ) where
  /-- 02.12 and IV/V: the refractory interval is strictly positive. -/
  positive_pause : 0 < pause
  /-- 02.12 IV/V: release times, with unused slots allowed beyond the horizon. -/
  release : ℕ → ℝ
  /-- 02.12 IV/V: the initial search opens at zero. -/
  initial_release : release 0 = 0
  /-- 02.12: each slot obeys the same native first-hit definition. -/
  search : ∀ n, NativeSearch guard score (release n) H
  /-- 02.12 refractory rule: the next search opens one pause after the actual event. -/
  next_release : ∀ n t i, (search n).event = some (t, i) → release (n + 1) = t + pause
  /-- 02.12 censored records: no later event can follow deferral through H. -/
  terminal : ∀ n, (search n).event = none → (search (n + 1)).event = none

/-- 03.10: for any finite nonempty set of eligible labels and arbitrary real
scores, a label maximizes the scores and is first in the fixed order among all
equal-score maximizers. This proves the finite selection step of IV/V; it
requires no independence or continuity of the ranking scores. -/
theorem finite_priority_max {N : ℕ} (eligible : Finset (Fin N)) (score : Fin N → ℝ)
    (hne : eligible.Nonempty) :
    ∃ i ∈ eligible, (∀ j ∈ eligible, score j ≤ score i) ∧
      ∀ j ∈ eligible, score j = score i → i ≤ j := by
  classical
  obtain ⟨k, hk, hmax⟩ := eligible.exists_max_image score hne
  let tied := eligible.filter (fun j ↦ score j = score k)
  have htied : tied.Nonempty := ⟨k, by simp [tied, hk]⟩
  let i := tied.min' htied
  have hi : i ∈ tied := Finset.min'_mem tied htied
  have hiex := Finset.mem_filter.mp hi
  refine ⟨i, hiex.1, ?_, ?_⟩
  · intro j hj
    rw [hiex.2]
    exact hmax j hj
  · intro j hj he
    exact Finset.min'_le tied j (Finset.mem_filter.mpr ⟨hj, he.trans hiex.2⟩)

/-- 03.10: for a finite candidate family whose qualification guards are
continuous on the closed interval from release to H, a native search exists,
with arbitrary real ranking scores and the fixed label priority. This includes
empty candidate sets and empty search intervals. The earliest hit and its label
are constructed from the paths; constructing an admitted stochastic run remains
outside this pathwise result. -/
theorem native_search_exists {N : ℕ} (guard score : ℝ → Fin N → ℝ) (release H : ℝ)
    (hc : ∀ i, ContinuousOn (fun t ↦ guard t i) (Set.Icc release H)) :
    Nonempty (NativeSearch guard score release H) := by
  classical
  let hits : Set ℝ := ⋃ i, {t ∈ Set.Icc release H | 0 ≤ guard t i}
  have hclosed : IsClosed hits := isClosed_iUnion_of_finite fun i ↦
    isClosed_Icc.isClosed_le continuousOn_const (hc i)
  have hmem : ∀ t, t ∈ hits ↔ t ∈ Set.Icc release H ∧ ∃ i, 0 ≤ guard t i := by
    intro t
    simp only [hits, Set.mem_iUnion, Set.mem_ofPred_eq]
    aesop
  by_cases hn : hits.Nonempty
  · have hbounded : BddBelow hits := ⟨release, fun t ht ↦ ((hmem t).mp ht).1.1⟩
    let t := sInf hits
    have ht : t ∈ hits := hclosed.csInf_mem hn hbounded
    obtain ⟨htime, k, hk⟩ := (hmem t).mp ht
    let eligible := Finset.univ.filter (fun i ↦ 0 ≤ guard t i)
    have he : eligible.Nonempty := ⟨k, by simp [eligible, hk]⟩
    obtain ⟨i, hi, hmax, hpriority⟩ := finite_priority_max eligible (score t) he
    have hiq : 0 ≤ guard t i := (Finset.mem_filter.mp hi).2
    refine ⟨{
      continuous_guard := hc
      event := some (t, i)
      attained := ?_
      earliest := ?_
      maximal := ?_
      priority := ?_
      deferred := ?_
    }⟩
    · intro s j h
      cases Option.some.inj h
      exact ⟨htime.1, htime.2, hiq⟩
    · intro s j h
      cases Option.some.inj h
      intro u hu hut l
      by_contra hneg
      have huHit : u ∈ hits := (hmem u).mpr
        ⟨⟨hu, hut.le.trans htime.2⟩, l, le_of_not_gt hneg⟩
      exact (not_lt_of_ge (csInf_le hbounded huHit)) hut
    · intro s j h
      cases Option.some.inj h
      intro l hl
      exact hmax l (by simp [eligible, hl])
    · intro s j h
      cases Option.some.inj h
      intro l hl hscore
      exact hpriority l (by simp [eligible, hl]) hscore
    · simp
  · refine ⟨{
      continuous_guard := hc
      event := none
      attained := by simp
      earliest := by simp
      maximal := by simp
      priority := by simp
      deferred := ?_
    }⟩
    intro _ t ht i
    by_contra hneg
    exact hn ⟨t, (hmem t).mpr ⟨ht, i, le_of_not_gt hneg⟩⟩

/-- 03.10: two native searches on the same finite family of guards, ranking
scores, release and horizon have exactly the same optional event. This includes
the deferral case and all score ties; it proves uniqueness of the event without
assuming a winner or a positive event probability. -/
theorem native_event_unique {N : ℕ} {guard score : ℝ → Fin N → ℝ} {release H : ℝ}
    (left right : NativeSearch guard score release H) : left.event = right.event := by
  cases hl : left.event with
  | none =>
    cases hr : right.event with
    | none => rfl
    | some p =>
      have h := right.attained p.1 p.2 hr
      exact False.elim ((not_lt_of_ge h.2.2) (left.deferred hl p.1 ⟨h.1, h.2.1⟩ p.2))
  | some p =>
    rcases p with ⟨t, i⟩
    cases hr : right.event with
    | none =>
      have h := left.attained t i hl
      exact False.elim ((not_lt_of_ge h.2.2) (right.deferred hr t ⟨h.1, h.2.1⟩ i))
    | some p =>
      rcases p with ⟨s, j⟩
      have ha := left.attained t i hl
      have hb := right.attained s j hr
      have hts : t = s := by
        apply le_antisymm
        · by_contra h
          exact (not_lt_of_ge hb.2.2) (left.earliest t i hl s hb.1 (lt_of_not_ge h) j)
        · by_contra h
          exact (not_lt_of_ge ha.2.2) (right.earliest s j hr t ha.1 (lt_of_not_ge h) i)
      subst s
      have hscores : score t i = score t j := le_antisymm
        (right.maximal t j hr i ha.2.2) (left.maximal t i hl j hb.2.2)
      have hij : i = j := le_antisymm
        (left.priority t i hl j hb.2.2 hscores.symm)
        (right.priority t j hr i ha.2.2 hscores)
      subst j
      rfl

end
end MindFormal
