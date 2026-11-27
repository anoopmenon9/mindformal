import MindFormal.Equations.NativeRecursion
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section
open Set

theorem native_search_retest {N : ℕ} {g f v : ℝ → Fin N → ℝ} {r H : ℝ}
    (S : NativeSearch g v r H) (T : NativeSearch f v r H)
    (hq : ∀ t i, 0 ≤ f t i ↔ 0 ≤ g t i) : S.event = T.event := by
  let R : NativeSearch f v r H := {
    continuous_guard := T.continuous_guard
    event := S.event
    attained := fun t i he ↦
      ⟨(S.attained t i he).1,(S.attained t i he).2.1,
        (hq t i).mpr (S.attained t i he).2.2⟩
    earliest := by
      intro t i he s hs ht j
      exact lt_of_not_ge fun hf ↦
        (not_lt_of_ge ((hq s j).mp hf)) (S.earliest t i he s hs ht j)
    maximal := fun t i he j hj ↦ S.maximal t i he j ((hq t j).mp hj)
    priority := fun t i he j hj hv ↦ S.priority t i he j ((hq t j).mp hj) hv
    deferred := by
      intro he t ht i
      exact lt_of_not_ge fun hf ↦
        (not_lt_of_ge ((hq t i).mp hf)) (S.deferred he t ht i) }
  exact native_event_unique R T

theorem native_schedule_retest {N : ℕ} {g f v : ℝ → Fin N → ℝ} {H p : ℝ}
    (S : NativeSchedule g v H p) (T : NativeSchedule f v H p)
    (hq : ∀ t i, 0 ≤ f t i ↔ 0 ≤ g t i) :
    ∀ k, (S.search k).event = (T.search k).event := by
  have step (k : ℕ) (hr : T.release k = S.release k) :
      (S.search k).event = (T.search k).event := by
    let R : NativeSearch f v (S.release k) H := hr ▸ T.search k
    have cast_event {a b : ℝ} (he : a = b) (X : NativeSearch f v a H) :
        (he ▸ X : NativeSearch f v b H).event = X.event := by
      subst b
      rfl
    exact (native_search_retest (S.search k) R hq).trans (cast_event hr (T.search k))
  intro k
  induction k with
  | zero => exact step 0 (T.initial_release.trans S.initial_release.symm)
  | succ k ih =>
    cases hs : (S.search k).event with
    | none =>
      have ht : (T.search k).event = none := ih.symm.trans hs
      rw [T.terminal k ht,S.terminal k hs]
    | some e =>
      have ht : (T.search k).event = some e := ih.symm.trans hs
      exact step (k+1) ((T.next_release k e.1 e.2 ht).trans
        (S.next_release k e.1 e.2 hs).symm)

/-- Collapsing all labels preserves a native search's optional first time
when coarse qualification is exactly existence of a qualified fine label. -/
theorem native_search_project {N : ℕ} {g v : ℝ → Fin N → ℝ}
    {f w : ℝ → Fin 1 → ℝ} {r H : ℝ}
    (S : NativeSearch g v r H) (T : NativeSearch f w r H)
    (hq : ∀ t ∈ Icc r H, 0 ≤ f t 0 ↔ ∃ i, 0 ≤ g t i) :
    T.event = S.event.map (fun p ↦ (p.1, (0 : Fin 1))) := by
  cases hs : S.event with
  | none =>
    cases ht : T.event with
    | none => rfl
    | some p =>
      have ha := T.attained p.1 p.2 ht
      have hp : p.2 = 0 := Subsingleton.elim _ _
      obtain ⟨i, hi⟩ := (hq p.1 ⟨ha.1,ha.2.1⟩).mp (hp ▸ ha.2.2)
      exact False.elim ((not_lt_of_ge hi) (S.deferred hs p.1 ⟨ha.1,ha.2.1⟩ i))
  | some p =>
    have ha := S.attained p.1 p.2 hs
    have hf := (hq p.1 ⟨ha.1,ha.2.1⟩).mpr ⟨p.2,ha.2.2⟩
    cases ht : T.event with
    | none =>
      exact False.elim ((not_lt_of_ge hf) (T.deferred ht p.1 ⟨ha.1,ha.2.1⟩ 0))
    | some q =>
      have hb := T.attained q.1 q.2 ht
      have hq0 : q.2 = 0 := Subsingleton.elim _ _
      obtain ⟨j,hj⟩ := (hq q.1 ⟨hb.1,hb.2.1⟩).mp (hq0 ▸ hb.2.2)
      have he : p.1 = q.1 := by
        apply le_antisymm
        · by_contra h
          exact (not_lt_of_ge hj)
            (S.earliest p.1 p.2 hs q.1 hb.1 (lt_of_not_ge h) j)
        · by_contra h
          exact (not_lt_of_ge hf)
            (T.earliest q.1 q.2 ht p.1 ha.1 (lt_of_not_ge h) 0)
      change some q = some (p.1, (0 : Fin 1))
      exact congrArg some (Prod.ext he.symm hq0)

/-- Projection preserves every successive actual release, including the
terminal absence markers. There is no assumed successful event or calendar. -/
theorem native_schedule_project {N : ℕ} {g v : ℝ → Fin N → ℝ}
    {f w : ℝ → Fin 1 → ℝ} {H p : ℝ}
    (S : NativeSchedule g v H p) (T : NativeSchedule f w H p)
    (hq : ∀ t, 0 ≤ f t 0 ↔ ∃ i, 0 ≤ g t i) :
    ∀ k, (T.search k).event =
      (S.search k).event.map (fun e ↦ (e.1, (0 : Fin 1))) := by
  have step (k : ℕ) (hr : T.release k = S.release k) :
      (T.search k).event = (S.search k).event.map (fun e ↦ (e.1, (0 : Fin 1))) := by
    let R : NativeSearch f w (S.release k) H := hr ▸ T.search k
    have cast_event {a b : ℝ} (he : a = b) (X : NativeSearch f w a H) :
        (he ▸ X : NativeSearch f w b H).event = X.event := by
      subst b
      rfl
    have hR : R.event = (T.search k).event := cast_event hr (T.search k)
    exact hR.symm.trans (native_search_project (S.search k) R (fun t _ ↦ hq t))
  intro k
  induction k with
  | zero => exact step 0 (T.initial_release.trans S.initial_release.symm)
  | succ k ih =>
    cases hs : (S.search k).event with
    | none =>
      have ht : (T.search k).event = none := by simpa [hs] using ih
      simp only [T.terminal k ht, S.terminal k hs, Option.map_none]
    | some e =>
      have ht : (T.search k).event = some (e.1,0) := by simpa [hs] using ih
      exact step (k+1) ((T.next_release k e.1 0 ht).trans
        (S.next_release k e.1 e.2 hs).symm)

/-- Primitive pauses can be compared without rewriting dependent schedule
construction proofs. -/
theorem native_schedule_project_parameters {N : ℕ} {g v : ℝ → Fin N → ℝ}
    {f w : ℝ → Fin 1 → ℝ} {H p p' : ℝ}
    (S : NativeSchedule g v H p) (T : NativeSchedule f w H p') (hp : p = p')
    (hq : ∀ t, 0 ≤ f t 0 ↔ ∃ i, 0 ≤ g t i) :
    ∀ k, (T.search k).event =
      (S.search k).event.map (fun e ↦ (e.1, (0 : Fin 1))) := by
  subst p'
  exact native_schedule_project S T hq

theorem native_schedule_retest_parameters {N : ℕ} {g f v w : ℝ → Fin N → ℝ}
    {H p p' : ℝ} (S : NativeSchedule g v H p) (T : NativeSchedule f w H p')
    (hp : p = p') (hv : v = w) (hq : ∀ t i, 0 ≤ f t i ↔ 0 ≤ g t i) :
    ∀ k, (S.search k).event = (T.search k).event := by
  subst p'
  subst w
  exact native_schedule_retest S T hq

end
end MindFormal.CompanionNoisePilot
