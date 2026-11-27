import MindFormal.Equations.NativeComparison
import MindFormal.Equations.NativeRestriction
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set

namespace NativeSearch
variable {N : ℕ} {g f : ℝ → Fin N → ℝ} {r H : ℝ}

/-- Translate a native search into elapsed time, preserving its complete
first-event rule, score ranking and fixed priority. -/
def shift (S : NativeSearch g f r H) (c : ℝ) :
    NativeSearch (fun t ↦ g (c + t)) (fun t ↦ f (c + t)) (r - c) (H - c) where
  continuous_guard := by
    intro i
    exact (S.continuous_guard i).comp (continuous_const.add continuous_id).continuousOn
      (fun t ht ↦ by constructor <;> linarith [ht.1, ht.2])
  event := S.event.map (fun p ↦ (p.1 - c, p.2))
  attained := by
    intro t i he
    obtain ⟨⟨s, j⟩, hs, he⟩ := Option.map_eq_some_iff.mp he
    have htime : s - c = t := congrArg Prod.fst he
    have hlabel : j = i := congrArg Prod.snd he
    subst i
    obtain ⟨hr, hH, hq⟩ := S.attained s j hs
    refine ⟨by linarith, by linarith, ?_⟩
    convert hq using 1
    congr 1
    linarith
  earliest := by
    intro t i he s hrs hst j
    obtain ⟨⟨u, k⟩, hu, he⟩ := Option.map_eq_some_iff.mp he
    have htime : u - c = t := congrArg Prod.fst he
    exact S.earliest u k hu (c + s) (by linarith) (by linarith) j
  maximal := by
    intro t i he j hj
    obtain ⟨⟨s, k⟩, hs, he⟩ := Option.map_eq_some_iff.mp he
    have htime : s - c = t := congrArg Prod.fst he
    have hlabel : k = i := congrArg Prod.snd he
    subst i
    have hct : c + t = s := by linarith
    simpa only [hct] using S.maximal s k hs j (by simpa only [hct] using hj)
  priority := by
    intro t i he j hj hv
    obtain ⟨⟨s, k⟩, hs, he⟩ := Option.map_eq_some_iff.mp he
    have htime : s - c = t := congrArg Prod.fst he
    have hlabel : k = i := congrArg Prod.snd he
    subst i
    have hct : c + t = s := by linarith
    exact S.priority s k hs j (by simpa only [hct] using hj) (by simpa only [hct] using hv)
  deferred := by
    intro he t ht j
    have hn : S.event = none := Option.map_eq_none_iff.mp he
    exact S.deferred hn (c + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩ j

/-- Translation has exactly the translated timed mark. -/
theorem shift_event (S : NativeSearch g f r H) (c t : ℝ) (i : Fin N) :
    (S.shift c).event = some (t - c, i) ↔ S.event = some (t, i) := by
  simp only [shift, Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨u, j⟩, hu, he⟩
    have ht : u = t := by have := congrArg Prod.fst he; dsimp at this; linarith
    have hi : j = i := congrArg Prod.snd he
    simpa only [ht, hi] using hu
  · intro h; exact ⟨(t, i), h, rfl⟩

/-- An already searched interval can be discarded. The before-cut hold
is derived from the actual censored search in `resume`; no winner is supplied. -/
def after (S : NativeSearch g f r H) (c : ℝ)
    (before : ∀ t ∈ Ico r c, ∀ i, g t i < 0) :
    NativeSearch g f (max r c) H where
  continuous_guard := fun i ↦ (S.continuous_guard i).mono
    (Icc_subset_Icc (le_max_left _ _) le_rfl)
  event := S.event
  attained := by
    intro t i he
    obtain ⟨hr, ht, hq⟩ := S.attained t i he
    have hc : c ≤ t := by
      by_contra h
      exact (not_lt_of_ge hq) (before t ⟨hr, lt_of_not_ge h⟩ i)
    exact ⟨max_le hr hc, ht, hq⟩
  earliest := by
    intro t i he s hs hst j
    exact S.earliest t i he s ((le_max_left _ _).trans hs) hst j
  maximal := S.maximal
  priority := S.priority
  deferred := by
    intro he t ht
    exact S.deferred he t ⟨(le_max_left _ _).trans ht.1, ht.2⟩

/-- Resume the next search after a closed-prefix deferral. Deferral at c
rules out an event at the cut itself, so a retained endpoint is not duplicated.
The effective release is max(r-c,0), derived from the original clock. -/
def resume (S : NativeSearch g f r H) (c : ℝ) (hc : c ≤ H)
    (empty : (restrictNativeSearch hc S).event = none) :
    NativeSearch (fun t ↦ g (c + t)) (fun t ↦ f (c + t))
      (max r c - c) (H - c) :=
  (S.after c (fun t ht ↦ (restrictNativeSearch hc S).deferred empty t ⟨ht.1, ht.2.le⟩)).shift c

/-- Every resumed hit is the original hit with the cut subtracted. -/
theorem resume_event (S : NativeSearch g f r H) (c : ℝ) (hc : c ≤ H)
    (empty : (restrictNativeSearch hc S).event = none) (t : ℝ) (i : Fin N) :
    (S.resume c hc empty).event = some (t - c, i) ↔ S.event = some (t, i) :=
  (S.after c _).shift_event c t i

/-- The translated release is the nonnegative remaining refractory time. -/
theorem remaining_release (r c : ℝ) : max r c - c = max (r - c) 0 := by
  by_cases h : r ≤ c
  · rw [max_eq_right h, max_eq_right (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left (le_of_not_ge h), max_eq_left (sub_nonneg.mpr (le_of_not_ge h))]

/-- A closed-prefix deferral makes the resumed search strictly unqualified
at elapsed zero whenever it has already been released. -/
theorem resume_zero_unqualified (S : NativeSearch g f r H) (c : ℝ) (hc : c ≤ H)
    (empty : (restrictNativeSearch hc S).event = none) (hr : r ≤ c) (i : Fin N) :
    g (c + 0) i < 0 := by
  simpa using (restrictNativeSearch hc S).deferred empty c ⟨hr, le_rfl⟩ i

end NativeSearch

namespace NativeSchedule
variable {N : ℕ} {g f : ℝ → Fin N → ℝ} {H ρ : ℝ}

/-- A closed native prefix keeps the original releases and censors each
search. A cut-time event is retained, and positive pauses keep all later
events outside a prefix that already deferred. -/
def closedPrefix (S : NativeSchedule g f H ρ) (c : ℝ) (hc : c ≤ H) :
    NativeSchedule g f c ρ where
  positive_pause := S.positive_pause
  release := S.release
  initial_release := S.initial_release
  search := fun k ↦ restrictNativeSearch hc (S.search k)
  next_release := by
    intro k t i he
    exact S.next_release k t i ((censorNativeEvent_some c _ _).mp he).1
  terminal := by
    intro k he
    change censorNativeEvent c (S.search k).event = none at he
    change censorNativeEvent c (S.search (k + 1)).event = none
    cases hk : (S.search k).event with
    | none => rw [S.terminal k hk]; rfl
    | some p =>
      have hcp : c < p.1 := by
        by_contra h
        simp [hk, censorNativeEvent, le_of_not_gt h] at he
      cases hj : (S.search (k + 1)).event with
      | none => rfl
      | some q =>
        have hq := ((S.search (k + 1)).attained q.1 q.2 hj).1
        rw [S.next_release k p.1 p.2 hk] at hq
        have hnc : ¬q.1 ≤ c := by linarith [S.positive_pause]
        simp [censorNativeEvent, hnc]

end NativeSchedule
end
end MindFormal
