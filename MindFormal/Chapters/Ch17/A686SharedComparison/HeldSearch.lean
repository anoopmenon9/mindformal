import MindFormal.Chapters.Ch17.A640Standards.WorkedNumerics

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A686SharedComparison
noncomputable section
open Set A640Standards.HeldPool A640Standards.HeldPool.Worked

/-- RM1.18's zero-start held activities, with every residual port in P. -/
def heldActivity (P : ℝ) (t : ℝ) (i : Fin 2) : ℝ :=
  referenceActivity 1 (max (exampleSupport i / P - 1 / 10) 0) 0 t

/-- The independently declared requirements are subtracted before search.
Thus all first contacts have the same ranking score zero; Fin order resolves ties. -/
def heldScore (P : ℝ) (t : ℝ) (i : Fin 2) : ℝ :=
  heldActivity P t i - exampleNeed i

/-- The actual deterministic held search: release zero, deadline H, both
outputs eligible, continuous qualification, current score and fixed Fin priority.
Its event is constructed from the paths, without specifying a winning label. -/
def heldSearch (P H : ℝ) : NativeSearch (heldScore P) (heldScore P) 0 H :=
  Classical.choice (native_search_exists (heldScore P) (heldScore P) 0 H (by
    intro i
    unfold heldScore heldActivity referenceActivity
    fun_prop))

/-- Decode the actual completed search, preserving deferral. -/
def heldChoice (P H : ℝ) : Option (Fin 2) := (heldSearch P H).event.map Prod.snd

/-- At H=3 the decoder is proved completed below; the default is not used. -/
def heldAct (P : ℝ) : Fin 2 := (heldChoice P 3).getD 0

/-- The two original FirstAt witnesses, with the exact functions used by
heldSearch. This is a theorem about the search paths, not an assumed winner. -/
theorem held_firstAt :
    (∃ t ≤ 3, FirstAt (fun i t ↦ heldActivity 3 t i) exampleNeed t 1) ∧
    (∃ t ≤ 3, FirstAt (fun i t ↦ heldActivity (9 / 2) t i) exampleNeed t 0) :=
  example_winners

/-- The installed complete finite-race theorem, used with zero error,
derives the two events of the declared searches. -/
theorem held_events_exist :
    (∃ t ∈ Icc (0 : ℝ) 3, (heldSearch 3 3).event = some (t, 1)) ∧
    (∃ t ∈ Icc (0 : ℝ) 3, (heldSearch (9 / 2) 3).event = some (t, 0)) := by
  have run (P : ℝ) (w : Fin 2)
      (deadline : exampleNeed w ≤ heldActivity P 3 w)
      (pairs : ∀ j : Fin 2, j ≠ w →
        exampleNeed w * max (exampleSupport j / P - 1 / 10) 0 <
          exampleNeed j * max (exampleSupport w / P - 1 / 10) 0) :
      ∃ t ∈ Icc (0 : ℝ) 3, (heldSearch P 3).event = some (t, w) := by
    let S := (heldSearch P 3).reindex
      (show heldScore P = (fun t i ↦ if true then heldScore P t i - 0 else -1) by simp)
      rfl rfl
    simpa only [S, NativeSearch.reindex_event] using native_finite_inner (fun _ ↦ true) 0 1 3 0
      (fun j ↦ max (exampleSupport j / P - 1 / 10) 0) exampleNeed (heldScore P) S
      (by norm_num) (by norm_num) (by norm_num)
      (by intro j; fin_cases j <;> norm_num [exampleNeed])
      (by intro t ht j; simp [heldScore, heldActivity]) w rfl
      (by simpa only [add_zero, heldActivity] using deadline)
      (by intro j hj _ _; simpa only [add_zero, sub_zero] using pairs j hj)
  obtain ⟨_, hd, hf, _⟩ := example_bits
  constructor
  · apply run 3 1
    · change (1 / 10 : ℝ) ≤ heldActivity 3 3 1
      rw [heldActivity, activity_reference]
      norm_num [exampleSupport] at hd ⊢
      linarith
    · intro j hj
      fin_cases j <;> norm_num [exampleSupport, exampleNeed] at *
  · apply run (9 / 2) 0
    · simpa [heldActivity, activity_reference, exampleSupport, exampleNeed] using hf
    · intro j hj
      fin_cases j <;> norm_num [exampleSupport, exampleNeed] at *

/-- A completed event of the declared held search occurs at the solved
passage time. This uses attained qualification and the full earliest-hit field. -/
theorem held_event_time {P H t : ℝ} {i : Fin 2}
    (hit : (heldSearch P H).event = some (t, i))
    (hn : 0 < exampleNeed i)
    (hr : exampleNeed i < max (exampleSupport i / P - 1 / 10) 0) :
    t = passageTime 1 (max (exampleSupport i / P - 1 / 10) 0) 0 (exampleNeed i) := by
  have ha := (heldSearch P H).attained t i hit
  have hq : exampleNeed i ≤ heldActivity P t i := by
    have := ha.2.2
    simpa only [heldScore, sub_nonneg] using this
  apply le_antisymm
  · by_contra h
    have hb := (heldSearch P H).earliest t i hit _
      (passageTime_pos (by norm_num : (0 : ℝ) < 1) hn hr).le (lt_of_not_ge h) i
    have he := referenceActivity_at_passage (by norm_num : (0 : ℝ) < 1) hn hr
    change referenceActivity 1 _ 0 _ - exampleNeed i < 0 at hb
    rw [he] at hb
    linarith
  · exact (qualification_iff (by norm_num : (0 : ℝ) < 1) hn hr).mp hq

/-- RM1.19's two completed held events and their actual decoded choices.
No desired event is supplied as a hypothesis. -/
theorem held_binding :
    (heldSearch 3 3).event = some (Real.log (7 / 4), 1) ∧
    (heldSearch (9 / 2) 3).event = some (Real.log (23 / 5), 0) ∧
    heldChoice 3 3 = some 1 ∧ heldChoice (9 / 2) 3 = some 0 ∧
    heldAct 3 = 1 ∧ heldAct (9 / 2) = 0 := by
  obtain ⟨⟨t, _, ht⟩, ⟨s, _, hs⟩⟩ := held_events_exist
  have hD := held_event_time ht
    (by norm_num [exampleNeed]) (by norm_num [exampleNeed, exampleSupport])
  have hF := held_event_time hs
    (by norm_num [exampleNeed]) (by norm_num [exampleNeed, exampleSupport])
  have hitD := example_hits.2.1
  have hitF := example_hits.2.2.1
  have td : t = Real.log (7 / 4) := hD.trans (by simpa [exampleSupport, exampleNeed] using hitD)
  have sf : s = Real.log (23 / 5) := hF.trans (by simpa [exampleSupport, exampleNeed] using hitF)
  rw [td] at ht
  rw [sf] at hs
  exact ⟨ht, hs, by simp [heldChoice, ht], by simp [heldChoice, hs],
    by simp [heldAct, heldChoice, ht], by simp [heldAct, heldChoice, hs]⟩

/-- Censoring before each of the two first hits produces no completed act,
even though the same options complete by the originally declared deadline. -/
theorem held_early_deferral (H : ℝ)
    (hd : H < Real.log (7 / 4)) (hf : H < Real.log (23 / 5)) :
    (heldSearch 3 H).event = none ∧ (heldSearch (9 / 2) H).event = none := by
  have censor (P t : ℝ) (i : Fin 2)
      (hit : (heldSearch P 3).event = some (t, i)) (before : H < t) :
      (heldSearch P H).event = none := by
    cases he : (heldSearch P H).event with
    | none => rfl
    | some e =>
      have ha := (heldSearch P H).attained e.1 e.2 he
      have hb := (heldSearch P 3).earliest t i hit e.1 ha.1 (ha.2.1.trans_lt before) e.2
      exact False.elim ((not_lt_of_ge ha.2.2) hb)
  exact ⟨censor 3 _ 1 held_binding.1 hd, censor (9 / 2) _ 0 held_binding.2.1 hf⟩

end
end MindFormal.A686SharedComparison
