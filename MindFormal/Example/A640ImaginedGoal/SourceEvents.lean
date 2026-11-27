import MindFormal.Example.A640ImaginedGoal.Action
import MindFormal.Example.A640ImaginedGoal.Access
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640ImaginedGoal
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableContinuationRepair
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Coord → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {ε h : ℝ} {hε : 0 < ε} {hh : 0 < h} {hh1 : h ≤ 1}

theorem unpresented_goal {access : Bool} {k : Fin 2}
    {r : Native access hε (arm_bounds k).1 hh hh1 hB}
    (L : r.Regulator) (H : ℝ≥0) (ω : Ω) (t : ℝ≥0) (ht : t ≤ H) :
    (complete L).observed.input t ω () 0 = 0 := by
  rw [native_input L H ω ht]
  exact returned_goal access _

theorem no_later_action {access : Bool} {k : Fin 2}
    {r : Native access hε (arm_bounds k).1 hh hh1 hB}
    (L : r.Regulator) (H : ℝ≥0) (ω : Ω) {a : ℝ} {i : Fin 3}
    (he : ((complete L).observed.nativeSearch H ω () false 0).event = some (a, i))
    (hH : (H : ℝ) < a + 1) {j : ℕ} (hj : 0 < j) :
    ((complete L).observed.nativeSearch H ω () false j).event = none := by
  let S := (complete L).observed.nativeSchedule H ω () false
  cases hn : (S.search j).event with
  | none => exact hn
  | some p =>
    rcases p with ⟨b, w⟩
    have hsep := native_event_separated S hj he hn
    have hb := ((complete L).observed.nativeSearch H ω () false j).attained b w hn
    have hpause : ((complete L).observed.member ()).pause false = 1 := by
      cases access <;> rfl
    rw [hpause] at hsep
    exact False.elim (by linarith [hb.2.1])

structure AccessOutcome {k : Fin 2}
    {r : Native true hε (arm_bounds k).1 hh hh1 hB}
    (L : r.Regulator) (H : ℝ≥0) (ω : Ω)
    (R : SharpRealization (complete L) () ω) : Prop where
  prepared : r.path () 0 ω = initial true h
  unaware : mindActivity (R.path.state 0) 0 < 1 / 10
  focus_zero : ((complete L).observed.nativeSearch H ω () true 0).event = some (0, 2)
  act_zero : ((complete L).observed.nativeSearch H ω () false 0).event = some (0, 2)
  goal_focus : ((complete L).observed.nativeSearch H ω () true 1).event = some (h, 0)
  goal_return : ((complete L).observed.nativeSearch H ω () true 2).event = some (2 * h, 0)
  access_margin : 1 / 10 + 8 * h / 1000 < mindActivity (R.path.state h) 0
  held : ∀ t ∈ Icc h (2 * h), 1 / 10 < mindActivity (R.path.state t) 0
  consequence : ∀ t : ℝ≥0, t ≤ H → 0 < (t : ℝ) →
    (complete L).observed.input t ω () = after true
  no_later_act : ∀ j > 0,
    ((complete L).observed.nativeSearch H ω () false j).event = none
  unpresented : ∀ t : ℝ≥0, t ≤ H → (complete L).observed.input t ω () 0 = 0
  complete_drift : ∀ t, assembledDrift R.path.data (R.path.input t)
    (R.path.pulse t) (R.path.state t) =
      field true (arm k) (R.path.input t) (R.path.pulse t) (R.path.state t)

theorem access_outcome {k : Fin 2}
    {r : Native true hε (arm_bounds k).1 hh hh1 hB}
    (L : r.Regulator) {ω : Ω} (R : SharpRealization (complete L) () ω)
    (he : r.path () 0 ω = initial true h)
    (H : ℝ≥0) (hH : (H : ℝ) = 2 * h) (hsmall : h ≤ 1 / 20000)
    (hbox : ∀ t ≤ H, (complete L).observed.path () t ω ∈ box)
    (hn : ∀ c (t : ℝ≥0), t ≤ H → |R.path.driver t c| ≤ h / 10000)
    (hsafe : ∀ t ∈ Icc 0 (H : ℝ), AccessSafe (R.path.state t)) :
    AccessOutcome L H ω R := by
  have hf := initial_focus L H ω R he
  have ha := initial_action L H ω R he rfl
  have hg := access_growth_before L R he H hH hsmall hbox hn hsafe
  have hht : h ∈ Icc 0 (H : ℝ) := by constructor <;> linarith
  have hrel := access_next_release L H ω hf (by norm_num)
  have hgoal := access_goal_at_release L R H hht
    (by simpa using hrel) (by linarith) (hsafe h hht)
  have hheld (t : ℝ) (ht : t ∈ Icc h (2 * h)) :=
    access_growth_after L R he H hH hsmall hbox hn hsafe hgoal ht
  have h2t : 2 * h ∈ Icc 0 (H : ℝ) := ⟨by positivity, hH.ge⟩
  have hrel2 := access_next_release L H ω hgoal hh.le
  have hreturn := access_goal_at_release L R H h2t
    (by convert hrel2 using 1; ring) (hheld (2 * h) ⟨by linarith, le_rfl⟩).le
    (hsafe (2 * h) h2t)
  refine ⟨he, ?_, ?_, ha, hgoal, hreturn, hg, hheld, ?_, ?_, ?_, ?_⟩
  · rw [sharp_initial L R he]
    change 1 / 10 - h / 100 < 1 / 10
    linarith
  · change (((complete L).observed.nativeSchedule H ω () true).search 0).event = _
    simpa only [ite_true] using hf
  · intro t ht ht0
    exact input_after_action L H ω ha ht ht0
  · intro j hj
    exact no_later_action L H ω ha (by linarith) hj
  · exact unpresented_goal L H ω
  · exact sharp_field L R

structure ActionOutcome
    (r : (k : Fin 2) → Native false hε (arm_bounds k).1 hh hh1 hB)
    (L : (k : Fin 2) → (r k).Regulator) (H : ℝ≥0) (ω : Ω)
    (R : (k : Fin 2) → SharpRealization (complete (L k)) () ω) : Prop where
  prepared : ∀ k, (r k).path () 0 ω = initial false h
  focus_zero : ∀ k,
    ((complete (L k)).observed.nativeSearch H ω () true 0).event = some (0, 0)
  weak_act : ∃ a ∈ Ioo (h / 3) (2 * h / 3),
    ((complete (L 0)).observed.nativeSearch H ω () false 0).event = some (a, 1) ∧
    (∀ t ∈ Icc (h / 3) a,
      mindActivity ((R 0).path.state t) 0 < mindActivity ((R 1).path.state t) 0) ∧
    (∀ t : ℝ≥0, t ≤ H → a < (t : ℝ) →
      (complete (L 0)).observed.input t ω () = after false) ∧
    (∀ j > 0, ((complete (L 0)).observed.nativeSearch H ω () false j).event = none)
  strong_quiet : ∀ j, ((complete (L 1)).observed.nativeSearch H ω () false j).event = none
  helpful_relation : ∀ k t, t ∈ Icc 0 (H : ℝ) →
    1 / 4 < mindRelation ((R k).path.state t) 1 0
  unpresented : ∀ k (t : ℝ≥0), t ≤ H → (complete (L k)).observed.input t ω () 0 = 0
  complete_drift : ∀ k t, assembledDrift (R k).path.data ((R k).path.input t)
    ((R k).path.pulse t) ((R k).path.state t) =
      field false (arm k) ((R k).path.input t) ((R k).path.pulse t) ((R k).path.state t)

theorem action_outcome
    (r : (k : Fin 2) → Native false hε (arm_bounds k).1 hh hh1 hB)
    (L : (k : Fin 2) → (r k).Regulator) {ω : Ω}
    (R : (k : Fin 2) → SharpRealization (complete (L k)) () ω)
    (he : ∀ k, (r k).path () 0 ω = initial false h)
    (H : ℝ≥0) (hH : (H : ℝ) = h) (hsmall : h ≤ 1 / 20000)
    (hbox : ∀ k t, t ≤ H → (complete (L k)).observed.path () t ω ∈ box)
    (hn : ∀ k c (t : ℝ≥0), t ≤ H → |(R k).path.driver t c| ≤ h / 10000)
    (hsafe : ∀ k t, t ∈ Icc 0 (H : ℝ) → ActionSafe ((R k).path.state t)) :
    ActionOutcome r L H ω R := by
  obtain ⟨a, ha, hact⟩ := weak_native_act (L 0) (R 0) (he 0) H hH hsmall
    (hbox 0) (hn 0) (hsafe 0)
  have hquiet := strong_native_quiet (L 1) (R 1) (he 1) H hH hsmall
    (hbox 1) (hn 1) (hsafe 1)
  refine ⟨he, ?_, ⟨a, ha, hact, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro k
    change (((complete (L k)).observed.nativeSchedule H ω () true).search 0).event = _
    simpa only [Bool.false_eq_true, ite_false] using initial_focus (L k) H ω (R k) (he k)
  · intro t ht
    exact brighter_before_act r L R he H hH hsmall hbox hn hsafe ha.2 hact hquiet ht.1 ht.2
  · intro t ht hta
    exact input_after_action (L 0) H ω hact ht hta
  · intro j hj
    exact no_later_action (L 0) H ω hact (by linarith [ha.1]) hj
  · intro j
    exact native_terminal_after _ 0 j (Nat.zero_le j) hquiet
  · intro k t ht
    exact (hsafe k t ht).2.2.2.2.2
  · intro k
    exact unpresented_goal (L k) H ω
  · intro k
    exact sharp_field (L k) (R k)

end
end MindFormal.A640ImaginedGoal
