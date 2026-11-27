import MindFormal.Example.A617Judgment.FiveNative
import MindFormal.Example.A617Judgment.FiveClocks
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Both released clocks of J15's continuing native experiment, followed
by the actual strict-past input on each open comparison interval. -/
namespace MindFormal.A617Judgment.FiveContent
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Noise → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {r : Native hB} (L : r.Regulator)

abbrev actual := (nativeComplete L).observed

theorem actual_initial_release (ω : Ω) (c : Bool) :
    (actual L).nativeRelease (1 / 2) ω () c 0 = 0 := by
  rw [ObservedContinuation.nativeRelease,
    ((actual L).nativeSchedule (1 / 2) ω () c).initial_release]
  change max (0:ℝ) 0 = 0
  norm_num

theorem actual_next_release (ω : Ω) (c : Bool) {k : ℕ} {t : ℝ} {i : Fin 5}
    (he : ((actual L).nativeSearch (1 / 2) ω () c k).event = some (t, i)) :
    (actual L).nativeRelease (1 / 2) ω () c (k+1) = t + mind.pause c := by
  have ht := ((actual L).nativeSearch (1 / 2) ω () c k).attained t i he
  have h0 : (0:ℝ) ≤ t := (le_max_right _ _).trans ht.1
  rw [ObservedContinuation.nativeRelease,
    ((actual L).nativeSchedule (1 / 2) ω () c).next_release k t i he]
  exact max_eq_left (by change 0 ≤ t + mind.pause c; linarith [admitted.pause_positive c])

theorem actual_action_release (ω : Ω) (k : ℕ)
    (hr : (actual L).nativeRelease (1 / 2) ω () false k ≤ 1 / 2) :
    ((actual L).nativeSearch (1 / 2) ω () false k).event =
      some ((actual L).nativeRelease (1 / 2) ω () false k, 4) :=
  action_at_release
    (fun t ↦ (retractPath (processPath ((actual L).continuous ()) (1 / 2) ω)).IccExtend
      (by norm_num) t) ((actual L).nativeSearch (1 / 2) ω () false k) hr

theorem actual_focus_release (ω : Ω) (k : ℕ)
    (hr : (actual L).nativeRelease (1 / 2) ω () true k ≤ 1 / 2) :
    ∃ i, ((actual L).nativeSearch (1 / 2) ω () true k).event =
      some ((actual L).nativeRelease (1 / 2) ω () true k, i) :=
  focus_at_release
    (fun t ↦ (retractPath (processPath ((actual L).continuous ()) (1 / 2) ω)).IccExtend
      (by norm_num) t) ((actual L).nativeSearch (1 / 2) ω () true k) hr

theorem actual_act_calendar (ω : Ω) (k : ℕ) (hk : k ≤ 2) :
    ((actual L).records (1 / 2) ω () false).val.val k = ((k:ℝ)/4, Sum.inl 4) := by
  have hr : ∀ j : ℕ, j ≤ 2 →
      (actual L).nativeRelease (1 / 2) ω () false j = (j:ℝ)/4 := by
    intro j
    induction j with
    | zero => intro _; simpa using actual_initial_release L ω false
    | succ j ih =>
      intro hj
      have hj2 : j ≤ 2 := by omega
      have hj1 : (j:ℝ) ≤ 1 := by exact_mod_cast (show j ≤ 1 by omega)
      have he := actual_action_release L ω j (by rw [ih hj2]; linarith)
      rw [actual_next_release L ω false he, ih hj2]
      have hp : mind.pause false = 1 / 4 := by norm_num [mind, RationalMind.toInstance, data]
      rw [hp]
      push_cast
      ring
  rw [(actual L).native_record_slot, actual_action_release L ω k
    (by
      rw [hr k hk]
      have h : (k:ℝ) ≤ 2 := by exact_mod_cast hk
      linarith), hr k hk]

theorem actual_focus_calendar (ω : Ω) (k : ℕ) (hk : k ≤ 2) :
    ∃ i, ((actual L).records (1 / 2) ω () true).val.val k = ((k:ℝ)/5, Sum.inl i) := by
  have hr : ∀ j : ℕ, j ≤ 2 →
      (actual L).nativeRelease (1 / 2) ω () true j = (j:ℝ)/5 := by
    intro j
    induction j with
    | zero => intro _; simpa using actual_initial_release L ω true
    | succ j ih =>
      intro hj
      have hj2 : j ≤ 2 := by omega
      have hj1 : (j:ℝ) ≤ 1 := by exact_mod_cast (show j ≤ 1 by omega)
      obtain ⟨i,he⟩ := actual_focus_release L ω j (by rw [ih hj2]; linarith)
      rw [actual_next_release L ω true he, ih hj2]
      have hp : mind.pause true = 1 / 5 := by norm_num [mind, RationalMind.toInstance, data]
      rw [hp]
      push_cast
      ring
  obtain ⟨i,he⟩ := actual_focus_release L ω k
    (by
      rw [hr k hk]
      have h : (k:ℝ) ≤ 2 := by exact_mod_cast hk
      linarith)
  refine ⟨i, ?_⟩
  rw [(actual L).native_record_slot, he, hr k hk]

theorem actual_input_first (ω : Ω) (t : ℝ≥0) (ht : (t : ℝ) ∈ Ioo 0 (1 / 4)) :
    (actual L).input t ω () = inputVector 1 := by
  have h0 := actual_act_calendar L ω 0 (by omega)
  have h1 := actual_act_calendar L ω 1 (by omega)
  have htH : t ≤ (1 / 2:ℝ≥0) := by
    exact_mod_cast ht.2.le.trans (by norm_num : (1 / 4:ℝ) ≤ 1 / 2)
  have h := r.rawInput_horizon htH ω
  change (actual L).input t ω = _ at h
  rw [congrFun h ()]
  change returned (actionPast t ((actual L).records (1 / 2) ω () false).val) = _
  unfold returned actionPast
  simp only [h0, h1, Nat.cast_zero, zero_div, Nat.cast_one, ite_eq_left ht.1,
    ite_eq_right (not_lt.mpr ht.2.le), emptyActionSlot]
  rfl

theorem actual_input_second (ω : Ω) (t : ℝ≥0) (ht : (t : ℝ) ∈ Ioo (1 / 4) (1 / 2)) :
    (actual L).input t ω () = inputVector 2 := by
  have h0 := actual_act_calendar L ω 0 (by omega)
  have h1 := actual_act_calendar L ω 1 (by omega)
  have h := r.rawInput_horizon (H := (1 / 2)) (by exact_mod_cast ht.2.le) ω
  change (actual L).input t ω = _ at h
  rw [congrFun h ()]
  change returned (actionPast t ((actual L).records (1 / 2) ω () false).val) = _
  unfold returned actionPast
  have ht0 : (0:ℝ) < t := (by norm_num : (0:ℝ)<1 / 4).trans ht.1
  simp only [h0, h1, Nat.cast_zero, zero_div, Nat.cast_one, ite_eq_left ht0,
    ite_eq_left ht.1, emptyActionSlot]
  rfl

end
end MindFormal.A617Judgment.FiveContent
