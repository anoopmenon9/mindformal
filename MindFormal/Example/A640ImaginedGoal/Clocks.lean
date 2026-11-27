import MindFormal.Example.A640ImaginedGoal.Reads
import MindFormal.Example.A640ImaginedGoal.Enclosure
import MindFormal.Run.RetellingSeparation.NativeRelease
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640ImaginedGoal
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableContinuationRepair
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Coord → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {access : Bool} {ε strength h : ℝ} {hε : 0 < ε} {hs : 0 < strength}
  {hh : 0 < h} {hh1 : h ≤ 1} {r : Native access hε hs hh hh1 hB}

theorem initial_release (L : r.Regulator) (H : ℝ≥0) (ω : Ω) (c : Bool) :
    (complete L).observed.nativeRelease H ω () c 0 = 0 := by
  unfold ObservedContinuation.nativeRelease
  rw [((complete L).observed.nativeSchedule H ω () c).initial_release]
  change max (0 : ℝ) 0 = 0
  norm_num

theorem initial_focus (L : r.Regulator) (H : ℝ≥0) (ω : Ω)
    (R : SharpRealization (complete L) () ω) (he : r.path () 0 ω = initial access h) :
    (((complete L).observed.nativeSchedule H ω () true).search 0).event =
      some (0, if access then 2 else 0) := by
  change ((complete L).observed.nativeSearch H ω () true 0).event = _
  apply RetellingSeparation.event_at_release _ (initial_release L H ω true) H.coe_nonneg
  · rw [native_focus_guard L H ω R ⟨le_rfl, H.coe_nonneg⟩, sharp_initial L R he]
    cases access <;> norm_num [mindActivity, initial, attentionScore, mindValue]
  · intro j hj hq
    rw [native_focus_guard L H ω R ⟨le_rfl, H.coe_nonneg⟩, sharp_initial L R he] at hq
    have hqa := (le_min_iff.mp hq).1
    have hqy := (le_min_iff.mp hq).2
    cases access
    · fin_cases j
      · exact False.elim (hj rfl)
      · norm_num [mindActivity, initial] at hqa
      · norm_num [mindActivity, initial] at hqa
    · fin_cases j
      · norm_num [mindActivity, initial] at hqa
        linarith
      · norm_num [attentionScore, mindActivity, mindValue, initial] at hqy
      · exact False.elim (hj rfl)

theorem initial_action (L : r.Regulator) (H : ℝ≥0) (ω : Ω)
    (R : SharpRealization (complete L) () ω) (he : r.path () 0 ω = initial access h)
    (ha : access = true) :
    (((complete L).observed.nativeSchedule H ω () false).search 0).event = some (0, 2) := by
  subst access
  change ((complete L).observed.nativeSearch H ω () false 0).event = _
  apply RetellingSeparation.event_at_release _ (initial_release L H ω false) H.coe_nonneg 2
  · rw [native_action_guard L H ω R ⟨le_rfl, H.coe_nonneg⟩, sharp_initial L R he]
    norm_num [outputIndex, actualOutput, mindActivity, mindValue, initial]
  · intro j hj hq
    rw [native_action_guard L H ω R ⟨le_rfl, H.coe_nonneg⟩] at hq
    simp only [outputIndex, ite_true] at hq
    rw [ite_eq_right hj] at hq
    norm_num at hq

theorem off_action (L : r.Regulator) (H : ℝ≥0) (ω : Ω) (t : ℝ)
    (i : Fin 3) (hi : i ≠ outputIndex access) :
    (complete L).observed.nativeGuard H ω () false t i < 0 := by
  unfold ObservedContinuation.nativeGuard
  change (mind access ε strength h).reads.guards false _ i < 0
  rw [action_guard_eq, ite_eq_right hi]
  norm_num

theorem action_label (L : r.Regulator) (H : ℝ≥0) (ω : Ω) (k : ℕ) (t : ℝ)
    (i : Fin 3)
    (he : ((complete L).observed.nativeSearch H ω () false k).event = some (t, i)) :
    i = outputIndex access := by
  by_contra hi
  exact (not_le_of_gt (off_action L H ω t i hi))
    ((((complete L).observed.nativeSearch H ω () false k).attained t i he).2.2)

theorem input_before_action (L : r.Regulator) (H : ℝ≥0) (ω : Ω)
    {a : ℝ} (he : ((complete L).observed.nativeSearch H ω () false 0).event =
      some (a, outputIndex access)) {t : ℝ≥0} (ht : t ≤ H) (hta : (t : ℝ) ≤ a) :
    (complete L).observed.input t ω () = before access := by
  rw [native_input L H ω ht]
  apply returned_before access _ _ hta
  rw [(complete L).observed.native_record_slot, he]

theorem input_after_action (L : r.Regulator) (H : ℝ≥0) (ω : Ω)
    {a : ℝ} (he : ((complete L).observed.nativeSearch H ω () false 0).event =
      some (a, outputIndex access)) {t : ℝ≥0} (ht : t ≤ H) (hta : a < (t : ℝ)) :
    (complete L).observed.input t ω () = after access := by
  rw [native_input L H ω ht]
  apply returned_after access _ _ hta
  rw [(complete L).observed.native_record_slot, he]

theorem input_without_action (L : r.Regulator) (H : ℝ≥0) (ω : Ω)
    (he : ((complete L).observed.nativeSearch H ω () false 0).event = none)
    {t : ℝ≥0} (ht : t ≤ H) : (complete L).observed.input t ω () = before access := by
  rw [native_input L H ω ht]
  apply returned_none
  rw [(complete L).observed.native_record_slot, he]

theorem mode_during_focus (L : r.Regulator) (H : ℝ≥0) (ω : Ω)
    {k : ℕ} {a : ℝ} {i : Fin 3}
    (he : (((complete L).observed.nativeSchedule H ω () true).search k).event = some (a, i))
    {t : ℝ≥0} (ht : t ≤ H) (hat : a ≤ (t : ℝ))
    (hta : (t : ℝ) < a + (mind access ε strength h).pause true) :
    (complete L).observed.rawMode t ω () = onlyPulse i := by
  rw [native_mode L H ω ht]
  exact native_pulse_of_event _ he hat hta

end
end MindFormal.A640ImaginedGoal
