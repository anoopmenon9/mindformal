import MindFormal.Run.ResidualClockIdentity
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] [Nonempty A]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]

/-- Read the actual current arrays and remaining native durations. The
old prefixes are used to compute the durations, never stored in this state.
World memory is not supplied here: constructing its homogeneous update and
identifying it with the original world remains a separate obligation. -/
def AdmittedGroup.currentMinds (E : AdmittedGroup Ω A N n T Λ J)
    (τ : Ω → ℝ≥0) (ω : Ω) (a : A) : CurrentMindState (N a) (n a) (T a) (Λ a) :=
  ((E.data.globalData ω).path a (τ ω),
    RetainedClock.remainingPulse (τ ω) ((E.mind a).pause true) 0
      (((E.data.globalData ω).toFinite (τ ω)).history (a,true)).val,
    fun c ↦ (RetainedClock.release ((E.mind a).pause c)
      (((E.data.globalData ω).toFinite (τ ω)).history (a,c)).val - τ ω).toNNReal)

/-- Every retained mind coordinate is measurable in the whole stopped
past, proved from the actual run at any finite stopping time. This proves
observability of the state, not its sufficiency for the future. -/
theorem admitted_currentMinds_measurable (E : AdmittedGroup Ω A N n T Λ J)
    {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime E.ground.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    Measurable[hτ.measurableSpace] (E.currentMinds τ) := by
  have ht : Measurable[hτ.measurableSpace] τ := by
    simpa only [WithTop.untopD_coe] using hτ.measurable.untopD 0
  have hx := admittedGroup_stopped_state E hτ
  have hh := admittedGroup_stopped_history E hτ
  have hr (c : A × Bool) : Measurable[hτ.measurableSpace] (fun ω ↦
      (((E.data.globalData ω).toFinite (τ ω)).history c).val) :=
    measurable_subtype_coe.comp ((measurable_pi_apply c).comp hh)
  let pauses : A × Bool → ℝ := fun c ↦ (E.mind c.1).pause c.2
  unfold AdmittedGroup.currentMinds
  let : MeasurableSpace Ω := hτ.measurableSpace
  apply Measurable.of_eval
  intro a
  refine ((measurable_pi_apply a).comp hx).prodMk (Measurable.prodMk ?_ ?_)
  · exact (RetainedClock.remainingPulse_joint_measurable (N := N a)
      (pauses (a,true))).comp
      (((measurable_coe_nnreal_real.comp ht).prodMk
        (measurable_const (a := (0 : Fin (N a) → ℝ≥0)))).prodMk
        (hr (a,true)))
  · apply Measurable.of_eval
    intro c
    exact (((RetainedClock.release_measurable (N := N a) (pauses (a,c))).comp
      (hr (a,c))).sub
        (measurable_coe_nnreal_real.comp ht)).real_toNNReal

/-- The stored release duration is precisely the positive remainder of
the actual successor release, for both clocks of every member. -/
theorem admitted_currentMinds_release (E : AdmittedGroup Ω A N n T Λ J)
    (τ : Ω → ℝ≥0) (ω : Ω) (a : A) (c : Bool) :
    (E.currentMinds τ ω a).2.2 c =
      ((((E.data.globalData ω).toFinite (τ ω)).observe
        ((E.data.globalData ω).toFinite (τ ω)).path (a,c)).release
        (RetainedClock.nextIndex
          (((E.data.globalData ω).toFinite (τ ω)).history (a,c)).val) - τ ω).toNNReal := by
  change (E.retainedRelease (E.sourceState τ ω) (a,c) - τ ω).toNNReal = _
  rw [admittedGroup_retainedRelease_native]
  rfl

/-- The stored durations reproduce the entire future tail of the old
focus pulse. Newly selected future pulses are not part of this old tail. -/
theorem admitted_currentMinds_pulse_tail (E : AdmittedGroup Ω A N n T Λ J)
    (τ : Ω → ℝ≥0) (ω : Ω) (a : A) (t : ℝ) (ht : 0 ≤ t) (i : Fin (N a)) :
    historyPulse ((E.mind a).pause true)
      (((E.data.globalData ω).toFinite (τ ω)).history (a,true)).val (τ ω + t) i =
      if t < ((E.currentMinds τ ω a).2.1 i : ℝ) then 1 else 0 := by
  let D := (E.data.globalData ω).toFinite (τ ω)
  have hh : (D.history (a,true)).val = nativeActionHistory (D.observe D.path (a,true)) :=
    (physical_group_solution D a).2 true
  change historyPulse _ (D.history (a,true)).val _ i =
    if t < RetainedClock.remainingPulse (τ ω) ((E.mind a).pause true) 0
      (D.history (a,true)).val i then 1 else 0
  rw [hh]
  have he := RetainedClock.remainingPulse_identity (D.observe D.path (a,true)) 0 t ht i
  rw [residualPulse_expired _ _ _ _ _ (by simpa using add_nonneg (τ ω).coe_nonneg ht)] at he
  exact he

end
end MindFormal
