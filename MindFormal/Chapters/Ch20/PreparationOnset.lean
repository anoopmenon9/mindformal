import MindFormal.Chapters.Ch20.Preparation

set_option linter.style.header false

namespace MindFormal.Readiness
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- RD6.1: the answer chance within H of the announced onset, on each
probe's own completed experiment. No distribution over probes is introduced. -/
def responseAfterProfile {D : Type*} (E : D → StateExperiment Ω N n T Λ J)
    (Q : D → Instrument N) (bar clearance : ℝ) (τ : Ω → ℝ≥0) (d : D) (H : ℝ≥0) : ℝ :=
  (E d).ground.μ.real {ω | answerTimeFrom (E d) (Q d) bar clearance τ ω ≤
    ((τ ω+H : ℝ≥0) : WithTop ℝ≥0)}

/-- RD6.1: the control's post-onset false-interpretation chance. -/
def falseAfterProfile {D : Type*} (control : D → StateExperiment Ω N n T Λ J)
    (Q : D → Instrument N) (bar clearance : ℝ) (τ : Ω → ℝ≥0) (d : D) (H : ℝ≥0) : ℝ :=
  (control d).ground.μ.real
    {ω | understandingTimeFrom (control d) (Q d) bar clearance τ ω ≤ ((τ ω+H : ℝ≥0) : WithTop ℝ≥0)}

/-- RD6.1: the post-onset events use exactly RD1.1's common reads on the
original path and the original record, including an onset mark. -/
theorem after_event_reads (E : StateExperiment Ω N n T Λ J) (Q : Instrument N)
    (bar clearance : ℝ) (τ : Ω → ℝ≥0) (H : ℝ≥0) (ω : Ω) :
    (answerTimeFrom E Q bar clearance τ ω ≤ ((τ ω+H : ℝ≥0) : WithTop ℝ≥0) ↔
      ω ∈ answeredFrom E Q bar clearance τ (τ ω+H)) ∧
    (understandingTimeFrom E Q bar clearance τ ω ≤ ((τ ω+H : ℝ≥0) : WithTop ℝ≥0) ↔
      ω ∈ understoodFrom E Q bar clearance τ (τ ω+H)) :=
  ⟨answerFrom_time_le_iff E Q bar clearance τ (τ ω+H) ω,
    understandingFrom_time_le_iff E Q bar clearance τ (τ ω+H) ω⟩

/-- RD6.1: both post-onset response events are measurable on every
admitted own-noise run. All finite stopping onsets are covered. -/
theorem after_events_measurable (E : StateExperiment Ω N n T Λ J) (Q : Instrument N)
    (bar clearance : ℝ) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime E.ground.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0))) (H : ℝ≥0) :
    MeasurableSet {ω | answerTimeFrom E Q bar clearance τ ω ≤ ((τ ω+H : ℝ≥0) : WithTop ℝ≥0)} ∧
    MeasurableSet {ω | understandingTimeFrom E Q bar clearance τ ω ≤
      ((τ ω+H : ℝ≥0) : WithTop ℝ≥0)} := by
  have hd : Measurable (fun ω ↦ ((τ ω+H : ℝ≥0) : WithTop ℝ≥0)) :=
    ((show Measurable τ by
      simpa only [WithTop.untopD_coe] using hτ.measurable'.untopD 0).add_const H).withTop_coe
  exact ⟨measurableSet_le (answerFrom_stopping_time_own_floor E Q bar clearance hτ).measurable' hd,
    measurableSet_le
      (understandingFrom_stopping_time_own_floor E Q bar clearance hτ).measurable' hd⟩

/-- RD6.2: the two tower identities on every admitted own-noise arm.
The inner terms are conditional chances given the whole stopped information.
Only the homogeneous constant-loading class has the state-continuation
reading proved in Continuation; none is assumed here. -/
theorem preparation_tower_own_floor (E : StateExperiment Ω N n T Λ J)
    (Q : Instrument N) (bar clearance : ℝ) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime E.ground.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0))) (H : ℝ≥0) :
    let B := {ω | answerTimeFrom E Q bar clearance τ ω ≤ ((τ ω+H : ℝ≥0) : WithTop ℝ≥0)}
    let F := {ω | understandingTimeFrom E Q bar clearance τ ω ≤ ((τ ω+H : ℝ≥0) : WithTop ℝ≥0)}
    (E.ground.μ.real B = ∫ ω, (E.ground.μ[B.indicator (fun _ ↦ (1 : ℝ)) |
      hτ.measurableSpace]) ω ∂E.ground.μ) ∧
    (E.ground.μ.real F = ∫ ω, (E.ground.μ[F.indicator (fun _ ↦ (1 : ℝ)) |
      hτ.measurableSpace]) ω ∂E.ground.μ) := by
  have := E.ground.probability
  obtain ⟨hB,hF⟩ := after_events_measurable E Q bar clearance hτ H
  constructor <;> rw [integral_condExp hτ.measurableSpace_le]
  · exact (integral_indicator_one hB).symm
  · exact (integral_indicator_one hF).symm

/-- RD6.1: post-onset profiles are probabilities, and both coordinates
are nondecreasing in the available post-onset horizon. -/
theorem after_profiles_bounds {D : Type*}
    (E control : D → StateExperiment Ω N n T Λ J) (Q : D → Instrument N)
    (bar clearance : ℝ) (τ : Ω → ℝ≥0) (d : D) :
    (∀ H, responseAfterProfile E Q bar clearance τ d H ∈ Icc 0 1 ∧
      falseAfterProfile control Q bar clearance τ d H ∈ Icc 0 1) ∧
    Monotone (responseAfterProfile E Q bar clearance τ d) ∧
    Monotone (falseAfterProfile control Q bar clearance τ d) := by
  have := (E d).ground.probability
  have := (control d).ground.probability
  refine ⟨fun _ ↦ ⟨⟨measureReal_nonneg,measureReal_le_one⟩,
    ⟨measureReal_nonneg,measureReal_le_one⟩⟩,?_,?_⟩
  · intro H K h
    exact measureReal_mono (fun ω hω ↦ hω.trans (WithTop.coe_le_coe.mpr (add_le_add le_rfl h)))
  · intro H K h
    exact measureReal_mono (fun ω hω ↦ hω.trans (WithTop.coe_le_coe.mpr (add_le_add le_rfl h)))

/-- RD6.1: threshold-set inclusion recovers exactly the pointwise
selective order, including confidence zero. Reflexivity, transitivity and
antisymmetry of these profiles are selective_reflexive/transitive/antisymmetry. -/
theorem selective_after_profile_own_floor {D : Type*}
    (E control E' control' : D → StateExperiment Ω N n T Λ J)
    (Q : D → Instrument N) (bar clearance : ℝ) (τ : Ω → ℝ≥0) :
    (∀ p ∈ Icc (0 : ℝ) 1, ∀ η ∈ Icc (0 : ℝ) 1,
      {q : D × ℝ≥0 | p ≤ responseAfterProfile E Q bar clearance τ q.1 q.2 ∧
        falseAfterProfile control Q bar clearance τ q.1 q.2 ≤ η} ⊆
      {q | p ≤ responseAfterProfile E' Q bar clearance τ q.1 q.2 ∧
        falseAfterProfile control' Q bar clearance τ q.1 q.2 ≤ η}) ↔
      ∀ q : D × ℝ≥0,
        responseAfterProfile E Q bar clearance τ q.1 q.2 ≤
          responseAfterProfile E' Q bar clearance τ q.1 q.2 ∧
        falseAfterProfile control' Q bar clearance τ q.1 q.2 ≤
          falseAfterProfile control Q bar clearance τ q.1 q.2 :=
  selective_reach_iff _ _ _ _
    (fun q ↦ ((after_profiles_bounds E control Q bar clearance τ q.1).1 q.2).1)
    (fun q ↦ ((after_profiles_bounds E control Q bar clearance τ q.1).1 q.2).2)

/-- RD6.1 at onset zero is exactly RD1.2, on both arms. -/
theorem after_profiles_zero {D : Type*}
    (E control : D → StateExperiment Ω N n T Λ J) (Q : D → Instrument N)
    (bar clearance : ℝ) (d : D) (H : ℝ≥0) :
    responseAfterProfile E Q bar clearance (fun _ ↦ 0) d H =
      responseProfile E Q bar clearance d H ∧
    falseAfterProfile control Q bar clearance (fun _ ↦ 0) d H =
      falseProfile control Q bar clearance d H := by
  constructor
  · apply congrArg ((E d).ground.μ.real)
    ext ω
    simpa only [mem_ofPred_eq,zero_add,answerTime] using
      answer_time_le_iff (E d) (Q d) bar clearance H ω
  · apply congrArg ((control d).ground.μ.real)
    ext ω
    simpa only [mem_ofPred_eq,zero_add,understandingTime] using
      understanding_time_le_iff (control d) (Q d) bar clearance H ω

/-- RD6.2: an onset-known acquisition event and its uniform conditional
use lower bound give the unconditional product bound. Acquisition failures
are included; neither independence nor a favorable entering state is used. -/
theorem acquisition_use_lower_own_floor (E : StateExperiment Ω N n T Λ J)
    (Q : Instrument N) (bar clearance : ℝ) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime E.ground.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (H : ℝ≥0) (acquired : Set Ω) (ha : MeasurableSet[hτ.measurableSpace] acquired)
    (pUse : ℝ)
    (hUse : ∀ᵐ ω ∂E.ground.μ, ω ∈ acquired → pUse ≤
      (E.ground.μ[({ω | answerTimeFrom E Q bar clearance τ ω ≤
        ((τ ω+H : ℝ≥0) : WithTop ℝ≥0)}).indicator
        (fun _ ↦ (1 : ℝ)) | hτ.measurableSpace]) ω) :
    E.ground.μ.real acquired * pUse ≤
      E.ground.μ.real {ω | answerTimeFrom E Q bar clearance τ ω ≤
        ((τ ω+H : ℝ≥0) : WithTop ℝ≥0)} := by
  have := E.ground.probability
  let B := {ω | answerTimeFrom E Q bar clearance τ ω ≤ ((τ ω+H : ℝ≥0) : WithTop ℝ≥0)}
  have hB := (after_events_measurable E Q bar clearance hτ H).1
  have ham := hτ.measurableSpace_le _ ha
  have hn : 0 ≤ᵐ[E.ground.μ]
      E.ground.μ[B.indicator (fun _ ↦ (1 : ℝ)) | hτ.measurableSpace] :=
    condExp_nonneg (Filter.Eventually.of_forall fun _ ↦
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  calc
    E.ground.μ.real acquired * pUse = ∫ ω, acquired.indicator (fun _ ↦ pUse) ω ∂E.ground.μ := by
      rw [integral_indicator_const _ ham,smul_eq_mul]
    _ ≤ ∫ ω, (E.ground.μ[B.indicator (fun _ ↦ (1 : ℝ)) | hτ.measurableSpace]) ω ∂E.ground.μ := by
      apply integral_mono_ae ((integrable_const pUse).indicator ham) integrable_condExp
      filter_upwards [hUse,hn] with ω hu hn
      by_cases h : ω ∈ acquired
      · simpa only [Set.indicator_of_mem h] using hu h
      · simpa only [Set.indicator_of_notMem h,Pi.zero_apply] using hn
    _ = E.ground.μ.real B := by
      rw [integral_condExp hτ.measurableSpace_le]
      exact integral_indicator_one (s := B) hB

end
end MindFormal.Readiness
