import MindFormal.Run.ReadinessAnswer
import MindFormal.Run.ProjectedHistory
set_option linter.style.header false

namespace MindFormal.Readiness
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- RD21.1 is a profile indexed by a change and deadline. Its coordinates
are probabilities inside each declared experiment, never probabilities over
which changes nature will choose. False responses use the matched controls. -/
def responseProfile {D : Type*} (E : D → StateExperiment Ω N n T Λ J)
    (Q : D → Instrument N) (bar clearance : ℝ) (d : D) (H : ℝ≥0) : ℝ :=
  (E d).ground.μ.real (answered (E d) (Q d) bar clearance H)

/-- The control counts false understanding even when no answer is emitted. -/
def falseProfile {D : Type*} (control : D → StateExperiment Ω N n T Λ J)
    (Q : D → Instrument N) (bar clearance : ℝ) (d : D) (H : ℝ≥0) : ℝ :=
  (control d).ground.μ.real (understood (control d) (Q d) bar clearance H)

/-- RD1.2: each response and false-response coordinate is a probability. -/
theorem profiles_in_unit_interval {D : Type*}
    (E control : D → StateExperiment Ω N n T Λ J) (Q : D → Instrument N)
    (bar clearance : ℝ) (d : D) (H : ℝ≥0) :
    responseProfile E Q bar clearance d H ∈ Icc 0 1 ∧
      falseProfile control Q bar clearance d H ∈ Icc 0 1 := by
  have := (E d).ground.probability
  have := (control d).ground.probability
  exact ⟨⟨measureReal_nonneg,measureReal_le_one⟩,⟨measureReal_nonneg,measureReal_le_one⟩⟩

/-- RD1.2: success and false understanding both increase with the
available response time; this does not compare different experiments. -/
theorem profiles_monotone {D : Type*}
    (E control : D → StateExperiment Ω N n T Λ J) (Q : D → Instrument N)
    (bar clearance : ℝ) (d : D) :
    Monotone (responseProfile E Q bar clearance d) ∧
      Monotone (falseProfile control Q bar clearance d) := by
  have := (E d).ground.probability
  have := (control d).ground.probability
  exact ⟨fun _ _ h ↦ measureReal_mono (answer_monotone (E d) (Q d) bar clearance h),
    fun _ _ h ↦ measureReal_mono
      ((continuous_reads_monotone (control d) (Q d) bar clearance).2 h)⟩

/-- RD1.4: inclusion of every selective reach set is exactly higher timely
success and lower false-response probability, pointwise in change/deadline.
No measure on that index set is introduced. -/
theorem selective_native_profile_own_floor_corner {D : Type*}
    (E control E' control' : D → StateExperiment Ω N n T Λ J)
    (Q : D → Instrument N) (bar clearance : ℝ) :
    (∀ p ∈ Icc (0 : ℝ) 1, ∀ η ∈ Icc (0 : ℝ) 1,
      {q : D × ℝ≥0 | p ≤ responseProfile E Q bar clearance q.1 q.2 ∧
        falseProfile control Q bar clearance q.1 q.2 ≤ η} ⊆
      {q | p ≤ responseProfile E' Q bar clearance q.1 q.2 ∧
        falseProfile control' Q bar clearance q.1 q.2 ≤ η}) ↔
      ∀ q : D × ℝ≥0,
        responseProfile E Q bar clearance q.1 q.2 ≤ responseProfile E' Q bar clearance q.1 q.2 ∧
        falseProfile control' Q bar clearance q.1 q.2 ≤
          falseProfile control Q bar clearance q.1 q.2 := by
  apply selective_reach_iff
  · intro q
    have : IsProbabilityMeasure (E q.1).ground.μ := (E q.1).ground.probability
    exact ⟨measureReal_nonneg, measureReal_le_one⟩
  · intro q
    have : IsProbabilityMeasure (control q.1).ground.μ := (control q.1).ground.probability
    exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- RD3.8 with distinct repair and read intervals. The missing matched
projection/feedback comparison is named in full. Its bill includes every
competing support, while native responses during repair are explicitly
excluded. Ordinary activity-floor corner on the mind's own noise; a matched
control is an instrument, and no independence is used. -/
theorem two_stage_preparation_deadline_own_floor_corner
    (E control : StateExperiment Ω N n T Λ J) (Q : Instrument N)
    (repairTime readTime : ℝ≥0) (bar clearance c Z other entry repair noise : ℝ)
    (hc : 0 < c) (hZ : 0 < Z) (hrepair : 0 < repair)
    (badControl badComparison : Set Ω) (εControl εComparison : ℝ)
    (hbadControl : E.ground.μ.real badControl ≤ εControl)
    (hbadComparison : E.ground.μ.real badComparison ≤ εComparison)
    (noEarlyAnswer : ∀ ω, ω ∉ badComparison → ω ∉ answered E Q bar clearance repairTime)
    (controlQuiet : ∀ ω, ω ∉ badControl → ∀ t : ℝ≥0,
      repairTime ≤ t → t ≤ repairTime + readTime → ∀ q ∈ Q,
        (control.supportHistory ω).x t q.2.1 ≤ bar - clearance)
    (projectedReserveComparison : ∀ ω, ω ∉ badComparison → ∀ t : ℝ≥0,
      repairTime ≤ t → t ≤ repairTime + readTime → ∀ q ∈ Q,
        (E.supportHistory ω).x t q.2.1 - (control.supportHistory ω).x t q.2.1 ≤
          c * (Z * (entry + repair * repairTime + 2 * noise) + other))
    (hdeadline : (repairTime : ℝ) <
      max 0 ((reserveNeeded clearance c Z other - entry - 2 * noise) / repair)) :
    E.ground.μ.real (answered E Q bar clearance (repairTime + readTime)) ≤
      εControl + εComparison := by
  have : IsProbabilityMeasure E.ground.μ := E.ground.probability
  have hshort : entry + repair * repairTime + 2 * noise < reserveNeeded clearance c Z other := by
    have h := (lt_max_iff.mp hdeadline).resolve_left (not_lt_of_ge repairTime.property)
    rw [lt_div_iff₀ hrepair] at h
    nlinarith
  apply (measureReal_mono (μ := E.ground.μ) (s₂ := badControl ∪ badComparison) ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add hbadControl hbadComparison))
  intro ω hω
  obtain ⟨t,ht,q,hq,hcue,himp,hact⟩ :=
    (answered_iff E Q bar clearance (repairTime + readTime) ω).mp hω
  by_contra hn
  have hc' : ω ∉ badControl := fun h ↦ hn (Or.inl h)
  have he' : ω ∉ badComparison := fun h ↦ hn (Or.inr h)
  have hl : repairTime ≤ t := by
    by_contra h
    exact noEarlyAnswer ω he' ((answered_iff E Q bar clearance repairTime ω).mpr
      ⟨t,le_of_not_ge h,q,hq,hcue,himp,hact⟩)
  have hquiet := controlQuiet ω hc' t hl ht q hq
  have hcomp := projectedReserveComparison ω he' t hl ht q hq
  have hk := reserve_necessary hc hZ (by linarith : 2 * clearance ≤
    (E.supportHistory ω).x t q.2.1 - (control.supportHistory ω).x t q.2.1) hcomp
  exact (not_le_of_gt hshort) hk

end
end MindFormal.Readiness
