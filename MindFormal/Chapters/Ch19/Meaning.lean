import MindFormal.Chapters.Ch19.JointProbability
import MindFormal.Chapters.Ch12.Contrasts
import MindFormal.Run.ReadinessEvents
import MindFormal.Tools.CarrierReads
import MindFormal.Equations.ReportIllustrations
set_option linter.style.header false

namespace MindFormal.Awareness
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

/-- The three AS2 reads of declared cue and meaning carriers. These are
read labels, with no extra dynamics or semantic identification assumed. -/
inductive Role | cue | meaning | recognized
  deriving DecidableEq

def roleCarriers {C : Type*} (role : Role) (cue : C) (carriers : Finset C) : Finset C :=
  match role with | .cue => {cue} | _ => carriers

def roleGuard {C : Type*} (role : Role) (cue : C) (m : C → ℝ) (i : C) : ℝ :=
  match role with | .cue => m cue | .meaning => m i | .recognized => min (m cue) (m i)

def roleMargin {C : Type*} (role : Role) (cue : C) (carriers : Finset C)
    (m : C → ℝ) : WithBot ℝ :=
  carrierMargin (roleCarriers role cue carriers) (roleGuard role cue m)

/-- AS2.1, including the empty carrier set and concurrent recognition. -/
theorem role_signs {C : Type*} (cue : C) (carriers : Finset C) (m : C → ℝ) :
    ((0 : WithBot ℝ) ≤ roleMargin .cue cue carriers m ↔ 0 ≤ m cue) ∧
    ((0 : WithBot ℝ) ≤ roleMargin .meaning cue carriers m ↔ ∃ i ∈ carriers, 0 ≤ m i) ∧
    ((0 : WithBot ℝ) ≤ roleMargin .recognized cue carriers m ↔
      0 ≤ m cue ∧ ∃ i ∈ carriers, 0 ≤ m i) := by
  classical
  simp only [roleMargin, carrierMargin_nonneg, roleCarriers, roleGuard,
    Finset.mem_singleton, exists_eq_left, le_min_iff]
  tauto

def unrecognized {C : Type*} (cue : C) (carriers : Finset C) (m : C → ℝ) : Prop :=
  0 ≤ m cue ∧ ∀ i ∈ carriers, m i < 0

/-- Missing representation and represented carriers below the bar remain
distinct alternatives, even though each fails the meaning test. -/
theorem unrecognized_cases {C : Type*} (cue : C) (carriers : Finset C) (m : C → ℝ) :
    unrecognized cue carriers m ↔
      0 ≤ m cue ∧ (carriers = ∅ ∨ (carriers.Nonempty ∧ ∀ i ∈ carriers, m i < 0)) := by
  classical
  rcases carriers.eq_empty_or_nonempty with h | h
  · simp [unrecognized, h]
  · simp [unrecognized, h, h.ne_empty]

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

theorem margin_eq_activity (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (bar : ℝ) {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    margin E ω bar t i = (E.supportHistory ω).x t i - bar := by
  dsimp only [margin]
  rw [← E.support_integrating_factor ω i t ht]

/-- AS2.1 on the full own-noise run, obtained from the existing aware
sign set. The finite carrier set can be chosen separately at each read. -/
theorem meaning_reads_own (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (bar : ℝ) {t : ℝ} (ht : 0 ≤ t) (cue : Fin N) (carriers : Finset (Fin N)) :
    ((0 : WithBot ℝ) ≤ roleMargin .cue cue carriers (margin E ω bar t) ↔
      cue ∈ E.aware ω t bar) ∧
    ((0 : WithBot ℝ) ≤ roleMargin .meaning cue carriers (margin E ω bar t) ↔
      ∃ i ∈ carriers, i ∈ E.aware ω t bar) ∧
    ((0 : WithBot ℝ) ≤ roleMargin .recognized cue carriers (margin E ω bar t) ↔
      cue ∈ E.aware ω t bar ∧ ∃ i ∈ carriers, i ∈ E.aware ω t bar) ∧
    (unrecognized cue carriers (margin E ω bar t) ↔
      cue ∈ E.aware ω t bar ∧ ∀ i ∈ carriers, i ∉ E.aware ω t bar) := by
  rw [aware_sign_set_own_floor_corner E ω bar t ht]
  have hs := role_signs cue carriers (margin E ω bar t)
  exact ⟨hs.1,hs.2.1,hs.2.2,by simp [unrecognized]⟩

/-- AS2.2's first fixed-carrier read, on the actual continuous activity.
An empty meaning carrier set gives infinity; recognition tests concurrency. -/
def firstRole (E : StateExperiment Ω N n T Λ J) (role : Role)
    (cue : Fin N) (carriers : Finset (Fin N)) (bar : ℝ) : Ω → WithTop ℝ≥0 :=
  nativeTime (fun t ω (i : roleCarriers role cue carriers) ↦
    roleGuard role cue (fun j ↦ (E.supportHistory ω).x t j - bar) i) (fun _ ↦ 0)

theorem roleGuard_continuous (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (role : Role) (cue i : Fin N) (bar : ℝ) :
    Continuous (fun t : ℝ≥0 ↦ roleGuard role cue
      (fun j ↦ (E.supportHistory ω).x t j - bar) i) := by
  cases role
  · exact (Readiness.activity_continuous E ω cue).sub continuous_const
  · exact (Readiness.activity_continuous E ω i).sub continuous_const
  · exact ((Readiness.activity_continuous E ω cue).sub continuous_const).min
      ((Readiness.activity_continuous E ω i).sub continuous_const)

/-- AS2.2's stopping-time assertion, for cue, meaning, or recognition.
Adaptation is inherited from the constructed native run. -/
theorem firstRole_stopping (E : StateExperiment Ω N n T Λ J) (role : Role)
    (cue : Fin N) (carriers : Finset (Fin N)) (bar : ℝ) :
    IsStoppingTime E.ground.filtration (firstRole E role cue carriers bar) := by
  apply isStoppingTime_nativeTime
  · intro i t
    have hc := ((Readiness.activity_adapted E cue t).measurable.sub
      (measurable_const (a := bar)))
    have hi := ((Readiness.activity_adapted E i t).measurable.sub
      (measurable_const (a := bar)))
    cases role
    · exact hc.stronglyMeasurable
    · exact hi.stronglyMeasurable
    · exact (hc.min hi).stronglyMeasurable
  · intro ω i
    exact roleGuard_continuous E ω role cue i bar
  · exact isStoppingTime_const _ 0

/-- AS2.2's exact deadline event; continuity includes the boundary hit. -/
theorem firstRole_le_iff (E : StateExperiment Ω N n T Λ J) (role : Role)
    (cue : Fin N) (carriers : Finset (Fin N)) (bar : ℝ) (ω : Ω) (H : ℝ≥0) :
    firstRole E role cue carriers bar ω ≤ H ↔ ∃ t ≤ H,
      (0 : WithBot ℝ) ≤ roleMargin role cue carriers (margin E ω bar t) := by
  unfold firstRole
  rw [nativeTime_le_iff
    (fun i : roleCarriers role cue carriers ↦ roleGuard_continuous E ω role cue i bar) H]
  have he (t : ℝ≥0) : margin E ω bar t =
      (fun j ↦ (E.supportHistory ω).x t j - bar) :=
    funext (margin_eq_activity E ω bar t.coe_nonneg)
  simp only [zero_le, true_and, roleMargin, carrierMargin_nonneg, Subtype.exists, he, exists_prop]

/-- The AS2.2 distribution is a probability of a measurable event. -/
theorem firstRole_event_measurable (E : StateExperiment Ω N n T Λ J) (role : Role)
    (cue : Fin N) (carriers : Finset (Fin N)) (bar : ℝ) (H : ℝ≥0) :
    MeasurableSet {ω | ∃ t ≤ H,
      (0 : WithBot ℝ) ≤ roleMargin role cue carriers (margin E ω bar t)} := by
  have he : {ω | ∃ t ≤ H,
      (0 : WithBot ℝ) ≤ roleMargin role cue carriers (margin E ω bar t)} =
      {ω | firstRole E role cue carriers bar ω ≤ H} := by
    ext ω
    exact (firstRole_le_iff E role cue carriers bar ω H).symm
  rw [he]
  exact E.ground.filtration.le H _ (firstRole_stopping E role cue carriers bar H)

/-- The first meaning hit is the minimum of its individual hits, with
the empty minimum infinity. This is not a statement about recognition. -/
theorem firstMeaning_minimum (E : StateExperiment Ω N n T Λ J)
    (cue : Fin N) (carriers : Finset (Fin N)) (bar : ℝ) (ω : Ω) :
    firstRole E .meaning cue carriers bar ω = Finset.univ.inf
      (fun i : carriers ↦ levelHit (fun t ω ↦ (E.supportHistory ω).x t i - bar) 0 ω) :=
  nativeTime_eq_inf_hits (fun i ↦ roleGuard_continuous E ω .meaning cue i bar)

/-- AS2.3's complete own-run margins are bracketed by the computed load
comparison. The primitive box and cell loads generate the event and price. -/
theorem meaning_enclosure_own {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0}
    (B : OwnBox E H) (C : Ω → LoadComparison B) (hH : H ≤ E.horizon) (bar : ℝ) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - B.errorProbability ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
        (C ω).reference i t - (C ω).activityError i t - bar ≤ margin E ω bar t i ∧
        margin E ω bar t i ≤ (C ω).reference i t + (C ω).activityError i t - bar := by
  obtain ⟨good, hm, _, hmass, he⟩ := comparison_family_event B C hH
  refine ⟨good, hm, hmass, ?_⟩
  intro ω hω t ht i
  rw [margin_eq_activity E ω bar ht.1]
  have hh := abs_le.mp (he ω hω t ht i)
  constructor <;> linarith

/-- AS2.4's point or whole-interval probability bounds. The index type
can be a singleton or an interval, so the price is paid once for all reads.
The meaning's upper margin is strictly negative in the sufficient event. -/
theorem unrecognized_probability_own {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0}
    (B : OwnBox E H) (C : Ω → LoadComparison B) (hH : H ≤ E.horizon) (bar : ℝ)
    {I : Type*} (time : I → ℝ) (ht : ∀ k, time k ∈ Icc (0 : ℝ) H)
    (cue : Fin N) (carriers : Finset (Fin N)) :
    let lower := {ω | ∀ k,
      0 ≤ (C ω).reference cue (time k) - (C ω).activityError cue (time k) - bar ∧
      ∀ i ∈ carriers,
        (C ω).reference i (time k) + (C ω).activityError i (time k) - bar < 0}
    let upper := {ω | ∀ k,
      0 ≤ (C ω).reference cue (time k) + (C ω).activityError cue (time k) - bar ∧
      ∀ i ∈ carriers,
        (C ω).reference i (time k) - (C ω).activityError i (time k) - bar < 0}
    let actual := {ω | ∀ k, unrecognized cue carriers (margin E ω bar (time k))}
    max 0 (E.ground.μ.real lower - B.errorProbability) ≤ E.ground.μ.real actual ∧
      E.ground.μ.real actual ≤ min 1 (E.ground.μ.real upper + B.errorProbability) := by
  have := E.ground.probability
  dsimp only
  obtain ⟨good, hm, hmass, he⟩ := meaning_enclosure_own B C hH bar
  have hfail : E.ground.μ.real goodᶜ ≤ B.errorProbability := by
    have h := probReal_add_probReal_compl (μ := E.ground.μ) hm
    linarith
  apply criterion_probability_clipped E.ground.μ good _ _ _ hfail
  · intro ω hω k
    exact ⟨(hω.2 k).1.trans (he ω hω.1 _ (ht k) _).1,
      fun i hi ↦ (he ω hω.1 _ (ht k) i).2.trans_lt ((hω.2 k).2 i hi)⟩
  · intro ω hω k
    exact ⟨(hω.2 k).1.trans (he ω hω.1 _ (ht k) _).2,
      fun i hi ↦ (he ω hω.1 _ (ht k) i).1.trans_lt ((hω.2 k).2 i hi)⟩

end
end MindFormal.Awareness
