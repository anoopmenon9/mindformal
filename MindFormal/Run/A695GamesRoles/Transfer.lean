import MindFormal.Run.A678NativeEncounter.Acquisition
import MindFormal.Tools.A641Awareness.TransferLogic
import MindFormal.Tools.A640Standards.KernelError
import MindFormal.Tools.A640SharedReports.StationaryError

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A674GeneralNoise A678NativeEncounter
open CountableContinuationRepair CountableScopeRepair ItoFiltration
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The finite discrete instrument retains actual focus AND act labels,
including missing/deadline slots. Continuous event times are not rounded
and claimed equal in total variation. -/
abbrev LabelHistory (count : A → Bool → ℕ) := (a : A) → (c : Bool) →
  Fin (count a c) → (Fin (N a) ⊕ Unit)

def actualLabels (H : ℝ≥0) (count : A → Bool → ℕ) (ω : Ω) : LabelHistory (N := N) count :=
  fun a c k ↦ ((E.observed.records H ω a c).val.val k.val).2

omit [Finite J] in
theorem actualLabels_measurable (H : ℝ≥0) (count : A → Bool → ℕ) :
    Measurable (actualLabels E H count) := by
  have hr : Measurable (E.observed.records H) :=
    (E.observed.measurable_records H).mono (ℱ.le _) le_rfl
  apply Measurable.of_eval
  intro a
  apply Measurable.of_eval
  intro c
  apply Measurable.of_eval
  intro k
  exact measurable_snd.comp ((measurable_pi_apply k.val).comp
    (measurable_subtype_coe.comp (measurable_subtype_coe.comp
      ((measurable_pi_apply c).comp ((measurable_pi_apply a).comp hr)))))

/-- IG1.5's input certificate: a checked reflected reference on the
original finite Brownian ground, complete writer discrepancy, localization,
initial/cap/reference failure enclosure and every native focus/act race.
No actual successful event or desired history law is a field. -/
structure FiniteComparison (H : ℝ≥0) where
  reference : CheckedReference (N := N) (n := n) (V := V) (Λ := Λ) hB H
  stop : Ω → WithTop ℝ≥0
  stopping : IsStoppingTime ℱ stop
  initialError : ℝ
  noiseMargin : ℝ
  lipschitz : ℝ
  integratedError : ℝ
  radius : ℝ
  enclosureError : ℝ
  initial_nonnegative : 0 ≤ initialError
  noise_positive : 0 < noiseMargin
  lipschitz_nonnegative : 0 ≤ lipschitz
  integrated_nonnegative : 0 ≤ integratedError
  cap : GroupCoordinate (N := N) (n := n) (V := V) (Λ := Λ) → ℝ
  cap_nonnegative : ∀ c, 0 ≤ cap c
  enclosure : Set Ω
  enclosure_measurable : MeasurableSet enclosure
  enclosure_mass : 1-enclosureError ≤ μ.real enclosure
  budget : ∀ ω ∈ enclosure, TransferBudget E reference stop ω
    initialError noiseMargin lipschitz integratedError radius cap
  close : 2*(initialError+noiseMargin+integratedError)*Real.exp (2*lipschitz*H) < radius
  count : A → Bool → ℕ
  races : ∀ ω ∈ enclosure, ∀ a c, EventMargins E reference ω a c (count a c)
    (2*(initialError+noiseMargin+integratedError)*Real.exp (2*lipschitz*H))
  labels : Ω → LabelHistory (N := N) count
  labels_measurable : Measurable labels
  label_read : ∀ ω (hω : ω ∈ enclosure) a c (k : Fin (count a c)),
    labels ω a c k = Sum.inl ((races ω hω a c).label k.val)

namespace FiniteComparison
variable {E} {H : ℝ≥0} (D : FiniteComparison E H)

def error : ℝ := min 1 (D.enclosureError + ∑ c, rowPrice D.noiseMargin (D.cap c))

theorem history (floor : FloorOnly E) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ D.enclosure ∧
      1-D.error ≤ μ.real good ∧
      (∀ ω ∈ good, actualLabels E H D.count ω = D.labels ω) ∧
      Page.totalVariation (μ.map (actualLabels E H D.count)) (μ.map D.labels) ≤ D.error := by
  obtain ⟨good, hm, hsub, hp, hlabels⟩ := complete_native_labels E D.reference floor
    D.stop D.stopping D.initial_nonnegative D.noise_positive D.lipschitz_nonnegative
    D.integrated_nonnegative D.cap D.cap_nonnegative D.enclosure
    D.enclosure_measurable D.enclosure_mass D.budget D.close D.count D.races
  have hs : ∀ ω ∈ good, actualLabels E H D.count ω = D.labels ω := by
    intro ω hω
    obtain ⟨he, hl, _⟩ := hlabels ω hω
    funext a c k
    obtain ⟨t, _, ht, _⟩ := hl a c k.val k.isLt
    rw [D.label_read ω he a c k]
    change ((E.observed.records H ω a c).val.val k.val).2 = _
    rw [ht]
  exact ⟨good, hm, hsub, hp, hs,
    A641Awareness.coupled_labels_tv μ good hm _ _
      (actualLabels_measurable E H D.count) D.labels_measurable hp hs⟩

theorem event_error (floor : FloorOnly E) (event : Set (LabelHistory (N := N) D.count))
    (he : MeasurableSet event) :
    |(μ.map (actualLabels E H D.count)).real event-(μ.map D.labels).real event| ≤ D.error := by
  have := actualLabels_measurable E H D.count
  let : IsProbabilityMeasure (μ.map (actualLabels E H D.count)) := inferInstance
  let : IsProbabilityMeasure (μ.map D.labels) := inferInstance
  exact ((Page.totalVariation_attained _ _).2 event he).trans (D.history floor).choose_spec.2.2.2.2

theorem completion_error (floor : FloorOnly E)
    (complete : Set (LabelHistory (N := N) D.count)) (hc : MeasurableSet complete)
    (pos : D.error < (μ.map D.labels).real complete) :
    0 < (μ.map (actualLabels E H D.count)).real complete ∧
      Page.totalVariation (cond (μ.map (actualLabels E H D.count)) complete)
        (cond (μ.map D.labels) complete) ≤
          min 1 (2*D.error/((μ.map D.labels).real complete-D.error)) := by
  let : IsProbabilityMeasure (μ.map (actualLabels E H D.count)) := inferInstance
  let : IsProbabilityMeasure (μ.map D.labels) := inferInstance
  exact A640Standards.KernelError.conditioned_tv _ _ complete hc
    (D.history floor).choose_spec.2.2.2.2 pos

theorem completion_error_lowerfree (floor : FloorOnly E)
    (complete : Set (LabelHistory (N := N) D.count)) (hc : MeasurableSet complete)
    {d : ℝ} (hd : 0 < d)
    (ha : d ≤ (μ.map (actualLabels E H D.count)).real complete)
    (hr : d ≤ (μ.map D.labels).real complete) :
    Page.totalVariation (cond (μ.map (actualLabels E H D.count)) complete)
      (cond (μ.map D.labels) complete) ≤ min 1 (2*D.error/d) :=
  A640SharedReports.conditional_tv_lowerfree _ _ complete hc hd ha hr
    (D.history floor).choose_spec.2.2.2.2

/-- The consumer can project any finite discrete history statistic,
including jointly sampled rounds, completion and reached-node events.
All conditional error bills pay for their actual visit/completion mass. -/
def HistoryTransfer : Prop :=
  NativeAcquisition E ∧
  (∃ good : Set Ω, MeasurableSet good ∧ good ⊆ D.enclosure ∧
    1-D.error ≤ μ.real good ∧
    ∀ ω ∈ good, actualLabels E H D.count ω = D.labels ω) ∧
  Page.totalVariation (μ.map (actualLabels E H D.count)) (μ.map D.labels) ≤ D.error ∧
  (∀ event : Set (LabelHistory (N := N) D.count), MeasurableSet event →
    |(μ.map (actualLabels E H D.count)).real event-(μ.map D.labels).real event| ≤ D.error) ∧
  (∀ complete : Set (LabelHistory (N := N) D.count), MeasurableSet complete →
    ∀ d : ℝ, 0 < d →
    d ≤ (μ.map (actualLabels E H D.count)).real complete →
    d ≤ (μ.map D.labels).real complete →
    Page.totalVariation (cond (μ.map (actualLabels E H D.count)) complete)
      (cond (μ.map D.labels) complete) ≤ min 1 (2*D.error/d))

theorem history_transfer (floor : FloorOnly E) : D.HistoryTransfer := by
  obtain ⟨good, hm, hs, hp, hsame, htv⟩ := D.history floor
  exact ⟨native_acquisition E floor, ⟨good, hm, hs, hp, hsame⟩, htv,
    fun event he ↦ D.event_error floor event he,
    fun complete hc d hd ha hr ↦ D.completion_error_lowerfree floor complete hc hd ha hr⟩

end FiniteComparison
end
end MindFormal.A695GamesRoles
