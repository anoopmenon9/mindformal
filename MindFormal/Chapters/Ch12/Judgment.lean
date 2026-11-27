import MindFormal.Run.ComparisonCertificate
import MindFormal.Tools.FiniteDecisionTests
import MindFormal.Tools.FiniteMargins
set_option linter.style.header false

namespace MindFormal.Judgment
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- J3 on an arbitrary selected catalogue in one actual state. Repeated
labels are allowed algebraically; an event interpretation must declare its
distinct exhaustive atoms separately. -/
theorem calibration_own_floor_corner {A : Type*} [Fintype A]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (t χ : ℝ) (hχ : 0 < χ)
    (label : A → Fin N) (π : A → ℝ) :
    (FiniteDecision.Probability (fun a ↦ (E.supportHistory ω).x t (label a) / χ) ↔
      (∑ a, (E.supportHistory ω).x t (label a)) = χ) ∧
    ((∀ a, (E.supportHistory ω).x t (label a) / χ = π a) ↔
      ∀ a, (E.supportHistory ω).x t (label a) = χ * π a) := by
  constructor
  · unfold FiniteDecision.Probability
    have hpos : ∀ a, 0 ≤ (E.supportHistory ω).x t (label a) / χ :=
      fun a ↦ div_nonneg (((E.supportHistory ω).realPath t).property.1 (label a)) hχ.le
    constructor
    · intro h
      exact (SupportRead.unit_mass_iff hχ (fun a ↦ (E.supportHistory ω).x t (label a))).mp h.2
    · intro h
      exact ⟨hpos, (SupportRead.unit_mass_iff hχ
        (fun a ↦ (E.supportHistory ω).x t (label a))).mpr h⟩
  · exact SupportRead.calibration_iff hχ _ _

/-- A separately named union has the member-sum read exactly at the
corresponding activity sum. Names alone do not impose this equality. -/
theorem named_union_iff (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (t χ : ℝ) (hχ : 0 < χ) (S : Finset (Fin N)) (name : Fin N) :
    (E.supportHistory ω).x t name / χ = (∑ i ∈ S, (E.supportHistory ω).x t i / χ) ↔
      (E.supportHistory ω).x t name = ∑ i ∈ S, (E.supportHistory ω).x t i := by
  rw [← Finset.sum_div]
  exact div_left_inj' hχ.ne'

/-- A positive declared unit carries any computed activity allowance to
its likelihood read. The original and refined coefficient events supply the
activity inequality; scaling introduces neither a path hold nor a new event. -/
theorem read_of_enclosure {actual ref e χ : ℝ} (hχ : 0 < χ)
    (he : |actual - ref| ≤ e) : |actual/χ - ref/χ| ≤ e/χ := by
  rw [← sub_div,abs_div,abs_of_pos hχ]
  exact div_le_div_of_nonneg_right he hχ.le

/-- J12–J13 on the moving mind: every fixed-unit activity read lies within
its complete computed comparison bill on one measurable event of the stated
mass. The coefficient box and loads are entry certificate data. The reference
is the finite formula `C.reference`, never the unknown actual target. Ordinary
activity floors are the existing native run's scope. -/
theorem read_enclosure_own_floor_corner {E : StateExperiment Ω N n T Λ J}
    {H : ℝ≥0} (B : OwnBox E H) (C : LoadComparison B) (hH : H ≤ E.horizon)
    (χ : ℝ) (hχ : 0 < χ) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ B.stream ∧
      1 - B.errorProbability ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
        |(E.supportHistory ω).x t i / χ - C.reference i t / χ| ≤ C.activityError i t / χ := by
  obtain ⟨good, hgm, hsub, hmass, he⟩ := C.event hH
  refine ⟨good, hgm, hsub, hmass, fun ω hω t ht i ↦ ?_⟩
  exact read_of_enclosure hχ (he ω hω t ht i)

/-- J14 for any finite same-run battery, with arbitrary declared read times
and signed coefficients. Its sign transfers whenever the computed contrast
strictly exceeds the complete bill. No independence or mean-path claim enters. -/
theorem contrast_own_floor {A : Type*} [Fintype A]
    {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0}
    (B : OwnBox E H) (C : LoadComparison B) (hH : H ≤ E.horizon)
    (χ : ℝ) (hχ : 0 < χ) (label : A → Fin N) (time γ : A → ℝ)
    (htime : ∀ a, time a ∈ Icc (0 : ℝ) H) :
    let ref := ∑ a, γ a * (C.reference (label a) (time a) / χ)
    let bill := ∑ a, |γ a| * (C.activityError (label a) (time a) / χ)
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - B.errorProbability ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good,
        |(∑ a, γ a * ((E.supportHistory ω).x (time a) (label a) / χ)) - ref| ≤ bill ∧
        (bill < |ref| →
          ((0 < ∑ a, γ a * ((E.supportHistory ω).x (time a) (label a) / χ)) ↔ 0 < ref) ∧
          ((∑ a, γ a * ((E.supportHistory ω).x (time a) (label a) / χ)) < 0 ↔ ref < 0)) := by
  obtain ⟨good, hgm, -, hmass, he⟩ := read_enclosure_own_floor_corner B C hH χ hχ
  refine ⟨good, hgm, hmass, fun ω hω ↦ ?_⟩
  have herr := finite_contrast_error γ _ _ _ (fun a ↦ he ω hω (time a) (htime a) (label a))
  exact ⟨herr, fun hm ↦ margin_sign herr hm⟩

/-- J14's accuracy and inaccuracy certificates, simultaneously for all actual
read coordinates and times. A thin interval makes neither claim. -/
theorem calibration_margin_own_floor {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0}
    (B : OwnBox E H) (C : LoadComparison B) (hH : H ≤ E.horizon)
    (χ : ℝ) (hχ : 0 < χ) (π : Fin N → ℝ) (ε : ℝ) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - B.errorProbability ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
        (|C.reference i t / χ - π i| + C.activityError i t / χ ≤ ε →
          |(E.supportHistory ω).x t i / χ - π i| ≤ ε) ∧
        (ε < |C.reference i t / χ - π i| - C.activityError i t / χ →
          ε < |(E.supportHistory ω).x t i / χ - π i|) := by
  obtain ⟨good, hgm, -, hmass, he⟩ := read_enclosure_own_floor_corner B C hH χ hχ
  refine ⟨good, hgm, hmass, fun ω hω t ht i ↦ ?_⟩
  have herr := he ω hω t ht i
  constructor
  · intro h
    have htri := abs_sub_le ((E.supportHistory ω).x t i / χ) (C.reference i t / χ) (π i)
    linarith
  · intro h
    have htri := abs_sub_le (C.reference i t / χ) ((E.supportHistory ω).x t i / χ) (π i)
    have hrev : |C.reference i t / χ - (E.supportHistory ω).x t i / χ| ≤
        C.activityError i t / χ := by rw [abs_sub_comm]; exact herr
    linarith

end
end MindFormal.Judgment
