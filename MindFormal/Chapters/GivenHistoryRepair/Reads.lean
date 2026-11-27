import MindFormal.Run.GivenCompleteHistory.Events
import MindFormal.Chapters.Ch13.DescriptionWeightsAlgebra.Comparisons
import MindFormal.Chapters.Ch12.Information
import MindTag
set_option linter.style.header false

namespace MindFormal.GivenHistoryRepair
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld GivenCompleteHistory
open scoped NNReal BigOperators
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : History (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (hB := hB))

def field (a : A) (t : ℝ≥0) (ω : Ω) :
    DescriptionWeights.Field (Fin (N a)) (E.observed.member a).activity.σ where
  z := support E.observed a t ω
  nonneg _ := (E.observed.member a).transform.nonneg _

/-- 16.21.2 (DW1.1–6), L563 scope repair. P: a supplied complete native
experiment E on its original (Ω,μ,ℱ,B,J), member a, sample ω, time t,
coordinate i and fixed positive likelihood unit χ; no finite J premise.
H: E supplies full original equations, reflection, returned inputs and clocks.
Each positive-partition conclusion retains its positive remaining load L,
strictly positive normalized probabilities, full-pool identity and simultaneous
calibration holds. C: the actual complete transformed field has the rectified
target read, positive calibration iff, zero cutoff, necessary capacity price
and exact pool formula. An enclosure of actual activity pays error/χ; it is
not an assumed calibration or a private renormalization of selected supports. -/
@[clause "16.21" 2]
theorem result_16_21_2_L563 (a : A) (ω : Ω) (t : ℝ≥0) (i : Fin (N a))
    {χ : ℝ} (hχ : 0 < χ) :
    let I := E.observed.member a
    let F := field E a t ω
    F.weight χ I.activity.g i =
      DescriptionWeightsAlgebra.read χ I.activity.g (F.z i) F.total ∧
    (∀ p : ℝ, 0 < p → (F.weight χ I.activity.g i = p ↔
      F.z i = F.total * (I.activity.g + χ * p))) ∧
    (F.weight χ I.activity.g i = 0 ↔ F.z i ≤ I.activity.g * F.total) ∧
    (∀ (C : Type) [Fintype C] (label : C ↪ Fin (N a)) (p : C → ℝ) (L : ℝ),
      0 < L → (∀ c, 0 < p c) → (∑ c, p c) = 1 →
      F.total = L + ∑ c, F.z (label c) →
      (∀ c, F.weight χ I.activity.g (label c) = p c) →
      (Fintype.card C : ℝ) * I.activity.g + χ < 1 ∧
      F.total = L / (1 - (Fintype.card C : ℝ) * I.activity.g - χ)) ∧
    (∀ error : ℝ, |activity E.observed a t ω i - target E.observed a t ω i| ≤ error →
      |likelihood E.observed a χ t ω i - F.weight χ I.activity.g i| ≤ error / χ) := by
  intro I F
  have hP := F.total_pos I.activity.σ_pos
  refine ⟨rfl, ?_, DescriptionWeightsAlgebra.read_zero hχ hP, ?_, ?_⟩
  · intro p hp
    exact DescriptionWeightsAlgebra.read_calibration hχ hP hp
  · intro C _ label p L hL hp hsum htotal hcal
    have hz : ∀ c, F.z (label c) = F.total * (I.activity.g + χ * p c) :=
      fun c ↦ (DescriptionWeightsAlgebra.read_calibration hχ hP (hp c)).mp (hcal c)
    have h := SupportRead.positive_calibration_pool hL hP p (fun c ↦ F.z (label c))
      hsum hz htotal
    exact ⟨by linarith [h.1], h.2⟩
  · intro error he
    change |activity E.observed a t ω i / χ - target E.observed a t ω i / χ| ≤ _
    rw [← sub_div, abs_div, abs_of_pos hχ]
    exact div_le_div_of_nonneg_right he hχ.le

/-- 15.9.14 (J6), L563 scope repair. P: one complete presented physical
experiment E, its common law μ and actual path, fixed activity instrument
(a,t,i,χ), and two hidden posterior annotations 1 and 0. H: ε<1/2 only;
all native writers, original sources, attention and causal receipts remain
inside the same experiment. C: the two success probabilities sum to at most
one and at least one is at most one half. No finite counterexample, new
acquisition family, independent randomness or posterior read is substituted. -/
@[clause "15.9" 14]
theorem result_15_9_14_L563 (a : A) (t : ℝ≥0) (i : Fin (N a))
    (χ ε : ℝ) (hε : ε < 1 / 2) :
    μ.real {ω | |likelihood E.observed a χ t ω i - 1| ≤ ε} +
      μ.real {ω | |likelihood E.observed a χ t ω i| ≤ ε} ≤ 1 ∧
    (μ.real {ω | |likelihood E.observed a χ t ω i - 1| ≤ ε} ≤ 1 / 2 ∨
      μ.real {ω | |likelihood E.observed a χ t ω i| ≤ ε} ≤ 1 / 2) := by
  have hr := likelihood_measurable E.observed a χ t i
  have hA : MeasurableSet {ω | |likelihood E.observed a χ t ω i - 1| ≤ ε} :=
    measurableSet_le (hr.sub_const 1).abs measurable_const
  have hC : MeasurableSet {ω | |likelihood E.observed a χ t ω i| ≤ ε} :=
    measurableSet_le hr.abs measurable_const
  have hd : Disjoint {ω | |likelihood E.observed a χ t ω i - 1| ≤ ε}
      {ω | |likelihood E.observed a χ t ω i| ≤ ε} := by
    rw [Set.disjoint_left]
    intro ω ha hc
    change |likelihood E.observed a χ t ω i - 1| ≤ ε at ha
    change |likelihood E.observed a χ t ω i| ≤ ε at hc
    have ha' := (abs_le.mp ha).1
    have hc' := (abs_le.mp hc).2
    linarith
  have he := Logic.indistinguishable_errors μ hA hC hd
  have ha := probReal_add_probReal_compl (μ := μ) hA
  have hc := probReal_add_probReal_compl (μ := μ) hC
  refine ⟨by linarith, ?_⟩
  by_contra hn
  push Not at hn
  linarith [hn.1, hn.2]

/-- 19.22.24 (UO1.8), L563 scope repair. P: complete physical history
distribution E on its original law, fixed member, read unit, query time,
declared consequence carriers atoms and external probability instrument p.
H: calibrated is trialwise μ-almost-sure exact calibration of the actual
activity reads on those carriers. C: those random reads are integrable and
their means equal p, derived from equality to constants. No extra moment,
stationary occupation, conditional preparation law or finite J is assumed. -/
@[clause "19.22" 24]
theorem result_19_22_24_L563 (a : A) (χ : ℝ) (t : ℝ≥0)
    (atoms : Finset (Fin (N a))) (p : Fin (N a) → ℝ)
    (calibrated : ∀ᵐ ω ∂μ, ∀ i ∈ atoms, likelihood E.observed a χ t ω i = p i) :
    ∀ i ∈ atoms, Integrable (fun ω ↦ likelihood E.observed a χ t ω i) μ ∧
      (∫ ω, likelihood E.observed a χ t ω i ∂μ) = p i := by
  intro i hi
  have he : (fun ω ↦ likelihood E.observed a χ t ω i) =ᵐ[μ] fun _ ↦ p i :=
    calibrated.mono fun _ h ↦ h i hi
  refine ⟨(integrable_const (p i)).congr he.symm, ?_⟩
  rw [integral_congr_ae he]
  simp

/-- 24.5.1 (RD1.1), L563 scope repair. P: E's actual adapted continuous
activity, fixed calibrated finite carrier triples Q, bar/clearance, declared
stopping onset τ and any inclusive horizon H. H: hτ is stopping in E's
original filtration. C: cue notice is a stopping time, its event by H is
exactly a carrier hit between τ and H, and no hit gives infinity (including
an empty carrier list). Native input/focus/answer clocks are retained;
neither finite original J nor a reset at onset is used. -/
@[clause "24.5" 1]
theorem result_24_5_1_L563 (a : A) (Q : Readiness.Instrument (N a))
    (bar clearance : ℝ) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    IsStoppingTime ℱ (noticeTime E.observed a Q bar clearance τ) ∧
    (∀ (H : ℝ≥0) ω, noticeTime E.observed a Q bar clearance τ ω ≤ H ↔
      ∃ t : ℝ≥0, τ ω ≤ t ∧ t ≤ H ∧ ∃ q ∈ Q,
        bar + clearance ≤ activity E.observed a t ω q.1) ∧
    (∀ ω, noticeTime E.observed a Q bar clearance τ ω = ⊤ ↔
      ∀ t : ℝ≥0, τ ω ≤ t → ∀ q ∈ Q,
        activity E.observed a t ω q.1 < bar + clearance) :=
  ⟨notice_stopping E.observed a Q bar clearance hτ,
    notice_le E.observed a Q bar clearance τ,
    notice_no_hit E.observed a Q bar clearance τ⟩

/-- 24.10.10 (RD6.2), L563 scope repair. P: one actual complete pre-change
experiment E, fixed calibrated native answer instrument Q and read levels,
stopping onset τ, deadline lag H. H: hτ is stopping for the original
filtration. C: the actual timely answer event and concurrent interpretation
event are measurable and each unconditional chance is the expectation of
its conditional chance given the WHOLE stopped sigma-field hτ.measurableSpace.
The answer event uses E's original action-clock records and entering activity;
all preparation, outstanding returns, releases and correlations are retained.
No desired event, mean, independent future or favorable protocol is a premise. -/
@[clause "24.10" 10]
theorem result_24_10_10_L563 (a : A) (Q : Readiness.Instrument (N a))
    (bar clearance : ℝ) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) (H : ℝ≥0) :
    let B := answeredBy E.observed a Q bar clearance τ (fun ω ↦ τ ω + H)
    let F := {ω | understandingTime E.observed a Q bar clearance τ ω ≤
      ((τ ω + H : ℝ≥0) : WithTop ℝ≥0)}
    MeasurableSet B ∧ MeasurableSet F ∧
    μ.real B = ∫ ω, μ[B.indicator (fun _ ↦ (1 : ℝ)) | hτ.measurableSpace] ω ∂μ ∧
    μ.real F = ∫ ω, μ[F.indicator (fun _ ↦ (1 : ℝ)) | hτ.measurableSpace] ω ∂μ := by
  intro B F
  have ht : Measurable τ := hτ.measurable'.untopD 0
  have hd := ht.add_const H
  have hB := answeredBy_measurable E.observed a Q bar clearance ht hd
  have hF : MeasurableSet F := measurableSet_le
    (understanding_stopping E.observed a Q bar clearance hτ).measurable' hd.withTop_coe
  refine ⟨hB, hF, ?_, ?_⟩
  · rw [integral_condExp hτ.measurableSpace_le]
    exact (integral_indicator_one hB).symm
  · rw [integral_condExp hτ.measurableSpace_le]
    exact (integral_indicator_one hF).symm

end
end MindFormal.GivenHistoryRepair
