import MindFormal.Run.RedundantPrice.SourceTransfer

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.RedundantPrice
noncomputable section
open Set MeasureTheory
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- Full state/awareness/score, release/priority and first-hit conclusions.
The box, target and innovation premises are supplied outside this proposition. -/
def PathTransfer (R : PhysicalGlobalData N n T Λ) (H : ℝ) (B : AggregateBox R H)
    (C : AggregateComparison R H B) (w : Fin n → T → ℝ) (V : Fin N → ℝ) (Ev0 : ℝ) : Prop :=
  (∀ t ∈ Icc (0:ℝ) H,InCorridorBox (R.state 0) B.X B.Xr B.ρW B.ρv (R.state t)) ∧
  (∀ t ∈ Icc (0:ℝ) H,∀ i,|mindActivity (R.state t) i-C.reference i t| ≤ C.activityError) ∧
  (∀ t ∈ Icc (0:ℝ) H,∀ cue α,
    (α+C.activityError ≤ C.reference cue t → α ≤ mindActivity (R.state t) cue) ∧
    (C.reference cue t+C.activityError < α → mindActivity (R.state t) cue < α)) ∧
  (∀ a d,|(R.reads.scores false (R.realPath H) a-R.reads.scores false (R.realPath H) d)-
      (referenceScore C V H a-referenceScore C V H d)| ≤
        2*C.activityError+2*(Ev0+valueWeight w*(B.Kv*H+B.dv))) ∧
  (∀ t ∈ Icc (0:ℝ) H,∀ i,|R.reads.scores false (R.realPath t) i-
    referenceScore C V t i| ≤ scoreError C w Ev0) ∧
  (∀ k r winner,(R.native H false).release k=r → r ≤ H →
    (record R H k=some (r,winner) ↔ R.reads.outputs winner=true ∧
      R.reads.actionBar ≤ R.reads.scores false (R.realPath r) winner ∧
      (∀ j,R.reads.outputs j=true → R.reads.scores false (R.realPath r) j ≤
        R.reads.scores false (R.realPath r) winner) ∧
      (∀ j,R.reads.outputs j=true → R.reads.scores false (R.realPath r) j=
        R.reads.scores false (R.realPath r) winner → winner ≤ j))) ∧
  (∀ k winner L U,0 ≤ L → L ≤ U → U ≤ H → 0 ≤ (R.native H false).release k →
    (R.native H false).release k ≤ U → R.reads.outputs winner=true →
    (∀ t,(R.native H false).release k ≤ t → t < L → ∀ j,R.reads.outputs j=true →
      referenceScore C V t j+scoreError C w Ev0 < R.reads.actionBar) →
    R.reads.actionBar ≤ referenceScore C V U winner-scoreError C w Ev0 →
    (∀ t ∈ Icc L U,∀ j,j ≠ winner → R.reads.outputs j=true →
      referenceScore C V t j+scoreError C w Ev0 <
        referenceScore C V t winner-scoreError C w Ev0) →
    ∃ t ∈ Icc L U,record R H k=some (t,winner))

theorem path_transfer (R : PhysicalGlobalData N n T Λ) (H : ℝ) (hH : 0 ≤ H)
    (B : AggregateBox R H) (C : AggregateComparison R H B) (hn : B.Innovations)
    (w : Fin n → T → ℝ) (V : Fin N → ℝ) (Ev0 : ℝ)
    (initial : ∀ i,|valueRead w (R.state 0) i-V i| ≤ Ev0)
    (read : ∀ t ∈ Icc (0:ℝ) H,∀ i,R.reads.scores false (R.realPath t) i=
      mindActivity (R.state t) i+valueRead w (R.state t) i) :
    PathTransfer R H B C w V Ev0 :=
  ⟨fun t ht ↦ (B.closes hn t ht).1,C.activity_error_at hn,
    fun t ht cue _ ↦ awareness_transfer (C.activity_error_at hn t ht cue),
    affine_contrast_error C hH hn w V Ev0 initial (read H ⟨hH,le_rfl⟩),
    affine_score_error_at C hn w V Ev0 initial read,
    release_iff R H,certified_window C hn w V Ev0 initial read⟩

/-- Source-admitted finite certificate on the actual aggregate original paths.
It contains primitive coefficient and full-pool comparisons, raw innovation
allowances, clock facts and reference margins. It contains no actual state-error
bound, successful event, desired winner, or native probability conclusion. -/
structure TransferCertificate {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (R : Ω → PhysicalGlobalData N n T Λ) (H : ℝ)
    (k : ℕ) (a d : Fin N) (r : Ω → ℝ) where
  box : ∀ ω,AggregateBox (R ω) H
  comparison : ∀ ω,AggregateComparison (R ω) H (box ω)
  weights : Ω → Fin n → T → ℝ
  values : Ω → Fin N → ℝ
  initialValueError : Ω → ℝ
  good : Set Ω
  failure : ℝ
  horizon_nonneg : 0 ≤ H
  good_measurable : MeasurableSet good
  mass : 1-failure ≤ μ.real good
  noise : ∀ ω ∈ good,(box ω).Innovations
  initial : ∀ ω ∈ good,∀ i,
    |valueRead (weights ω) ((R ω).state 0) i-values ω i| ≤ initialValueError ω
  read : ∀ ω ∈ good,∀ t ∈ Icc (0:ℝ) H,∀ i,
    (R ω).reads.scores false ((R ω).realPath t) i=
      mindActivity ((R ω).state t) i+valueRead (weights ω) ((R ω).state t) i
  release : ∀ ω ∈ good,((R ω).native H false).release k=r ω ∧ r ω ∈ Icc (0:ℝ) H
  outputs : ∀ ω ∈ good,(R ω).reads.outputs a=true ∧ (R ω).reads.outputs d=true
  qualifies : ∀ ω ∈ good,(R ω).reads.actionBar ≤
    max (referenceScore (comparison ω) (values ω) (r ω) a-
      scoreError (comparison ω) (weights ω) (initialValueError ω))
      (referenceScore (comparison ω) (values ω) (r ω) d-
        scoreError (comparison ω) (weights ω) (initialValueError ω))
  rivals : ∀ ω ∈ good,∀ j,j ≠ a → j ≠ d → (R ω).reads.outputs j=true →
    referenceScore (comparison ω) (values ω) (r ω) j+
      scoreError (comparison ω) (weights ω) (initialValueError ω) <
    max (referenceScore (comparison ω) (values ω) (r ω) a-
      scoreError (comparison ω) (weights ω) (initialValueError ω))
      (referenceScore (comparison ω) (values ω) (r ω) d-
        scoreError (comparison ω) (weights ω) (initialValueError ω))
  reference_measurable : Measurable (fun ω ↦
    referenceScore (comparison ω) (values ω) (r ω) a-
      referenceScore (comparison ω) (values ω) (r ω) d)
  error_measurable : Measurable (fun ω ↦
    2*scoreError (comparison ω) (weights ω) (initialValueError ω))
  native_measurable : MeasurableSet {ω | record (R ω) H k=some (r ω,a)}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {R : Ω → PhysicalGlobalData N n T Λ} {H : ℝ} {k : ℕ} {a d : Fin N} {r : Ω → ℝ}

def TransferOutcome (P : TransferCertificate μ R H k a d r) : Prop :=
  (∀ ω ∈ P.good,PathTransfer (R ω) H (P.box ω) (P.comparison ω)
    (P.weights ω) (P.values ω) (P.initialValueError ω)) ∧
  max 0 (μ.real {ω | 2*scoreError (P.comparison ω) (P.weights ω) (P.initialValueError ω) <
    referenceScore (P.comparison ω) (P.values ω) (r ω) a-
      referenceScore (P.comparison ω) (P.values ω) (r ω) d}-P.failure) ≤
        μ.real {ω | record (R ω) H k=some (r ω,a)} ∧
  μ.real {ω | record (R ω) H k=some (r ω,a)} ≤
    min 1 (μ.real {ω | -(2*scoreError (P.comparison ω) (P.weights ω) (P.initialValueError ω)) ≤
      referenceScore (P.comparison ω) (P.values ω) (r ω) a-
        referenceScore (P.comparison ω) (P.values ω) (r ω) d}+P.failure)

theorem transfer_completion [IsProbabilityMeasure μ]
    (P : TransferCertificate μ R H k a d r) : TransferOutcome P :=
  ⟨fun ω hω ↦ path_transfer (R ω) H P.horizon_nonneg (P.box ω) (P.comparison ω)
    (P.noise ω hω) (P.weights ω) (P.values ω) (P.initialValueError ω)
    (P.initial ω hω) (P.read ω hω),
    certified_probability μ R H P.box P.comparison P.weights P.values P.initialValueError
      k a d r P.good P.failure P.good_measurable P.mass P.noise P.initial P.read
      P.release P.outputs P.qualifies P.rivals P.reference_measurable P.error_measurable
      P.native_measurable⟩

end
end MindFormal.RedundantPrice
