import MindFormal.Run.A769RestartConsumers.Reads
import MindTag

set_option linter.style.header false
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false

/-! 10.12.8: exemplar density has no independent effect when the complete
prepared-state distributions and the subsequent worlds agree. -/

namespace MindFormal.A769RestartConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A699Shared A759CompleteRestart
open scoped NNReal ENNReal

variable {A J : Type*} [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {Zw Ξ Rec : Type*} [MeasurableSpace Zw] [MeasurableSpace Ξ] [MeasurableSpace Rec]

/-- The arrival time of every content of every member at every level, after
the cut. -/
def arrivals {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ≥0 ‹_›}
    (X : ObservedContinuation μ ℱ A N n V Λ J) (ω : Ω) :
    (Σ a : A, Fin (N a)) × ℝ → ℝ≥0∞ :=
  fun q ↦ GivenHistoryRecords.arrival X q.1.1 q.1.2 q.2 ω

theorem arrivals_record {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration ℝ≥0 ‹_›} (X : ObservedContinuation μ ℱ A N n V Λ J) :
    arrivals X = recordArrivals ∘ contRecord X := by
  funext ω q
  exact (arrival_record X q.1.1 q.1.2 q.2 ω).symm

theorem arrived_record {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration ℝ≥0 ‹_›} (X : ObservedContinuation μ ℱ A N n V Λ J) (a : A)
    (i : Fin (N a)) (α : ℝ) (H : ℝ≥0) :
    {ω | GivenHistoryRecords.arrival X a i α ω ≤ H} =
      contRecord X ⁻¹' {ρ | recordArrival a i α ρ ≤ H} := by
  ext ω
  simp only [mem_ofPred_eq, mem_preimage, arrival_record]

/-- 10.12.8; L769. P: two completed training protocols, each any complete
native experiment `E₁`, `E₂` on its own finite original Brownian ground
(possibly different probability spaces) over one finite source set `J`, with
EQUATIONS' activity-only zero floor (`FloorOnly`; links and values unbounded,
no caps), each ended at a finite stopping cut `σ₁`, `σ₂`; no condition on the
protocols themselves, their example counts, densities or calendars.
H (the source's): the same instance `memb` in both; the same subsequent world
after each cut, specified as L759's world specification at one cut
(`CutWorld`: the translated world program is the one response `world` of the
complete retained state, the world's data and the strict-past acts, every
pending return kept; the world's data have the one conditional law `law`
given everything at the cut and the future innovations); the run's conditional
uniqueness, L759's measurably pathwise well-posed coupling `WellPosed` of that
instance and world, one response on both grounds (`hP`); and the same
distribution of the complete prepared state at the cuts (`hprep`): every
mind's state (W, x, v, r), both remaining refractory releases and the live
attention pulses, jointly with the world's retained state.
C: the complete future agrees in law: the joint law of the prepared state and
the complete continuation record (every member's whole path, push, received
stream and both clock records) is the same, hence the record law; the joint
law of every content's arrival time at every level is the same; and every
by-deadline arrival chance is the same. Proof: L759's restart at each cut
(`cut_edge`) gives each record law as one computed kernel mixed over the
prepared law; the kernel uses fresh innovations of the standard Wiener law of
`J`, the same on both grounds (`paths_law`), the same `law` and response.
No Markov reduction to (W, x, v, r), independent world redraw or equality of
the protocols is assumed; equal (W, x, v, r) marginals alone are not a
hypothesis that suffices. -/
@[clause "10.12" 8]
theorem result_10_12_8_L769
    [Finite J] {Ω₁ Ω₂ : Type*} [mΩ₁ : MeasurableSpace Ω₁] [mΩ₂ : MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁] {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₂]
    {ℱ₁ : Filtration ℝ≥0 mΩ₁} {ℱ₂ : Filtration ℝ≥0 mΩ₂}
    {B₁ : J → ℝ≥0 → Ω₁ → ℝ} {B₂ : J → ℝ≥0 → Ω₂ → ℝ}
    {hB₁ : BrownianFiltration μ₁ ℱ₁ B₁} {hB₂ : BrownianFiltration μ₂ ℱ₂ B₂}
    (E₁ : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB₁)
    (E₂ : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB₂)
    (floor₁ : A674GeneralNoise.FloorOnly E₁) (floor₂ : A674GeneralNoise.FloorOnly E₂)
    {σ₁ : Ω₁ → ℝ≥0} (hσ₁ : IsStoppingTime ℱ₁ (fun ω ↦ (σ₁ ω : WithTop ℝ≥0)))
    {σ₂ : Ω₂ → ℝ≥0} (hσ₂ : IsStoppingTime ℱ₂ (fun ω ↦ (σ₂ ω : WithTop ℝ≥0)))
    (memb : (a : A) → EquationInstance (N a) (n a) (V a) (Λ a) J)
    (hm₁ : E₁.observed.member = memb) (hm₂ : E₂.observed.member = memb)
    (world : WorldResponse A N n V Λ Zw Ξ)
    (law : Kernel ((MindsEntering A N n V Λ × Zw) × Sources J) Ξ) [IsMarkovKernel law]
    (W₁ : CutWorld hB₁ E₁ hσ₁ world law) (W₂ : CutWorld hB₂ E₂ hσ₂ world law)
    (I : Instrument A N n V Λ Zw Ξ Rec)
    (P₁ : WellPosed hB₁ memb world I) (P₂ : WellPosed hB₂ memb world I)
    (hP : P₁.response = P₂.response)
    (hprep : μ₁.map (prepared W₁) = μ₂.map (prepared W₂)) :
    μ₁.map (fun ω ↦ (prepared W₁ ω, contRecord (cutObserved E₁.observed hσ₁) ω)) =
        μ₂.map (fun ω ↦ (prepared W₂ ω, contRecord (cutObserved E₂.observed hσ₂) ω)) ∧
      μ₁.map (contRecord (cutObserved E₁.observed hσ₁)) =
        μ₂.map (contRecord (cutObserved E₂.observed hσ₂)) ∧
      μ₁.map (arrivals (cutObserved E₁.observed hσ₁)) =
        μ₂.map (arrivals (cutObserved E₂.observed hσ₂)) ∧
      ∀ (a : A) (i : Fin (N a)) (α : ℝ) (H : ℝ≥0),
        μ₁.real {ω | GivenHistoryRecords.arrival (cutObserved E₁.observed hσ₁) a i α ω ≤ H} =
          μ₂.real {ω | GivenHistoryRecords.arrival (cutObserved E₂.observed hσ₂) a i α ω ≤ H} := by
  have : Fintype J := Fintype.ofFinite J
  have hK := continuation_eq (law := law) P₁ P₂ hP
  have hjoint : μ₁.map (fun ω ↦ (prepared W₁ ω, contRecord (cutObserved E₁.observed hσ₁) ω)) =
      μ₂.map (fun ω ↦ (prepared W₂ ω, contRecord (cutObserved E₂.observed hσ₂) ω)) := by
    rw [cut_joint floor₁ W₁ hm₁ P₁, cut_joint floor₂ W₂ hm₂ P₂, hK, hprep]
  have hrec : μ₁.map (contRecord (cutObserved E₁.observed hσ₁)) =
      μ₂.map (contRecord (cutObserved E₂.observed hσ₂)) := by
    rw [cut_record_law floor₁ W₁ hm₁ P₁, cut_record_law floor₂ W₂ hm₂ P₂, hK, hprep]
  refine ⟨hjoint, hrec, ?_, fun a i α H ↦ ?_⟩
  · rw [arrivals_record, arrivals_record,
      ← Measure.map_map recordArrivals_measurable (contRecord_measurable _),
      ← Measure.map_map recordArrivals_measurable (contRecord_measurable _), hrec]
  · have hS : MeasurableSet {ρ : ContRecord A N n V Λ | recordArrival a i α ρ ≤ H} :=
      measurableSet_le (recordArrival_measurable a i α) measurable_const
    rw [arrived_record, arrived_record, ← map_measureReal_apply (contRecord_measurable _) hS,
      ← map_measureReal_apply (contRecord_measurable _) hS, hrec]

end
end MindFormal.A769RestartConsumers
