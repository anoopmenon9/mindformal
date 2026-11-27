import MindTag
import MindFormal.Run.A630GameLearning.Projection

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630GameLearning
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld A674GeneralNoise A678NativeEncounter MindFormal.A630GameLearning.Sequential Set
open scoped NNReal ENNReal
attribute [local instance] Classical.propDecidable

variable {Ω A J Pending History : Type*} [mΩ : MeasurableSpace Ω]
  [MeasurableSpace Pending] [MeasurableSpace History] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  (D : Interface Ω Pending History)

local notation "Z" => State (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (Pending := Pending) (History := History)
local notation "R" => OfferRecord A N n V Λ (Fin D.depth → OfferCode A N n V Λ Unit)

/-- 19.31.1, SQ17.1; L701. P: any finite population's complete well-posed
native I--V/D4 experiment and declared finite causal interface. H: native
zero activity floor, signed unbounded W/v and measurable cuts. Supplied
steps: none. C: every edge is bound to the same native continuation and the
finite kernel composition is its actual complete accumulated history law.
Physical states, clocks, pulses, receipts and original innovations keep
changing within and between edges; learning is not frozen or reset. -/
@[clause "19.31" 1]
theorem result_19_31_1_L701 (floor : FloorOnly E) :
    (∀ k, NativeBinding E D.pending D.history (D.entry k) (D.exit k) (fun _ ↦ ())
      (D.entryBefore k) (D.deadlineClosed k)) ∧
    ∀ k, law E D k = μ.map (cumulative E D k) :=
  ⟨edge_binding E D floor, law_actual E D⟩

/-- 19.31.2, SQ17.1; L701. P: that full native process and finite causal
game interface. H: only its declared measurable cuts and native floor.
Supplied steps: none. C: the full standard Borel marked sequence code gives
an actual probability kernel and its native output law, with actual records
for every edge. Arbitrary interface decoders may classify invalid/early acts,
deadline absence and infinite waits; the parent law retains them all. The
finite-depth law is computed by conditioning, not supplied as a conclusion. -/
@[clause "19.31" 2]
theorem result_19_31_2_L701 (floor : FloorOnly E) :
    IsMarkovKernel ((instrument E D).kernel E) ∧
    (instrument E D).kernel E ∘ₘ μ.map ((instrument E D).enter E) =
      μ.map ((instrument E D).record E) ∧
    IsProbabilityMeasure (law E D D.depth) ∧
    ∀ k ω, decode E D k (code E D k ω) =
      ((D.entry k ω, D.exit k ω), E.observed.offerRecord (D.entry k) (D.exit k)
        (fun _ ↦ ()) (D.entryBefore k) (D.deadlineClosed k) ω) :=
  ⟨inferInstance, (instrument E D).marginal E floor, inferInstance, chunk_actual E D⟩

/-- 19.31.3, SQ17.1; L701. P: actual visited-node event in the complete
native encounter; the state is its cumulative native history at that cut.
H: positive visit mass and measurable event/read. Supplied steps: none.
C: the visited-node state law is a probability and exactly the normalized
joint visit/state measure. It is neither the start law nor a forced-visit
law. Free-node sampling replaces visited by visited ∩ free in BOTH places. -/
@[clause "19.31" 3]
theorem result_19_31_3_L701 (k : ℕ) {visited : Set Ω} (hv : MeasurableSet visited)
    (pos : 0 < μ.real visited) {S : Set Z} (hS : MeasurableSet S) :
    IsProbabilityMeasure (nodeLaw E D k visited) ∧
      (nodeLaw E D k visited).real S =
        μ.real (visited ∩ cumulative E D k ⁻¹' S) / μ.real visited :=
  node_actual E D k hv pos hS

/-- 19.31.4, SQ17.1; L701. P: each complete received-history cut of the
same native experiment. H: bounded measurable continuation read; explicit
separate null-history conventions on measurable null sets. Supplied steps:
none. C: the computed native continuation has the actual conditional read,
and any declared null version leaves every actual finite sequence law
unchanged. Null values are not inferred from on-path observations; different
preparations must supply their separately specified native experiments. -/
@[clause "19.31" 4]
theorem result_19_31_4_L701 (k : ℕ)
    (f : Chunk (A := A) (N := N) (n := n) (V := V) (Λ := Λ) → ℝ)
    (hf : Measurable f) {C : ℝ} (hb : ∀ r, ‖f r‖ ≤ C)
    (nulls : ℕ → Set Z) (hn : ∀ j, MeasurableSet (nulls j))
    (hz : ∀ j, law E D j (nulls j) = 0) (off : ℕ → Kernel Z Z) (m : ℕ) :
    (μ[fun ω ↦ f (decode E D k (code E D k ω)) |
      MeasurableSpace.comap (cumulative E D k) inferInstance] =ᵐ[μ]
      fun ω ↦ ∫ r, f r ∂recordKernel μ (cumulative E D k) (code E D k) (decode E D k)
        (cumulative E D k ω)) ∧
    iteratedHistoryLaw (μ.map (cumulative E D 0))
      (fun j ↦ Kernel.piecewise (hn j) (off j) (edge E D j)) m = μ.map (cumulative E D m) :=
  ⟨continuation E D k f hf hb, null_conventions E D nulls hn hz off m⟩

/-- 19.31.5, SQ17.1; L701. P: the computed full native marked sequence
kernel and any invariant encounter-start law (the quotient itself is valid
for every start law). H: positive free mass. Supplied steps: none. C: its
free-sequence distribution is a probability with mass pi(G_D)/pi(w).
Every failure mark and dependence remains in the underlying encounter;
neither existence of an invariant law nor ergodicity is asserted. -/
@[clause "19.31" 5]
theorem result_19_31_5_L701
    (π : Measure (Instrument.Entering (A := A) (N := N) (n := n) (V := V) (Λ := Λ)
      (Pending := Pending) (History := History))) [IsProbabilityMeasure π]
    (free event : Set R) (hf : MeasurableSet free) (he : MeasurableSet event)
    (positive : 0 < ((instrument E D).kernel E ∘ₘ π).real free) :
    IsProbabilityMeasure ((instrument E D).freeLaw E π free) ∧
      ((instrument E D).freeLaw E π free).real event =
        (∫ z, ((instrument E D).kernel E z).real (free ∩ event) ∂π) /
          (∫ z, ((instrument E D).kernel E z).real free ∂π) :=
  (instrument E D).free_ratio E π free event hf he positive

omit D in
/-- 19.31.6, SQ17.1; L701. P: full actual native paths with retained
clocks, pulses, calendar, pending deliveries and predictive information.
H: measurable encounter duration, positive finite mean, and printed signed
read moment. Supplied steps: none. C: calendar occupation is a probability
and its read is the expected within-encounter time integral divided by mean
duration. There is no fixed-duration bound, encounter-count substitution or
automatic stationary-existence assertion. -/
@[clause "19.31" 6]
theorem result_19_31_6_L701 {S : Type*} [MeasurableSpace S]
    (τ : Ω → ℝ≥0) (hτ : Measurable τ) (retained : Ω × ℝ → S) (hr : Measurable retained)
    (positive : DurationOccupation.mean μ τ ≠ 0) (finite : DurationOccupation.mean μ τ ≠ ∞)
    (f : (((a : A) → MindState (Fin (N a)) (n a) (V a) (Λ a)) × S) → ℝ)
    (hf : Measurable f) (hi : Integrable (fun p ↦ f (occupationState E retained p))
      (DurationOccupation.timeMeasure μ τ)) :
    IsProbabilityMeasure (nativeOccupation E τ retained) ∧
    (∫ z, f z ∂nativeOccupation E τ retained) =
      (DurationOccupation.mean μ τ).toReal⁻¹ * ∫ ω, ∫ t in Ico 0 (τ ω : ℝ),
        f ((fun a ↦ E.observed.path a t.toNNReal ω), retained (ω, t)) ∂volume ∂μ :=
  ⟨DurationOccupation.occupation_probability μ hτ (measurable_occupationState E hr)
    positive finite, native_occupation_integral E τ hτ retained hr f hf hi⟩

/-- 19.31.7, SQ17.1; L701. P: actual successive full marked native
encounters. H: the additional ergodicity of their path shift, measurable
free/event reads and positive free mass. Supplied steps: none. C: almost
sure empirical free sequence frequencies converge to the stationary ensemble
quotient. A nonergodic mixture is not claimed to have this fixed limit. -/
@[clause "19.31" 7]
theorem result_19_31_7_L701 {next : Ω → Ω} (hnext : Ergodic next μ)
    (free event : Set R) (hf : MeasurableSet free) (he : MeasurableSet event)
    (pos : 0 < μ.real ((instrument E D).record E ⁻¹' free)) :
    ∀ᵐ ω ∂μ, Filter.Tendsto (fun n ↦
      birkhoffAverage ℝ next ((((instrument E D).record E ⁻¹' free) ∩
        ((instrument E D).record E ⁻¹' event)).indicator (fun _ ↦ (1 : ℝ))) n ω /
      birkhoffAverage ℝ next (((instrument E D).record E ⁻¹' free).indicator
        (fun _ ↦ (1 : ℝ))) n ω) Filter.atTop (nhds
        (μ.real ((instrument E D).record E ⁻¹' (free ∩ event)) /
          μ.real ((instrument E D).record E ⁻¹' free))) :=
  marked_empirical E D hnext free event hf he pos

/-- 19.31.18, SQ17.1; L701. P: the complete sequence instrument under
one move per player and no informative returned input before all simultaneous
choices finish. H: the same native experiment, actual free read and physical
floor. Supplied steps: none. C: removing intermediate-label codes gives
exactly the native single-encounter free instrument of 19.13, including its
joint action, duration, failure and physical-state reads. In fact the full
record projection identity holds without the one-shot specialization;
no independence or counterfactual restart is inserted. -/
@[clause "19.31" 18]
theorem result_19_31_18_L701 (floor : FloorOnly E)
    (free : Set (OfferRecord A N n V Λ Unit)) (hf : MeasurableSet free) :
    ((instrument E D).freeLaw E (μ.map ((instrument E D).enter E)) (strip ⁻¹' free)).map strip =
      (simultaneous D).freeLaw E (μ.map ((simultaneous D).enter E)) free :=
  simultaneous_projection E D floor free hf

end
end MindFormal.A630GameLearning
