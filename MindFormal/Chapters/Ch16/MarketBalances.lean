import MindFormal.Chapters.Ch16.MarketStatistics
import MindFormal.Chapters.Ch17.NativeSettledBalance
import MindFormal.Chapters.Ch16.RowCovariance
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

namespace MindFormal.NativeMarketLedger
noncomputable section
open Set MeasureTheory ProbabilityTheory RetainedClock MarketReplay
open scoped NNReal
attribute [local instance] Classical.propDecidable MarketReplay.firstSpace
attribute [local instance] MarketReplay.finiteOptionSpace MarketReplay.finiteOptionSingleton
attribute [local irreducible] MarketReplay.replay MarketReplay.replayFuel
  MarketReplay.budget nextIndex

variable {A Price : Type} {N : A → ℕ}
  [Fintype A] [Nonempty A] [DecidableEq A]
  [MeasurableSpace A] [MeasurableSingletonClass A]
  [Fintype Price] [MeasurableSpace Price] [MeasurableSingletonClass Price]
  {Ω : Type*} [MeasurableSpace Ω]
  {n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]
  {I : (a : A) → EquationInstance (N a) (n a) (T a) (Λ a) J}
  {G : EquationGround Ω J}
  (stream : HomogeneousGroupWorld I G) (deadline minimum : ℝ≥0)
  (hd : 0 < deadline) (hm : 0 < minimum)
  (price : Price → ℝ) (accept : (a : A) → Fin (N a) → Bool)
  (jump : stream.world.Memory → Bilateral.Ledger A → Phase A N Price →
    stream.world.Memory × Bilateral.Ledger A × Plan A Price)
  (hj : ∀ s l p, PlanValid deadline minimum (jump s l p).2.2)
  (hjump : Measurable (fun p : Memory stream.world.Memory A N Price ↦ jump p.1 p.2.1 p.2.2))
  (initialLedger : Ω → Bilateral.Ledger A) (initialPhase : Ω → Phase A N Price)
  (ledger_measurable : @Measurable _ _ (G.filtration 0) inferInstance initialLedger)
  (phase_measurable : @Measurable _ _ (G.filtration 0) inferInstance initialPhase)
  (initial_valid : ∀ ω, PhaseValid deadline minimum (initialPhase ω))
  (read : ValidMemory stream.world.Memory A N Price deadline minimum →
    (a : A) → Fin (N a) → ℝ)
  (read_measurable : Measurable read)
  (read_bound : ∀ a, ∃ U : ℝ, 0 ≤ U ∧ ∀ m, ‖read m a‖ ≤ U)
  (read_positive : ∀ m a, 0 ≤ read m a)
  (read_supported : ∀ m a i, i ∉ (I a).sensed → read m a i = 0)
  (admission : ∀ a, InstanceAdmission (I a))
  (constant : ∀ a, ConstantInstanceNoise (I a)) (complete : CompletedEquationGround G)
  (start : (a : A) → EquationStart G (N a) (n a) (T a) (Λ a))

local notation "W" => market stream deadline minimum hd hm price accept jump hj hjump
  initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
  read_measurable read_bound read_positive read_supported
local notation "P" => HomogeneousGroupWorld.program W admission constant complete start deadline
local notation "menu" => marketMenu deadline minimum hm
  (Prod.snd : CurrentSegmentProgram.State P →
    ValidMemory stream.world.Memory A N Price deadline minimum) measurable_snd

local notation "E" => HomogeneousGroupWorld.group W admission constant complete start
variable (π : Measure ((HomogeneousGroupWorld.program (market stream deadline minimum hd hm
  price accept jump hj hjump
  initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
  read_measurable read_bound read_positive read_supported) admission constant complete start
    deadline)).State) [IsProbabilityMeasure π]
  (invariant : ((market stream deadline minimum hd hm price accept jump hj hjump
  initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
  read_measurable read_bound read_positive read_supported)).completedKernel admission constant
    complete start deadline (marketMenu deadline minimum hm
  (Prod.snd : CurrentSegmentProgram.State (HomogeneousGroupWorld.program (market stream deadline
    minimum hd hm price accept jump hj hjump
  initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
  read_measurable read_bound read_positive read_supported) admission constant complete start
    deadline) →
    ValidMemory stream.world.Memory A N Price deadline minimum) measurable_snd) ∘ₘ π = π)
  (positive : DurationOccupation.mean (π.prod ((HomogeneousGroupWorld.group (market stream
    deadline minimum hd hm price accept jump hj hjump
  initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
  read_measurable read_bound read_positive read_supported) admission constant complete
    start)).freshLaw)
    (((HomogeneousGroupWorld.program (market stream deadline minimum hd hm price accept jump hj
      hjump
  initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
  read_measurable read_bound read_positive read_supported) admission constant complete start
    deadline)).stepDuration (marketMenu deadline minimum hm
  (Prod.snd : CurrentSegmentProgram.State (HomogeneousGroupWorld.program (market stream deadline
    minimum hd hm price accept jump hj hjump
  initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
  read_measurable read_bound read_positive read_supported) admission constant complete start
    deadline) →
    ValidMemory stream.world.Memory A N Price deadline minimum) measurable_snd)) ≠ 0)
local notation "μ" => HomogeneousGroupWorld.completedOccupation W admission constant complete start
  deadline menu π
local notation "push" => HomogeneousGroupWorld.completedPush W admission constant complete start
  deadline menu
local notation "pushRate" => HomogeneousGroupWorld.completedPushRate W admission constant
  complete start
  deadline menu π
local notation "state" => HomogeneousGroupWorld.stateAt W admission constant complete start deadline
include invariant positive

/-- PM1.2 activity: the existing native balance at the constructed market and menu. -/
theorem activity_balance (a : A) (i : Fin (N a))
    (h0 : Integrable (fun p : (P).State × (J ⊕ (W).world.Private → C(ℝ≥0, ℝ)) ↦
      mindActivity (p.1.1 a).1.val i) (π.prod (E).freshLaw))
    (hx : Integrable (fun z ↦ mindActivity (z.1 a).1.val i) μ)
    (hT : Integrable (fun z ↦ (W).currentTarget z a i) μ)
    (hp : Integrable (push a (.inr (.inl i))) (π.prod (E).freshLaw)) :
    (I a).activity.ν * ((∫ z, mindActivity (z.1 a).1.val i ∂μ) -
      ∫ z, (W).currentTarget z a i ∂μ) = pushRate a (.inr (.inl i)) ∧
      0 ≤ pushRate a (.inr (.inl i)) :=
  (W).completed_activity_occupation_balance admission constant complete start deadline menu π
    invariant positive a i h0 hx hT hp

/-- PM1.2 relation: the existing native balance at the constructed market and menu. -/
theorem relation_balance (a : A) (i j : Fin (N a))
    (h0 : Integrable (fun p : (P).State × (J ⊕ (W).world.Private → C(ℝ≥0, ℝ)) ↦
      mindRelation (p.1.1 a).1.val i j) (π.prod (E).freshLaw))
    (hW : Integrable (fun z ↦ (W).weightedRelation z a i j) μ)
    (hC : Integrable (fun z ↦ (W).weightedPresence z a i j) μ)
    (hE : Integrable (fun z ↦ (W).weightedPredictionError z a i j) μ) :
    (∫ z, (W).weightedRelation z a i j ∂μ) =
      (∫ z, (W).weightedPresence z a i j ∂μ) +
        (1 - (I a).β) / (I a).β * (∫ z, (W).weightedPredictionError z a i j ∂μ) :=
  (W).completed_relation_occupation_balance admission constant complete start deadline menu π
    invariant positive a i j h0 hW hC hE

/-- PM1.2 value: the existing native balance at the constructed market and menu. -/
theorem value_balance (a : A) (i : Fin (N a)) (b : Fin (n a)) (t : T a)
    (h0 : Integrable (fun p : (P).State × (J ⊕ (W).world.Private → C(ℝ≥0, ℝ)) ↦
      mindValue (p.1.1 a).1.val i b t) (π.prod (E).freshLaw))
    (hf : Integrable (fun z ↦ (W).currentValueWriter z a i b t) μ) :
    (∫ z, (W).currentValueWriter z a i b t ∂μ) = 0 :=
  (W).completed_value_occupation_balance admission constant complete start deadline menu π
    invariant positive a i b t h0 hf

/-- PM1.2 trace: the existing native trace balance at the market menu. -/
theorem trace_balance
    (a : A) (i : Fin (N a)) (l : Λ a)
    (h0 : Integrable (fun p : (P).State × (J ⊕ stream.world.Private → C(ℝ≥0, ℝ)) ↦
      mindTrace (p.1.1 a).1.val i l) (π.prod (E).freshLaw))
    (hx : Integrable (fun q ↦ mindActivity
      ((state q.1 (Set.projIcc 0 (deadline : ℝ) deadline.coe_nonneg q.2)).1 a).1.val i)
      (DurationOccupation.timeMeasure (π.prod (E).freshLaw)
        ((P).stepDuration menu)))
    (hr : Integrable (fun q ↦ mindTrace
      ((state q.1 (Set.projIcc 0 (deadline : ℝ) deadline.coe_nonneg q.2)).1 a).1.val i l)
      (DurationOccupation.timeMeasure (π.prod (E).freshLaw)
        ((P).stepDuration menu))) :
    (∫ z, mindTrace (z.1 a).1.val i l
      ∂μ) =
    ∫ z, mindActivity (z.1 a).1.val i
      ∂μ :=
  (W).completed_trace_occupation_balance admission constant complete start deadline menu
    π invariant positive a i l h0 hx hr

/-- PM1.2's full relation row has equal mean right side and matrix product.
Only the entry's incoming and writer/product moments are held. -/
theorem relation_row_balance (a : A) (i j : Fin (N a))
    (h0 : Integrable (fun p : (P).State × (J ⊕ stream.world.Private → C(ℝ≥0, ℝ)) ↦
      mindRelation (p.1.1 a).1.val i j) (π.prod (E).freshLaw))
    (hdrow : Integrable (fun z ↦ (W).currentRowD z a i j) μ)
    (hprod : ∀ k, Integrable (fun z ↦
      (W).currentRowH z a i j k * mindRelation (z.1 a).1.val i k) μ) :
    (∫ z, (W).currentRowD z a i j ∂μ) =
      ∑ k, ∫ z, (W).currentRowH z a i j k * mindRelation (z.1 a).1.val i k ∂μ := by
  have hsum := integrable_finsetSum Finset.univ (fun k _ ↦ hprod k)
  have hf : Integrable (fun z ↦ (W).currentDrift z a (.inl (i,j))) μ := by
    simp_rw [HomogeneousGroupWorld.currentDrift_relation_row]
    exact hdrow.sub hsum
  have hp : Integrable (push a (.inl (i,j))) (π.prod (E).freshLaw) := by
    change Integrable (fun _ ↦ (0 : ℝ)) _
    exact integrable_zero _ _ _
  have he := (W).completed_drift_occupation_balance admission constant complete start
    deadline menu π invariant positive a (.inl (i,j)) h0 hf hp
  simp only [HomogeneousGroupWorld.completedPushRate, HomogeneousGroupWorld.completedPush,
    ResidualGroupData.push, mindFloor, Sum.elim_inl, Bool.false_eq_true, ite_false,
    integral_zero, mul_zero, add_zero] at he
  simp_rw [HomogeneousGroupWorld.currentDrift_relation_row] at he
  rw [integral_sub hdrow hsum, integral_finsetSum _ (fun k _ ↦ hprod k)] at he
  exact sub_eq_zero.mp he

/-- PM1.2's second line, componentwise for the complete matrix H and row w.
The covariance is the integral of the centered product, with no
independence, gain factorization or additional second moments assumed. -/
theorem relation_mean_covariance (a : A) (i j : Fin (N a))
    (h0 : Integrable (fun p : (P).State × (J ⊕ stream.world.Private → C(ℝ≥0, ℝ)) ↦
      mindRelation (p.1.1 a).1.val i j) (π.prod (E).freshLaw))
    (hdrow : Integrable (fun z ↦ (W).currentRowD z a i j) μ)
    (hH : ∀ k, Integrable (fun z ↦ (W).currentRowH z a i j k) μ)
    (hw : ∀ k, Integrable (fun z ↦ mindRelation (z.1 a).1.val i k) μ)
    (hprod : ∀ k, Integrable (fun z ↦
      (W).currentRowH z a i j k * mindRelation (z.1 a).1.val i k) μ) :
    (∑ k, (∫ z, (W).currentRowH z a i j k ∂μ) *
      ∫ z, mindRelation (z.1 a).1.val i k ∂μ) =
        (∫ z, (W).currentRowD z a i j ∂μ) -
          ∑ k, ProbabilityTheory.covariance
            (fun z ↦ (W).currentRowH z a i j k)
            (fun z ↦ mindRelation (z.1 a).1.val i k) μ := by
  let : IsProbabilityMeasure μ :=
    (W).completedOccupation_probability admission constant complete start deadline menu π positive
  exact row_mean_covariance μ _ _ _ hH hw hprod
    (relation_row_balance stream deadline minimum hd hm price accept jump hj hjump
      initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
      read_measurable read_bound read_positive read_supported admission constant complete start
      π invariant positive a i j h0 hdrow hprod)


end
end MindFormal.NativeMarketLedger


