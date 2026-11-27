import MindFormal.Chapters.Ch16.ApprovalBounds
import MindFormal.Chapters.Ch16.BothClues
import MindFormal.Chapters.Ch16.CalibratedQueries
import MindFormal.Chapters.Ch16.DispositionSales
import MindFormal.Chapters.Ch16.EndpointWelfare
import MindFormal.Chapters.Ch16.LearnedTests
import MindFormal.Chapters.Ch16.LotteryAccounts
import MindFormal.Chapters.Ch16.NineRoundBets
import MindFormal.Chapters.Ch16.PairedValueBounds
import MindFormal.Chapters.Ch16.RecordLearning
import MindFormal.Chapters.Ch07.CoupledRecall
import MindFormal.Chapters.Ch15.Directions
import MindFormal.Chapters.Ch16.MarketBalances
import MindFormal.Chapters.Ch16.MarketStatistics
import MindFormal.Chapters.Ch16.NativeMarketLedger
import MindFormal.Run.EncounterKernel
import MindFormal.Tools.ConditionalMassResponse
import MindFormal.Tools.InvariantDerivative
import MindTag
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Chapter 16: L32 statements and readings, applying existing proofs unchanged.
Entry-only tags keep their exact narrower scope; clause tags await the reader. -/
namespace MindFormal
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
attribute [local instance] Classical.propDecidable
attribute [local instance] MarketReplay.firstSpace MarketReplay.finiteOptionSpace MarketReplay.finiteOptionSingleton
universe u_1 u_2 u_3 u_4 u_5 u_6 u_7 u_8 u_9 u_10 u_11 u_12 u_13 u_14 u_15 u_16

/-- 18.11; ORDER L32. P: the finite heterogeneous equation architecture, completed Brownian ground,
starts, admissions and ConstantInstanceNoise loadings, the specified HomogeneousGroupWorld with
causal memory/input program and its restricted cut-valid composition law, and the declared
native completion menu. All physical coordinates, live pulses, both clocks and world memory
remain. This is entry-only at constant loading, narrower than every admitted mind. It states
this world class exactly; equivalence with all GN6 well-posed causal couplings with sufficient
retained state is not proved here. The completed ledger equals physical settlement followed by
the declared jump; actual fresh encounters return fresh; and the constructed paid-price mark
equals the actual own-run read. The market parameters are P: positive deadline/minimum,
represented grid, taught accept labels, measurable bounded nonnegative sensed input read, stream
memory, valid measurable step-end jump and valid initial ledger/phase measurable at G.filtration
0. E: hf gives the fresh entering encounter domain for the ledger and fresh-return conjuncts.
The paid-mark identity needs no fresh-state premise. Sampling time tau is arbitrary. No
independent pair of acceptance coins is assumed. U: none at this restricted scope. Named
parameters and hypotheses: `A`, `Price`, `N`, `_inst`, `_inst_1`, `_inst_2`, `_inst_3`,
`_inst_4`, `_inst_5`, `_inst_6`, `_inst_7`, `Ω`, `_inst_8`, `n`, `T`, `Λ`, `_inst_9`,
`_inst_10`, `J`, `_inst_11`, `I`, `G`, `stream`, `deadline`, `minimum`, `hd`, `hm`, `price`,
`accept`, `jump`, `hj`, `hjump`, `initialLedger`, `initialPhase`, `ledger_measurable`,
`phase_measurable`, `initial_valid`, `read`, `read_measurable`, `read_bound`, `read_positive`,
`read_supported`, `admission`, `constant`, `complete`, `start`, `p`, `_hf`, `τ`. Existing
source: NativeMarketLedger.completed_ledger, NativeMarketLedger.actual_fresh,
NativeMarketLedger.paidPriceMark_actual. -/
@[clause "18.11"]
theorem result_18_11_paid_mark_actual :
    (∀ {A Price : Type} {N : A → ℕ} [_inst : Fintype A]
      [_inst_1 : Nonempty A] [_inst_2 : DecidableEq A] [_inst_3 : MeasurableSpace A] [_inst_4 : MeasurableSingletonClass A]
      [_inst_5 : Fintype Price] [_inst_6 : MeasurableSpace Price] [_inst_7 : MeasurableSingletonClass Price] {Ω : Type u_1}
      [_inst_8 : MeasurableSpace Ω] {n : A → ℕ} {T : A → Type u_2} {Λ : A → Type u_3} [_inst_9 : (a : A) → Fintype (T a)]
      [_inst_10 : (a : A) → Fintype (Λ a)] {J : Type u_4} [_inst_11 : Fintype J]
      {I : (a : A) → MindFormal.EquationInstance (N a) (n a) (T a) (Λ a) J} {G : MindFormal.EquationGround Ω J}
      (stream : MindFormal.HomogeneousGroupWorld I G) (deadline minimum : NNReal) (hd : OfNat.ofNat 0 < deadline)
      (hm : OfNat.ofNat 0 < minimum) (price : Price → ℝ) (accept : (a : A) → Fin (N a) → Bool)
      (jump :
        stream.world.Memory →
          MindFormal.Bilateral.Ledger A →
            MindFormal.MarketReplay.Phase A N Price →
              stream.world.Memory × MindFormal.Bilateral.Ledger A × MindFormal.MarketReplay.Plan A Price)
      (hj :
        ∀ (s : stream.world.Memory) (l : MindFormal.Bilateral.Ledger A) (p : MindFormal.MarketReplay.Phase A N Price),
          MindFormal.MarketReplay.PlanValid deadline minimum (jump s l p).2.2)
      (hjump : Measurable fun (p : MindFormal.MarketReplay.Memory stream.world.Memory A N Price) => jump p.1 p.2.1 p.2.2)
      (initialLedger : Ω → MindFormal.Bilateral.Ledger A) (initialPhase : Ω → MindFormal.MarketReplay.Phase A N Price)
      (ledger_measurable : @Measurable _ _ (G.filtration 0) inferInstance initialLedger) (phase_measurable : @Measurable _ _ (G.filtration 0) inferInstance initialPhase)
      (initial_valid : ∀ (ω : Ω), MindFormal.MarketReplay.PhaseValid deadline minimum (initialPhase ω))
      (read : MindFormal.MarketReplay.ValidMemory stream.world.Memory A N Price deadline minimum → (a : A) → Fin (N a) → ℝ)
      (read_measurable : Measurable read)
      (read_bound :
        ∀ (a : A),
          ∃ (U : ℝ),
            OfNat.ofNat 0 ≤ U ∧
              ∀ (m : MindFormal.MarketReplay.ValidMemory stream.world.Memory A N Price deadline minimum), ‖read m a‖ ≤ U)
      (read_positive :
        ∀ (m : MindFormal.MarketReplay.ValidMemory stream.world.Memory A N Price deadline minimum) (a : A),
          OfNat.ofNat 0 ≤ read m a)
      (read_supported :
        ∀ (m : MindFormal.MarketReplay.ValidMemory stream.world.Memory A N Price deadline minimum) (a : A),
          ∀ i ∉ (I a).sensed, read m a i = OfNat.ofNat 0)
      (admission : ∀ (a : A), MindFormal.InstanceAdmission (I a))
      (constant : (a : A) → MindFormal.ConstantInstanceNoise (I a)) (complete : MindFormal.CompletedEquationGround G)
      (start : (a : A) → MindFormal.EquationStart G (N a) (n a) (T a) (Λ a))
      (p :
        ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger initialPhase
                  ledger_measurable phase_measurable initial_valid read read_measurable read_bound read_positive
                  read_supported).program
              admission constant complete start deadline).State ×
          (J ⊕ stream.world.Private → C(NNReal, ℝ)))
      (_hf : MindFormal.MarketReplay.IsEncounterMemory p.1.2),
      ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger initialPhase
                      ledger_measurable phase_measurable initial_valid read read_measurable read_bound read_positive
                      read_supported).completedUpdate
                  admission constant complete start deadline
                  (MindFormal.MarketReplay.marketMenu deadline minimum hm Prod.snd measurable_snd) p).2.val.2.1 =
        (MindFormal.MarketReplay.nextMemory stream deadline price accept jump p.1.2.val p.2 fun (a : A) =>
              ((((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                              initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                              read_positive read_supported).program
                          admission constant complete start deadline).residual
                      p).history
                  (a, Bool.false)).val).2.1) ∧
    (∀ {A Price : Type} {N : A → ℕ} [_inst : Fintype A] [_inst_1 : Nonempty A]
      [_inst_2 : DecidableEq A] [_inst_3 : MeasurableSpace A] [_inst_4 : MeasurableSingletonClass A] [_inst_5 : Fintype Price]
      [_inst_6 : MeasurableSpace Price] [_inst_7 : MeasurableSingletonClass Price] {Ω : Type u_1} [_inst_8 : MeasurableSpace Ω]
      {n : A → ℕ} {T : A → Type u_2} {Λ : A → Type u_3} [_inst_9 : (a : A) → Fintype (T a)]
      [_inst_10 : (a : A) → Fintype (Λ a)] {J : Type u_4} [_inst_11 : Fintype J]
      {I : (a : A) → MindFormal.EquationInstance (N a) (n a) (T a) (Λ a) J} {G : MindFormal.EquationGround Ω J}
      (stream : MindFormal.HomogeneousGroupWorld I G) (deadline minimum : NNReal) (hd : OfNat.ofNat 0 < deadline)
      (hm : OfNat.ofNat 0 < minimum) (price : Price → ℝ) (accept : (a : A) → Fin (N a) → Bool)
      (jump :
        stream.world.Memory →
          MindFormal.Bilateral.Ledger A →
            MindFormal.MarketReplay.Phase A N Price →
              stream.world.Memory × MindFormal.Bilateral.Ledger A × MindFormal.MarketReplay.Plan A Price)
      (hj :
        ∀ (s : stream.world.Memory) (l : MindFormal.Bilateral.Ledger A) (p : MindFormal.MarketReplay.Phase A N Price),
          MindFormal.MarketReplay.PlanValid deadline minimum (jump s l p).2.2)
      (hjump : Measurable fun (p : MindFormal.MarketReplay.Memory stream.world.Memory A N Price) => jump p.1 p.2.1 p.2.2)
      (initialLedger : Ω → MindFormal.Bilateral.Ledger A) (initialPhase : Ω → MindFormal.MarketReplay.Phase A N Price)
      (ledger_measurable : @Measurable _ _ (G.filtration 0) inferInstance initialLedger) (phase_measurable : @Measurable _ _ (G.filtration 0) inferInstance initialPhase)
      (initial_valid : ∀ (ω : Ω), MindFormal.MarketReplay.PhaseValid deadline minimum (initialPhase ω))
      (read : MindFormal.MarketReplay.ValidMemory stream.world.Memory A N Price deadline minimum → (a : A) → Fin (N a) → ℝ)
      (read_measurable : Measurable read)
      (read_bound :
        ∀ (a : A),
          ∃ (U : ℝ),
            OfNat.ofNat 0 ≤ U ∧
              ∀ (m : MindFormal.MarketReplay.ValidMemory stream.world.Memory A N Price deadline minimum), ‖read m a‖ ≤ U)
      (read_positive :
        ∀ (m : MindFormal.MarketReplay.ValidMemory stream.world.Memory A N Price deadline minimum) (a : A),
          OfNat.ofNat 0 ≤ read m a)
      (read_supported :
        ∀ (m : MindFormal.MarketReplay.ValidMemory stream.world.Memory A N Price deadline minimum) (a : A),
          ∀ i ∉ (I a).sensed, read m a i = OfNat.ofNat 0)
      (admission : ∀ (a : A), MindFormal.InstanceAdmission (I a))
      (constant : (a : A) → MindFormal.ConstantInstanceNoise (I a)) (complete : MindFormal.CompletedEquationGround G)
      (start : (a : A) → MindFormal.EquationStart G (N a) (n a) (T a) (Λ a)) (τ : Ω → NNReal)
      (_hf :
        ∀ᵐ (ω : Ω) ∂G.μ,
          MindFormal.MarketReplay.IsEncounterMemory
            ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                    initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                    read_positive read_supported).currentState
                admission constant complete start τ ω).2),
      ∀ᵐ (ω : Ω) ∂G.μ,
        MindFormal.MarketReplay.IsEncounterMemory
          ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                  initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                  read_positive read_supported).currentState
              admission constant complete start
              ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                    initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                    read_positive read_supported).completionTime
                admission constant complete start τ deadline
                (MindFormal.MarketReplay.marketMenu deadline minimum hm Prod.snd measurable_snd))
              ω).2) ∧
    (∀ {A Price : Type} {N : A → ℕ} [_inst : Fintype A]
      [_inst_1 : Nonempty A] [_inst_2 : DecidableEq A] [_inst_3 : MeasurableSpace A] [_inst_4 : MeasurableSingletonClass A]
      [_inst_5 : Fintype Price] [_inst_6 : MeasurableSpace Price] [_inst_7 : MeasurableSingletonClass Price] {Ω : Type u_1}
      [_inst_8 : MeasurableSpace Ω] {n : A → ℕ} {T : A → Type u_2} {Λ : A → Type u_3} [_inst_9 : (a : A) → Fintype (T a)]
      [_inst_10 : (a : A) → Fintype (Λ a)] {J : Type u_4} [_inst_11 : Fintype J]
      {I : (a : A) → MindFormal.EquationInstance (N a) (n a) (T a) (Λ a) J} {G : MindFormal.EquationGround Ω J}
      (stream : MindFormal.HomogeneousGroupWorld I G) (deadline minimum : NNReal) (hd : OfNat.ofNat 0 < deadline)
      (hm : OfNat.ofNat 0 < minimum) (price : Price → ℝ) (accept : (a : A) → Fin (N a) → Bool)
      (jump :
        stream.world.Memory →
          MindFormal.Bilateral.Ledger A →
            MindFormal.MarketReplay.Phase A N Price →
              stream.world.Memory × MindFormal.Bilateral.Ledger A × MindFormal.MarketReplay.Plan A Price)
      (hj :
        ∀ (s : stream.world.Memory) (l : MindFormal.Bilateral.Ledger A) (p : MindFormal.MarketReplay.Phase A N Price),
          MindFormal.MarketReplay.PlanValid deadline minimum (jump s l p).2.2)
      (hjump : Measurable fun (p : MindFormal.MarketReplay.Memory stream.world.Memory A N Price) => jump p.1 p.2.1 p.2.2)
      (initialLedger : Ω → MindFormal.Bilateral.Ledger A) (initialPhase : Ω → MindFormal.MarketReplay.Phase A N Price)
      (ledger_measurable : @Measurable _ _ (G.filtration 0) inferInstance initialLedger) (phase_measurable : @Measurable _ _ (G.filtration 0) inferInstance initialPhase)
      (initial_valid : ∀ (ω : Ω), MindFormal.MarketReplay.PhaseValid deadline minimum (initialPhase ω))
      (read : MindFormal.MarketReplay.ValidMemory stream.world.Memory A N Price deadline minimum → (a : A) → Fin (N a) → ℝ)
      (read_measurable : Measurable read)
      (read_bound :
        ∀ (a : A),
          ∃ (U : ℝ),
            OfNat.ofNat 0 ≤ U ∧
              ∀ (m : MindFormal.MarketReplay.ValidMemory stream.world.Memory A N Price deadline minimum), ‖read m a‖ ≤ U)
      (read_positive :
        ∀ (m : MindFormal.MarketReplay.ValidMemory stream.world.Memory A N Price deadline minimum) (a : A),
          OfNat.ofNat 0 ≤ read m a)
      (read_supported :
        ∀ (m : MindFormal.MarketReplay.ValidMemory stream.world.Memory A N Price deadline minimum) (a : A),
          ∀ i ∉ (I a).sensed, read m a i = OfNat.ofNat 0)
      (admission : ∀ (a : A), MindFormal.InstanceAdmission (I a))
      (constant : (a : A) → MindFormal.ConstantInstanceNoise (I a)) (complete : MindFormal.CompletedEquationGround G)
      (start : (a : A) → MindFormal.EquationStart G (N a) (n a) (T a) (Λ a)) (τ : Ω → NNReal),
      (fun (ω : Ω) =>
          MindFormal.NativeMarketLedger.paidPriceMark stream deadline minimum hd hm price accept jump hj hjump initialLedger
            initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound read_positive
            read_supported admission constant complete start
            ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                  initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                  read_positive read_supported).actualCompletedRecord
              admission constant complete start τ deadline
              (MindFormal.MarketReplay.marketMenu deadline minimum hm Prod.snd measurable_snd) ω)) =ᵐ[G.μ]
        fun (ω : Ω) =>
        MindFormal.NativeMarketLedger.paidPriceMark stream deadline minimum hd hm price accept jump hj hjump initialLedger
          initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound read_positive
          read_supported admission constant complete start
          ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound read_positive
                read_supported).completedRecord
            admission constant complete start deadline
            (MindFormal.MarketReplay.marketMenu deadline minimum hm Prod.snd measurable_snd)
            ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                    initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                    read_positive read_supported).currentState
                admission constant complete start τ ω,
              MindFormal.BrownianFiltration.continuousFuture (Sum.elim G.brownian stream.world.privateSource) τ ω))) :=
  ⟨@MindFormal.NativeMarketLedger.completed_ledger, @MindFormal.NativeMarketLedger.actual_fresh, @MindFormal.NativeMarketLedger.paidPriceMark_actual⟩

/-- 18.11; ORDER L32. P: the finite heterogeneous equation architecture, completed Brownian ground,
starts, admissions and ConstantInstanceNoise loadings, the specified HomogeneousGroupWorld with
causal memory/input program and its restricted cut-valid composition law, and the declared
native completion menu. All physical coordinates, live pulses, both clocks and world memory
remain. This is entry-only at constant loading, narrower than every admitted mind. It states
this world class exactly; equivalence with all GN6 well-posed causal couplings with sufficient
retained state is not proved here. The actual constructed market's conditional price at each p
equals its integrated paid-price row divided by total accepted row. P: the market primitive data
just listed, entering probability pi and price p; the identity needs no invariant premise or
unused positive denominator. The entry applies it on its invariant fresh component with positive
accepted mass. U: none at this restricted scope. Named parameters and hypotheses: `A`, `Price`,
`N`, `_inst`, `_inst_1`, `_inst_2`, `_inst_3`, `_inst_4`, `_inst_5`, `_inst_6`, `_inst_7`, `Ω`,
`_inst_8`, `n`, `T`, `Λ`, `_inst_9`, `_inst_10`, `J`, `_inst_11`, `I`, `G`, `stream`,
`deadline`, `minimum`, `hd`, `hm`, `price`, `accept`, `jump`, `hj`, `hjump`, `initialLedger`,
`initialPhase`, `ledger_measurable`, `phase_measurable`, `initial_valid`, `read`,
`read_measurable`, `read_bound`, `read_positive`, `read_supported`, `admission`, `constant`,
`complete`, `start`, `_inst_12`, `π`, `_inst_13`, `p`. Existing source:
NativeMarketLedger.acceptedPrice_eq_ratio. -/
@[clause "18.11"]
theorem result_18_11_accepted_price
    {A Price : Type} {N : A → ℕ} [_inst : Fintype A]
      [_inst_1 : Nonempty A] [_inst_2 : DecidableEq A] [_inst_3 : MeasurableSpace A] [_inst_4 : MeasurableSingletonClass A]
      [_inst_5 : Fintype Price] [_inst_6 : MeasurableSpace Price] [_inst_7 : MeasurableSingletonClass Price] {Ω : Type u_1}
      [_inst_8 : MeasurableSpace Ω] {n : A → ℕ} {T : A → Type u_2} {Λ : A → Type u_3} [_inst_9 : (a : A) → Fintype (T a)]
      [_inst_10 : (a : A) → Fintype (Λ a)] {J : Type u_4} [_inst_11 : Fintype J]
      {I : (a : A) → MindFormal.EquationInstance (N a) (n a) (T a) (Λ a) J} {G : MindFormal.EquationGround Ω J}
      (stream : MindFormal.HomogeneousGroupWorld I G) (deadline minimum : NNReal) (hd : OfNat.ofNat 0 < deadline)
      (hm : OfNat.ofNat 0 < minimum) (price : Price → ℝ) (accept : (a : A) → Fin (N a) → Bool)
      (jump :
        stream.world.Memory →
          MindFormal.Bilateral.Ledger A →
            MindFormal.MarketReplay.Phase A N Price →
              stream.world.Memory × MindFormal.Bilateral.Ledger A × MindFormal.MarketReplay.Plan A Price)
      (hj :
        ∀ (s : stream.world.Memory) (l : MindFormal.Bilateral.Ledger A) (p : MindFormal.MarketReplay.Phase A N Price),
          MindFormal.MarketReplay.PlanValid deadline minimum (jump s l p).2.2)
      (hjump : Measurable fun (p : MindFormal.MarketReplay.Memory stream.world.Memory A N Price) => jump p.1 p.2.1 p.2.2)
      (initialLedger : Ω → MindFormal.Bilateral.Ledger A) (initialPhase : Ω → MindFormal.MarketReplay.Phase A N Price)
      (ledger_measurable : @Measurable _ _ (G.filtration 0) inferInstance initialLedger) (phase_measurable : @Measurable _ _ (G.filtration 0) inferInstance initialPhase)
      (initial_valid : ∀ (ω : Ω), MindFormal.MarketReplay.PhaseValid deadline minimum (initialPhase ω))
      (read : MindFormal.MarketReplay.ValidMemory stream.world.Memory A N Price deadline minimum → (a : A) → Fin (N a) → ℝ)
      (read_measurable : Measurable read)
      (read_bound :
        ∀ (a : A),
          ∃ (U : ℝ),
            OfNat.ofNat 0 ≤ U ∧
              ∀ (m : MindFormal.MarketReplay.ValidMemory stream.world.Memory A N Price deadline minimum), ‖read m a‖ ≤ U)
      (read_positive :
        ∀ (m : MindFormal.MarketReplay.ValidMemory stream.world.Memory A N Price deadline minimum) (a : A),
          OfNat.ofNat 0 ≤ read m a)
      (read_supported :
        ∀ (m : MindFormal.MarketReplay.ValidMemory stream.world.Memory A N Price deadline minimum) (a : A),
          ∀ i ∉ (I a).sensed, read m a i = OfNat.ofNat 0)
      (admission : ∀ (a : A), MindFormal.InstanceAdmission (I a))
      (constant : (a : A) → MindFormal.ConstantInstanceNoise (I a)) (complete : MindFormal.CompletedEquationGround G)
      (start : (a : A) → MindFormal.EquationStart G (N a) (n a) (T a) (Λ a)) [_inst_12 : DecidableEq Price]
      (π :
        MeasureTheory.Measure
          ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                  initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                  read_positive read_supported).program
              admission constant complete start deadline).State)
      [_inst_13 : MeasureTheory.IsProbabilityMeasure π] (p : Price) :
    MindFormal.NativeMarketLedger.acceptedPrice stream deadline minimum hd hm price accept jump hj hjump initialLedger
          initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound read_positive
          read_supported admission constant complete start π p =
        (∫ (x :
            ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                    initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                    read_positive read_supported).program
                admission constant complete start deadline).State),
            MindFormal.NativeMarketLedger.priceRow stream deadline minimum hd hm price accept jump hj hjump initialLedger
              initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound read_positive
              read_supported admission constant complete start p x ∂π) /
          ∑ q : Price,
            ∫ (x :
              ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                      initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                      read_positive read_supported).program
                  admission constant complete start deadline).State),
              MindFormal.NativeMarketLedger.priceRow stream deadline minimum hd hm price accept jump hj hjump initialLedger
                initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound read_positive
                read_supported admission constant complete start q x ∂π :=
  @MindFormal.NativeMarketLedger.acceptedPrice_eq_ratio A Price N _inst _inst_1 _inst_2 _inst_3 _inst_4 _inst_5 _inst_6 _inst_7 Ω _inst_8 n T Λ _inst_9 _inst_10 J _inst_11 I G stream deadline minimum hd hm price accept jump hj hjump initialLedger initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound read_positive read_supported admission constant complete start _inst_12 π _inst_13 p

/-- 18.11; ORDER L32. P: the finite heterogeneous equation architecture, completed Brownian ground,
starts, admissions and ConstantInstanceNoise loadings, the specified HomogeneousGroupWorld with
causal memory/input program and its restricted cut-valid composition law, and the declared
native completion menu. All physical coordinates, live pulses, both clocks and world memory
remain. This is entry-only at constant loading, narrower than every admitted mind. It states
this world class exactly; equivalence with all GN6 well-posed causal couplings with sufficient
retained state is not proved here. Conclusion: nu times occupation activity-minus-target is the
nonnegative actual push rate. P: all declared market primitives and coordinate indices. E:
invariant entering probability, nonzero mean duration and the exact incoming-coordinate,
occupation-writer and actual-push moments required by this line; covariance also keeps the H and
w first/product moments. These are the entry's stationary holds, ordinary hypotheses. Finiteness
of mean duration is derived from the deadline. No stopped-driver centering, independence or
stationary-law existence is supplied. U: none at this restricted scope. Named parameters and
hypotheses: `A`, `Price`, `N`, `_inst`, `_inst_1`, `_inst_2`, `_inst_3`, `_inst_4`, `_inst_5`,
`_inst_6`, `_inst_7`, `Ω`, `_inst_8`, `n`, `T`, `Λ`, `_inst_9`, `_inst_10`, `J`, `_inst_11`,
`I`, `G`, `stream`, `deadline`, `minimum`, `hd`, `hm`, `price`, `accept`, `jump`, `hj`, `hjump`,
`initialLedger`, `initialPhase`, `ledger_measurable`, `phase_measurable`, `initial_valid`,
`read`, `read_measurable`, `read_bound`, `read_positive`, `read_supported`, `admission`,
`constant`, `complete`, `start`, `π`, `_inst_extra_45`, `invariant`, `positive`, `a`, `i`, `h0`,
`hx`, `hT`, `hp`. Existing source: NativeMarketLedger.activity_balance. -/
@[clause "18.11"]
theorem result_18_11_activity_balance
    {A Price : Type} {N : A → ℕ} [_inst : Fintype A]
      [_inst_1 : Nonempty A] [_inst_2 : DecidableEq A] [_inst_3 : MeasurableSpace A] [_inst_4 : MeasurableSingletonClass A]
      [_inst_5 : Fintype Price] [_inst_6 : MeasurableSpace Price] [_inst_7 : MeasurableSingletonClass Price] {Ω : Type u_1}
      [_inst_8 : MeasurableSpace Ω] {n : A → ℕ} {T : A → Type u_2} {Λ : A → Type u_3} [_inst_9 : (a : A) → Fintype (T a)]
      [_inst_10 : (a : A) → Fintype (Λ a)] {J : Type u_4} [_inst_11 : Fintype J]
      {I : (a : A) → MindFormal.EquationInstance (N a) (n a) (T a) (Λ a) J} {G : MindFormal.EquationGround Ω J}
      (stream : MindFormal.HomogeneousGroupWorld I G) (deadline minimum : NNReal) (hd : OfNat.ofNat 0 < deadline)
      (hm : OfNat.ofNat 0 < minimum) (price : Price → ℝ) (accept : (a : A) → Fin (N a) → Bool)
      (jump :
        stream.world.Memory →
          MindFormal.Bilateral.Ledger A →
            MindFormal.MarketReplay.Phase A N Price →
              stream.world.Memory × MindFormal.Bilateral.Ledger A × MindFormal.MarketReplay.Plan A Price)
      (hj :
        ∀ (s : stream.world.Memory) (l : MindFormal.Bilateral.Ledger A) (p : MindFormal.MarketReplay.Phase A N Price),
          MindFormal.MarketReplay.PlanValid deadline minimum (jump s l p).2.2)
      (hjump : Measurable fun (p : MindFormal.MarketReplay.Memory stream.world.Memory A N Price) => jump p.1 p.2.1 p.2.2)
      (initialLedger : Ω → MindFormal.Bilateral.Ledger A) (initialPhase : Ω → MindFormal.MarketReplay.Phase A N Price)
      (ledger_measurable : @Measurable _ _ (G.filtration 0) inferInstance initialLedger) (phase_measurable : @Measurable _ _ (G.filtration 0) inferInstance initialPhase)
      (initial_valid : ∀ (ω : Ω), MindFormal.MarketReplay.PhaseValid deadline minimum (initialPhase ω))
      (read : MindFormal.MarketReplay.ValidMemory stream.world.Memory A N Price deadline minimum → (a : A) → Fin (N a) → ℝ)
      (read_measurable : Measurable read)
      (read_bound :
        ∀ (a : A),
          ∃ (U : ℝ),
            OfNat.ofNat 0 ≤ U ∧
              ∀ (m : MindFormal.MarketReplay.ValidMemory stream.world.Memory A N Price deadline minimum), ‖read m a‖ ≤ U)
      (read_positive :
        ∀ (m : MindFormal.MarketReplay.ValidMemory stream.world.Memory A N Price deadline minimum) (a : A),
          OfNat.ofNat 0 ≤ read m a)
      (read_supported :
        ∀ (m : MindFormal.MarketReplay.ValidMemory stream.world.Memory A N Price deadline minimum) (a : A),
          ∀ i ∉ (I a).sensed, read m a i = OfNat.ofNat 0)
      (admission : ∀ (a : A), MindFormal.InstanceAdmission (I a))
      (constant : (a : A) → MindFormal.ConstantInstanceNoise (I a)) (complete : MindFormal.CompletedEquationGround G)
      (start : (a : A) → MindFormal.EquationStart G (N a) (n a) (T a) (Λ a))
      (π :
        MeasureTheory.Measure
          ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                  initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                  read_positive read_supported).program
              admission constant complete start deadline).State)
      [_inst_extra_45 : MeasureTheory.IsProbabilityMeasure π]
      (invariant :
        π.bind
            (DFunLike.coe
              ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                    initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                    read_positive read_supported).completedKernel
                admission constant complete start deadline
                (MindFormal.MarketReplay.marketMenu deadline minimum hm Prod.snd measurable_snd))) =
          π)
      (positive :
        MindFormal.DurationOccupation.mean
            (π.prod
              ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                      initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                      read_positive read_supported).group
                  admission constant complete start).freshLaw)
            (((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                      initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                      read_positive read_supported).program
                  admission constant complete start deadline).stepDuration
              (MindFormal.MarketReplay.marketMenu deadline minimum hm Prod.snd measurable_snd)) ≠
          OfNat.ofNat 0)
      (a : A) (i : Fin (N a))
      (h0 :
        MeasureTheory.Integrable
          (fun
              (p :
                ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                          initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                          read_positive read_supported).program
                      admission constant complete start deadline).State ×
                  (J ⊕
                      (MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                            initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                            read_positive read_supported).world.Private →
                    C(NNReal, ℝ))) =>
            MindFormal.mindActivity (p.1.1 a).1.val i)
          (π.prod
            ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                    initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                    read_positive read_supported).group
                admission constant complete start).freshLaw))
      (hx :
        MeasureTheory.Integrable
          (fun
              (z :
                ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                        initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                        read_positive read_supported).program
                    admission constant complete start deadline).State) =>
            MindFormal.mindActivity (z.1 a).1.val i)
          ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound read_positive
                read_supported).completedOccupation
            admission constant complete start deadline
            (MindFormal.MarketReplay.marketMenu deadline minimum hm Prod.snd measurable_snd) π))
      (hT :
        MeasureTheory.Integrable
          (fun
              (z :
                MindFormal.CurrentGroupState A N n T Λ
                  (MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                        initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                        read_positive read_supported).world.Memory) =>
            (MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                  initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                  read_positive read_supported).currentTarget
              z a i)
          ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound read_positive
                read_supported).completedOccupation
            admission constant complete start deadline
            (MindFormal.MarketReplay.marketMenu deadline minimum hm Prod.snd measurable_snd) π))
      (hp :
        MeasureTheory.Integrable
          ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound read_positive
                read_supported).completedPush
            admission constant complete start deadline
            (MindFormal.MarketReplay.marketMenu deadline minimum hm Prod.snd measurable_snd) a (Sum.inr (Sum.inl i)))
          (π.prod
            ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                    initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                    read_positive read_supported).group
                admission constant complete start).freshLaw)) :
    (I a).activity.ν *
            (∫ (z :
                ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                        initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                        read_positive read_supported).program
                    admission constant complete start deadline).State),
                MindFormal.mindActivity (z.1 a).1.val
                  i ∂(MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                      initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                      read_positive read_supported).completedOccupation
                  admission constant complete start deadline
                  (MindFormal.MarketReplay.marketMenu deadline minimum hm Prod.snd measurable_snd) π -
              ∫ (z :
                ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                        initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                        read_positive read_supported).program
                    admission constant complete start deadline).State),
                (MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                      initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                      read_positive read_supported).currentTarget
                  z a
                  i ∂(MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                      initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                      read_positive read_supported).completedOccupation
                  admission constant complete start deadline
                  (MindFormal.MarketReplay.marketMenu deadline minimum hm Prod.snd measurable_snd) π) =
          (MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound read_positive
                read_supported).completedPushRate
            admission constant complete start deadline
            (MindFormal.MarketReplay.marketMenu deadline minimum hm Prod.snd measurable_snd) π a (Sum.inr (Sum.inl i)) ∧
        OfNat.ofNat 0 ≤
          (MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound read_positive
                read_supported).completedPushRate
            admission constant complete start deadline
            (MindFormal.MarketReplay.marketMenu deadline minimum hm Prod.snd measurable_snd) π a (Sum.inr (Sum.inl i)) :=
  @MindFormal.NativeMarketLedger.activity_balance A Price N _inst _inst_1 _inst_2 _inst_3 _inst_4 _inst_5 _inst_6 _inst_7 Ω _inst_8 n T Λ _inst_9 _inst_10 J _inst_11 I G stream deadline minimum hd hm price accept jump hj hjump initialLedger initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound read_positive read_supported admission constant complete start π _inst_extra_45 invariant positive a i h0 hx hT hp

/-- 18.11; ORDER L32. P: the finite heterogeneous equation architecture, completed Brownian ground,
starts, admissions and ConstantInstanceNoise loadings, the specified HomogeneousGroupWorld with
causal memory/input program and its restricted cut-valid composition law, and the declared
native completion menu. All physical coordinates, live pulses, both clocks and world memory
remain. This is entry-only at constant loading, narrower than every admitted mind. It states
this world class exactly; equivalence with all GN6 well-posed causal couplings with sufficient
retained state is not proved here. Conclusion: each trace occupation mean equals activity. P:
all declared market primitives and coordinate indices. E: invariant entering probability,
nonzero mean duration and the exact incoming-coordinate, occupation-writer and actual-push
moments required by this line; covariance also keeps the H and w first/product moments. These
are the entry's stationary holds, ordinary hypotheses. Finiteness of mean duration is derived
from the deadline. No stopped-driver centering, independence or stationary-law existence is
supplied. U: none at this restricted scope. Named parameters and hypotheses: `A`, `Price`, `N`,
`_inst`, `_inst_1`, `_inst_2`, `_inst_3`, `_inst_4`, `_inst_5`, `_inst_6`, `_inst_7`, `Ω`,
`_inst_8`, `n`, `T`, `Λ`, `_inst_9`, `_inst_10`, `J`, `_inst_11`, `I`, `G`, `stream`,
`deadline`, `minimum`, `hd`, `hm`, `price`, `accept`, `jump`, `hj`, `hjump`, `initialLedger`,
`initialPhase`, `ledger_measurable`, `phase_measurable`, `initial_valid`, `read`,
`read_measurable`, `read_bound`, `read_positive`, `read_supported`, `admission`, `constant`,
`complete`, `start`, `π`, `_inst_extra_45`, `invariant`, `positive`, `a`, `i`, `l`, `h0`, `hx`,
`hr`. Existing source: NativeMarketLedger.trace_balance. -/
@[clause "18.11"]
theorem result_18_11_trace_balance
    {A Price : Type} {N : A → ℕ} [_inst : Fintype A] [_inst_1 : Nonempty A]
      [_inst_2 : DecidableEq A] [_inst_3 : MeasurableSpace A] [_inst_4 : MeasurableSingletonClass A] [_inst_5 : Fintype Price]
      [_inst_6 : MeasurableSpace Price] [_inst_7 : MeasurableSingletonClass Price] {Ω : Type u_1} [_inst_8 : MeasurableSpace Ω]
      {n : A → ℕ} {T : A → Type u_2} {Λ : A → Type u_3} [_inst_9 : (a : A) → Fintype (T a)]
      [_inst_10 : (a : A) → Fintype (Λ a)] {J : Type u_4} [_inst_11 : Fintype J]
      {I : (a : A) → MindFormal.EquationInstance (N a) (n a) (T a) (Λ a) J} {G : MindFormal.EquationGround Ω J}
      (stream : MindFormal.HomogeneousGroupWorld I G) (deadline minimum : NNReal) (hd : OfNat.ofNat 0 < deadline)
      (hm : OfNat.ofNat 0 < minimum) (price : Price → ℝ) (accept : (a : A) → Fin (N a) → Bool)
      (jump :
        stream.world.Memory →
          MindFormal.Bilateral.Ledger A →
            MindFormal.MarketReplay.Phase A N Price →
              stream.world.Memory × MindFormal.Bilateral.Ledger A × MindFormal.MarketReplay.Plan A Price)
      (hj :
        ∀ (s : stream.world.Memory) (l : MindFormal.Bilateral.Ledger A) (p : MindFormal.MarketReplay.Phase A N Price),
          MindFormal.MarketReplay.PlanValid deadline minimum (jump s l p).2.2)
      (hjump : Measurable fun (p : MindFormal.MarketReplay.Memory stream.world.Memory A N Price) => jump p.1 p.2.1 p.2.2)
      (initialLedger : Ω → MindFormal.Bilateral.Ledger A) (initialPhase : Ω → MindFormal.MarketReplay.Phase A N Price)
      (ledger_measurable : @Measurable _ _ (G.filtration 0) inferInstance initialLedger) (phase_measurable : @Measurable _ _ (G.filtration 0) inferInstance initialPhase)
      (initial_valid : ∀ (ω : Ω), MindFormal.MarketReplay.PhaseValid deadline minimum (initialPhase ω))
      (read : MindFormal.MarketReplay.ValidMemory stream.world.Memory A N Price deadline minimum → (a : A) → Fin (N a) → ℝ)
      (read_measurable : Measurable read)
      (read_bound :
        ∀ (a : A),
          ∃ (U : ℝ),
            OfNat.ofNat 0 ≤ U ∧
              ∀ (m : MindFormal.MarketReplay.ValidMemory stream.world.Memory A N Price deadline minimum), ‖read m a‖ ≤ U)
      (read_positive :
        ∀ (m : MindFormal.MarketReplay.ValidMemory stream.world.Memory A N Price deadline minimum) (a : A),
          OfNat.ofNat 0 ≤ read m a)
      (read_supported :
        ∀ (m : MindFormal.MarketReplay.ValidMemory stream.world.Memory A N Price deadline minimum) (a : A),
          ∀ i ∉ (I a).sensed, read m a i = OfNat.ofNat 0)
      (admission : ∀ (a : A), MindFormal.InstanceAdmission (I a))
      (constant : (a : A) → MindFormal.ConstantInstanceNoise (I a)) (complete : MindFormal.CompletedEquationGround G)
      (start : (a : A) → MindFormal.EquationStart G (N a) (n a) (T a) (Λ a))
      (π :
        MeasureTheory.Measure
          ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                  initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                  read_positive read_supported).program
              admission constant complete start deadline).State)
      [_inst_extra_45 : MeasureTheory.IsProbabilityMeasure π]
      (invariant :
        π.bind
            (DFunLike.coe
              ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                    initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                    read_positive read_supported).completedKernel
                admission constant complete start deadline
                (MindFormal.MarketReplay.marketMenu deadline minimum hm Prod.snd measurable_snd))) =
          π)
      (positive :
        MindFormal.DurationOccupation.mean
            (π.prod
              ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                      initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                      read_positive read_supported).group
                  admission constant complete start).freshLaw)
            (((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                      initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                      read_positive read_supported).program
                  admission constant complete start deadline).stepDuration
              (MindFormal.MarketReplay.marketMenu deadline minimum hm Prod.snd measurable_snd)) ≠
          OfNat.ofNat 0)
      (a : A) (i : Fin (N a)) (l : Λ a)
      (h0 :
        MeasureTheory.Integrable
          (fun
              (p :
                ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                          initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                          read_positive read_supported).program
                      admission constant complete start deadline).State ×
                  (J ⊕ stream.world.Private → C(NNReal, ℝ))) =>
            MindFormal.mindTrace (p.1.1 a).1.val i l)
          (π.prod
            ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                    initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                    read_positive read_supported).group
                admission constant complete start).freshLaw))
      (hx :
        MeasureTheory.Integrable
          (fun
              (q :
                (((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                            initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                            read_positive read_supported).program
                        admission constant complete start deadline).State ×
                    ((j :
                        J ⊕
                          ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump
                                    initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
                                    read_measurable read_bound read_positive read_supported).group
                                admission constant complete start).world.Private) →
                      C(NNReal, ℝ))) ×
                  ℝ) =>
            MindFormal.mindActivity
              (((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                            initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                            read_positive read_supported).stateAt
                        admission constant complete start deadline q.1
                        (Set.projIcc (OfNat.ofNat 0) deadline.toReal (NNReal.coe_nonneg deadline) q.2)).1
                    a).1.val
              i)
          (MindFormal.DurationOccupation.timeMeasure
            (π.prod
              ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                      initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                      read_positive read_supported).group
                  admission constant complete start).freshLaw)
            (((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                      initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                      read_positive read_supported).program
                  admission constant complete start deadline).stepDuration
              (MindFormal.MarketReplay.marketMenu deadline minimum hm Prod.snd measurable_snd))))
      (hr :
        MeasureTheory.Integrable
          (fun
              (q :
                (((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                            initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                            read_positive read_supported).program
                        admission constant complete start deadline).State ×
                    ((j :
                        J ⊕
                          ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump
                                    initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
                                    read_measurable read_bound read_positive read_supported).group
                                admission constant complete start).world.Private) →
                      C(NNReal, ℝ))) ×
                  ℝ) =>
            MindFormal.mindTrace
              (((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                            initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                            read_positive read_supported).stateAt
                        admission constant complete start deadline q.1
                        (Set.projIcc (OfNat.ofNat 0) deadline.toReal (NNReal.coe_nonneg deadline) q.2)).1
                    a).1.val
              i l)
          (MindFormal.DurationOccupation.timeMeasure
            (π.prod
              ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                      initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                      read_positive read_supported).group
                  admission constant complete start).freshLaw)
            (((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                      initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                      read_positive read_supported).program
                  admission constant complete start deadline).stepDuration
              (MindFormal.MarketReplay.marketMenu deadline minimum hm Prod.snd measurable_snd)))) :
    ∫ (z :
          ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                  initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                  read_positive read_supported).program
              admission constant complete start deadline).State),
          MindFormal.mindTrace (z.1 a).1.val i
            l ∂(MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound read_positive
                read_supported).completedOccupation
            admission constant complete start deadline
            (MindFormal.MarketReplay.marketMenu deadline minimum hm Prod.snd measurable_snd) π =
        ∫ (z :
          ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                  initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                  read_positive read_supported).program
              admission constant complete start deadline).State),
          MindFormal.mindActivity (z.1 a).1.val
            i ∂(MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound read_positive
                read_supported).completedOccupation
            admission constant complete start deadline
            (MindFormal.MarketReplay.marketMenu deadline minimum hm Prod.snd measurable_snd) π :=
  @MindFormal.NativeMarketLedger.trace_balance A Price N _inst _inst_1 _inst_2 _inst_3 _inst_4 _inst_5 _inst_6 _inst_7 Ω _inst_8 n T Λ _inst_9 _inst_10 J _inst_11 I G stream deadline minimum hd hm price accept jump hj hjump initialLedger initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound read_positive read_supported admission constant complete start π _inst_extra_45 invariant positive a i l h0 hx hr

/-- 18.11; ORDER L32. P: the finite heterogeneous equation architecture, completed Brownian ground,
starts, admissions and ConstantInstanceNoise loadings, the specified HomogeneousGroupWorld with
causal memory/input program and its restricted cut-valid composition law, and the declared
native completion menu. All physical coordinates, live pulses, both clocks and world memory
remain. This is entry-only at constant loading, narrower than every admitted mind. It states
this world class exactly; equivalence with all GN6 well-posed causal couplings with sufficient
retained state is not proved here. Conclusion: the complete d row mean equals the full H times w
mean. P: all declared market primitives and coordinate indices. E: invariant entering
probability, nonzero mean duration and the exact incoming-coordinate, occupation-writer and
actual-push moments required by this line; covariance also keeps the H and w first/product
moments. These are the entry's stationary holds, ordinary hypotheses. Finiteness of mean
duration is derived from the deadline. No stopped-driver centering, independence or
stationary-law existence is supplied. U: none at this restricted scope. Named parameters and
hypotheses: `A`, `Price`, `N`, `_inst`, `_inst_1`, `_inst_2`, `_inst_3`, `_inst_4`, `_inst_5`,
`_inst_6`, `_inst_7`, `Ω`, `_inst_8`, `n`, `T`, `Λ`, `_inst_9`, `_inst_10`, `J`, `_inst_11`,
`I`, `G`, `stream`, `deadline`, `minimum`, `hd`, `hm`, `price`, `accept`, `jump`, `hj`, `hjump`,
`initialLedger`, `initialPhase`, `ledger_measurable`, `phase_measurable`, `initial_valid`,
`read`, `read_measurable`, `read_bound`, `read_positive`, `read_supported`, `admission`,
`constant`, `complete`, `start`, `π`, `_inst_extra_45`, `invariant`, `positive`, `a`, `i`, `j`,
`h0`, `hdrow`, `hprod`. Existing source: NativeMarketLedger.relation_row_balance. -/
@[clause "18.11"]
theorem result_18_11_row_balance
    {A Price : Type} {N : A → ℕ} [_inst : Fintype A]
      [_inst_1 : Nonempty A] [_inst_2 : DecidableEq A] [_inst_3 : MeasurableSpace A] [_inst_4 : MeasurableSingletonClass A]
      [_inst_5 : Fintype Price] [_inst_6 : MeasurableSpace Price] [_inst_7 : MeasurableSingletonClass Price] {Ω : Type u_1}
      [_inst_8 : MeasurableSpace Ω] {n : A → ℕ} {T : A → Type u_2} {Λ : A → Type u_3} [_inst_9 : (a : A) → Fintype (T a)]
      [_inst_10 : (a : A) → Fintype (Λ a)] {J : Type u_4} [_inst_11 : Fintype J]
      {I : (a : A) → MindFormal.EquationInstance (N a) (n a) (T a) (Λ a) J} {G : MindFormal.EquationGround Ω J}
      (stream : MindFormal.HomogeneousGroupWorld I G) (deadline minimum : NNReal) (hd : OfNat.ofNat 0 < deadline)
      (hm : OfNat.ofNat 0 < minimum) (price : Price → ℝ) (accept : (a : A) → Fin (N a) → Bool)
      (jump :
        stream.world.Memory →
          MindFormal.Bilateral.Ledger A →
            MindFormal.MarketReplay.Phase A N Price →
              stream.world.Memory × MindFormal.Bilateral.Ledger A × MindFormal.MarketReplay.Plan A Price)
      (hj :
        ∀ (s : stream.world.Memory) (l : MindFormal.Bilateral.Ledger A) (p : MindFormal.MarketReplay.Phase A N Price),
          MindFormal.MarketReplay.PlanValid deadline minimum (jump s l p).2.2)
      (hjump : Measurable fun (p : MindFormal.MarketReplay.Memory stream.world.Memory A N Price) => jump p.1 p.2.1 p.2.2)
      (initialLedger : Ω → MindFormal.Bilateral.Ledger A) (initialPhase : Ω → MindFormal.MarketReplay.Phase A N Price)
      (ledger_measurable : @Measurable _ _ (G.filtration 0) inferInstance initialLedger) (phase_measurable : @Measurable _ _ (G.filtration 0) inferInstance initialPhase)
      (initial_valid : ∀ (ω : Ω), MindFormal.MarketReplay.PhaseValid deadline minimum (initialPhase ω))
      (read : MindFormal.MarketReplay.ValidMemory stream.world.Memory A N Price deadline minimum → (a : A) → Fin (N a) → ℝ)
      (read_measurable : Measurable read)
      (read_bound :
        ∀ (a : A),
          ∃ (U : ℝ),
            OfNat.ofNat 0 ≤ U ∧
              ∀ (m : MindFormal.MarketReplay.ValidMemory stream.world.Memory A N Price deadline minimum), ‖read m a‖ ≤ U)
      (read_positive :
        ∀ (m : MindFormal.MarketReplay.ValidMemory stream.world.Memory A N Price deadline minimum) (a : A),
          OfNat.ofNat 0 ≤ read m a)
      (read_supported :
        ∀ (m : MindFormal.MarketReplay.ValidMemory stream.world.Memory A N Price deadline minimum) (a : A),
          ∀ i ∉ (I a).sensed, read m a i = OfNat.ofNat 0)
      (admission : ∀ (a : A), MindFormal.InstanceAdmission (I a))
      (constant : (a : A) → MindFormal.ConstantInstanceNoise (I a)) (complete : MindFormal.CompletedEquationGround G)
      (start : (a : A) → MindFormal.EquationStart G (N a) (n a) (T a) (Λ a))
      (π :
        MeasureTheory.Measure
          ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                  initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                  read_positive read_supported).program
              admission constant complete start deadline).State)
      [_inst_extra_45 : MeasureTheory.IsProbabilityMeasure π]
      (invariant :
        π.bind
            (DFunLike.coe
              ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                    initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                    read_positive read_supported).completedKernel
                admission constant complete start deadline
                (MindFormal.MarketReplay.marketMenu deadline minimum hm Prod.snd measurable_snd))) =
          π)
      (positive :
        MindFormal.DurationOccupation.mean
            (π.prod
              ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                      initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                      read_positive read_supported).group
                  admission constant complete start).freshLaw)
            (((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                      initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                      read_positive read_supported).program
                  admission constant complete start deadline).stepDuration
              (MindFormal.MarketReplay.marketMenu deadline minimum hm Prod.snd measurable_snd)) ≠
          OfNat.ofNat 0)
      (a : A) (i j : Fin (N a))
      (h0 :
        MeasureTheory.Integrable
          (fun
              (p :
                ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                          initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                          read_positive read_supported).program
                      admission constant complete start deadline).State ×
                  (J ⊕ stream.world.Private → C(NNReal, ℝ))) =>
            MindFormal.mindRelation (p.1.1 a).1.val i j)
          (π.prod
            ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                    initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                    read_positive read_supported).group
                admission constant complete start).freshLaw))
      (hdrow :
        MeasureTheory.Integrable
          (fun
              (z :
                MindFormal.CurrentGroupState A N n T Λ
                  (MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                        initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                        read_positive read_supported).world.Memory) =>
            (MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                  initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                  read_positive read_supported).currentRowD
              z a i j)
          ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound read_positive
                read_supported).completedOccupation
            admission constant complete start deadline
            (MindFormal.MarketReplay.marketMenu deadline minimum hm Prod.snd measurable_snd) π))
      (hprod :
        ∀ (k : Fin (N a)),
          MeasureTheory.Integrable
            (fun
                (z :
                  MindFormal.CurrentGroupState A N n T Λ
                    (MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                          initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                          read_positive read_supported).world.Memory) =>
              (MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                      initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                      read_positive read_supported).currentRowH
                  z a i j k *
                MindFormal.mindRelation (z.1 a).1.val i k)
            ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                  initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                  read_positive read_supported).completedOccupation
              admission constant complete start deadline
              (MindFormal.MarketReplay.marketMenu deadline minimum hm Prod.snd measurable_snd) π)) :
    ∫ (z :
          ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                  initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                  read_positive read_supported).program
              admission constant complete start deadline).State),
          (MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound read_positive
                read_supported).currentRowD
            z a i
            j ∂(MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound read_positive
                read_supported).completedOccupation
            admission constant complete start deadline
            (MindFormal.MarketReplay.marketMenu deadline minimum hm Prod.snd measurable_snd) π =
        ∑ k : Fin (N a),
          ∫ (z :
            ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                    initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                    read_positive read_supported).program
                admission constant complete start deadline).State),
            (MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                    initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                    read_positive read_supported).currentRowH
                z a i j k *
              MindFormal.mindRelation (z.1 a).1.val i
                k ∂(MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                  initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                  read_positive read_supported).completedOccupation
              admission constant complete start deadline
              (MindFormal.MarketReplay.marketMenu deadline minimum hm Prod.snd measurable_snd) π :=
  @MindFormal.NativeMarketLedger.relation_row_balance A Price N _inst _inst_1 _inst_2 _inst_3 _inst_4 _inst_5 _inst_6 _inst_7 Ω _inst_8 n T Λ _inst_9 _inst_10 J _inst_11 I G stream deadline minimum hd hm price accept jump hj hjump initialLedger initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound read_positive read_supported admission constant complete start π _inst_extra_45 invariant positive a i j h0 hdrow hprod

/-- 18.11; ORDER L32. P: the finite heterogeneous equation architecture, completed Brownian ground,
starts, admissions and ConstantInstanceNoise loadings, the specified HomogeneousGroupWorld with
causal memory/input program and its restricted cut-valid composition law, and the declared
native completion menu. All physical coordinates, live pulses, both clocks and world memory
remain. This is entry-only at constant loading, narrower than every admitted mind. It states
this world class exactly; equivalence with all GN6 well-posed causal couplings with sufficient
retained state is not proved here. Conclusion: mean H times mean w equals mean d minus the
centered-product covariance sum. P: all declared market primitives and coordinate indices. E:
invariant entering probability, nonzero mean duration and the exact incoming-coordinate,
occupation-writer and actual-push moments required by this line; covariance also keeps the H and
w first/product moments. These are the entry's stationary holds, ordinary hypotheses. Finiteness
of mean duration is derived from the deadline. No stopped-driver centering, independence or
stationary-law existence is supplied. U: none at this restricted scope. Named parameters and
hypotheses: `A`, `Price`, `N`, `_inst`, `_inst_1`, `_inst_2`, `_inst_3`, `_inst_4`, `_inst_5`,
`_inst_6`, `_inst_7`, `Ω`, `_inst_8`, `n`, `T`, `Λ`, `_inst_9`, `_inst_10`, `J`, `_inst_11`,
`I`, `G`, `stream`, `deadline`, `minimum`, `hd`, `hm`, `price`, `accept`, `jump`, `hj`, `hjump`,
`initialLedger`, `initialPhase`, `ledger_measurable`, `phase_measurable`, `initial_valid`,
`read`, `read_measurable`, `read_bound`, `read_positive`, `read_supported`, `admission`,
`constant`, `complete`, `start`, `π`, `_inst_extra_45`, `invariant`, `positive`, `a`, `i`, `j`,
`h0`, `hdrow`, `hH`, `hw`, `hprod`. Existing source:
NativeMarketLedger.relation_mean_covariance. -/
@[clause "18.11"]
theorem result_18_11_row_covariance
    {A Price : Type} {N : A → ℕ} [_inst : Fintype A]
      [_inst_1 : Nonempty A] [_inst_2 : DecidableEq A] [_inst_3 : MeasurableSpace A] [_inst_4 : MeasurableSingletonClass A]
      [_inst_5 : Fintype Price] [_inst_6 : MeasurableSpace Price] [_inst_7 : MeasurableSingletonClass Price] {Ω : Type u_1}
      [_inst_8 : MeasurableSpace Ω] {n : A → ℕ} {T : A → Type u_2} {Λ : A → Type u_3} [_inst_9 : (a : A) → Fintype (T a)]
      [_inst_10 : (a : A) → Fintype (Λ a)] {J : Type u_4} [_inst_11 : Fintype J]
      {I : (a : A) → MindFormal.EquationInstance (N a) (n a) (T a) (Λ a) J} {G : MindFormal.EquationGround Ω J}
      (stream : MindFormal.HomogeneousGroupWorld I G) (deadline minimum : NNReal) (hd : OfNat.ofNat 0 < deadline)
      (hm : OfNat.ofNat 0 < minimum) (price : Price → ℝ) (accept : (a : A) → Fin (N a) → Bool)
      (jump :
        stream.world.Memory →
          MindFormal.Bilateral.Ledger A →
            MindFormal.MarketReplay.Phase A N Price →
              stream.world.Memory × MindFormal.Bilateral.Ledger A × MindFormal.MarketReplay.Plan A Price)
      (hj :
        ∀ (s : stream.world.Memory) (l : MindFormal.Bilateral.Ledger A) (p : MindFormal.MarketReplay.Phase A N Price),
          MindFormal.MarketReplay.PlanValid deadline minimum (jump s l p).2.2)
      (hjump : Measurable fun (p : MindFormal.MarketReplay.Memory stream.world.Memory A N Price) => jump p.1 p.2.1 p.2.2)
      (initialLedger : Ω → MindFormal.Bilateral.Ledger A) (initialPhase : Ω → MindFormal.MarketReplay.Phase A N Price)
      (ledger_measurable : @Measurable _ _ (G.filtration 0) inferInstance initialLedger) (phase_measurable : @Measurable _ _ (G.filtration 0) inferInstance initialPhase)
      (initial_valid : ∀ (ω : Ω), MindFormal.MarketReplay.PhaseValid deadline minimum (initialPhase ω))
      (read : MindFormal.MarketReplay.ValidMemory stream.world.Memory A N Price deadline minimum → (a : A) → Fin (N a) → ℝ)
      (read_measurable : Measurable read)
      (read_bound :
        ∀ (a : A),
          ∃ (U : ℝ),
            OfNat.ofNat 0 ≤ U ∧
              ∀ (m : MindFormal.MarketReplay.ValidMemory stream.world.Memory A N Price deadline minimum), ‖read m a‖ ≤ U)
      (read_positive :
        ∀ (m : MindFormal.MarketReplay.ValidMemory stream.world.Memory A N Price deadline minimum) (a : A),
          OfNat.ofNat 0 ≤ read m a)
      (read_supported :
        ∀ (m : MindFormal.MarketReplay.ValidMemory stream.world.Memory A N Price deadline minimum) (a : A),
          ∀ i ∉ (I a).sensed, read m a i = OfNat.ofNat 0)
      (admission : ∀ (a : A), MindFormal.InstanceAdmission (I a))
      (constant : (a : A) → MindFormal.ConstantInstanceNoise (I a)) (complete : MindFormal.CompletedEquationGround G)
      (start : (a : A) → MindFormal.EquationStart G (N a) (n a) (T a) (Λ a))
      (π :
        MeasureTheory.Measure
          ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                  initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                  read_positive read_supported).program
              admission constant complete start deadline).State)
      [_inst_extra_45 : MeasureTheory.IsProbabilityMeasure π]
      (invariant :
        π.bind
            (DFunLike.coe
              ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                    initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                    read_positive read_supported).completedKernel
                admission constant complete start deadline
                (MindFormal.MarketReplay.marketMenu deadline minimum hm Prod.snd measurable_snd))) =
          π)
      (positive :
        MindFormal.DurationOccupation.mean
            (π.prod
              ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                      initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                      read_positive read_supported).group
                  admission constant complete start).freshLaw)
            (((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                      initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                      read_positive read_supported).program
                  admission constant complete start deadline).stepDuration
              (MindFormal.MarketReplay.marketMenu deadline minimum hm Prod.snd measurable_snd)) ≠
          OfNat.ofNat 0)
      (a : A) (i j : Fin (N a))
      (h0 :
        MeasureTheory.Integrable
          (fun
              (p :
                ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                          initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                          read_positive read_supported).program
                      admission constant complete start deadline).State ×
                  (J ⊕ stream.world.Private → C(NNReal, ℝ))) =>
            MindFormal.mindRelation (p.1.1 a).1.val i j)
          (π.prod
            ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                    initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                    read_positive read_supported).group
                admission constant complete start).freshLaw))
      (hdrow :
        MeasureTheory.Integrable
          (fun
              (z :
                MindFormal.CurrentGroupState A N n T Λ
                  (MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                        initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                        read_positive read_supported).world.Memory) =>
            (MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                  initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                  read_positive read_supported).currentRowD
              z a i j)
          ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound read_positive
                read_supported).completedOccupation
            admission constant complete start deadline
            (MindFormal.MarketReplay.marketMenu deadline minimum hm Prod.snd measurable_snd) π))
      (hH :
        ∀ (k : Fin (N a)),
          MeasureTheory.Integrable
            (fun
                (z :
                  MindFormal.CurrentGroupState A N n T Λ
                    (MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                          initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                          read_positive read_supported).world.Memory) =>
              (MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                    initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                    read_positive read_supported).currentRowH
                z a i j k)
            ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                  initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                  read_positive read_supported).completedOccupation
              admission constant complete start deadline
              (MindFormal.MarketReplay.marketMenu deadline minimum hm Prod.snd measurable_snd) π))
      (hw :
        ∀ (k : Fin (N a)),
          MeasureTheory.Integrable
            (fun
                (z :
                  ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                          initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                          read_positive read_supported).program
                      admission constant complete start deadline).State) =>
              MindFormal.mindRelation (z.1 a).1.val i k)
            ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                  initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                  read_positive read_supported).completedOccupation
              admission constant complete start deadline
              (MindFormal.MarketReplay.marketMenu deadline minimum hm Prod.snd measurable_snd) π))
      (hprod :
        ∀ (k : Fin (N a)),
          MeasureTheory.Integrable
            (fun
                (z :
                  MindFormal.CurrentGroupState A N n T Λ
                    (MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                          initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                          read_positive read_supported).world.Memory) =>
              (MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                      initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                      read_positive read_supported).currentRowH
                  z a i j k *
                MindFormal.mindRelation (z.1 a).1.val i k)
            ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                  initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                  read_positive read_supported).completedOccupation
              admission constant complete start deadline
              (MindFormal.MarketReplay.marketMenu deadline minimum hm Prod.snd measurable_snd) π)) :
    ∑ k : Fin (N a),
          (∫ (z :
              ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                      initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                      read_positive read_supported).program
                  admission constant complete start deadline).State),
              (MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                    initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                    read_positive read_supported).currentRowH
                z a i j
                k ∂(MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                    initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                    read_positive read_supported).completedOccupation
                admission constant complete start deadline
                (MindFormal.MarketReplay.marketMenu deadline minimum hm Prod.snd measurable_snd) π) *
            ∫ (z :
              ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                      initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                      read_positive read_supported).program
                  admission constant complete start deadline).State),
              MindFormal.mindRelation (z.1 a).1.val i
                k ∂(MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                    initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                    read_positive read_supported).completedOccupation
                admission constant complete start deadline
                (MindFormal.MarketReplay.marketMenu deadline minimum hm Prod.snd measurable_snd) π =
        ∫ (z :
            ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                    initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                    read_positive read_supported).program
                admission constant complete start deadline).State),
            (MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                  initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                  read_positive read_supported).currentRowD
              z a i
              j ∂(MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                  initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                  read_positive read_supported).completedOccupation
              admission constant complete start deadline
              (MindFormal.MarketReplay.marketMenu deadline minimum hm Prod.snd measurable_snd) π -
          ∑ k : Fin (N a),
            ProbabilityTheory.covariance
              (fun
                  (z :
                    MindFormal.CurrentGroupState A N n T Λ
                      (MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                            initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                            read_positive read_supported).world.Memory) =>
                (MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                      initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                      read_positive read_supported).currentRowH
                  z a i j k)
              (fun
                  (z :
                    MindFormal.CurrentGroupState A N n T Λ
                      (MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                            initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                            read_positive read_supported).world.Memory) =>
                MindFormal.mindRelation (z.1 a).1.val i k)
              ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                    initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                    read_positive read_supported).completedOccupation
                admission constant complete start deadline
                (MindFormal.MarketReplay.marketMenu deadline minimum hm Prod.snd measurable_snd) π) :=
  @MindFormal.NativeMarketLedger.relation_mean_covariance A Price N _inst _inst_1 _inst_2 _inst_3 _inst_4 _inst_5 _inst_6 _inst_7 Ω _inst_8 n T Λ _inst_9 _inst_10 J _inst_11 I G stream deadline minimum hd hm price accept jump hj hjump initialLedger initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound read_positive read_supported admission constant complete start π _inst_extra_45 invariant positive a i j h0 hdrow hH hw hprod

/-- 18.11; ORDER L32. P: the finite heterogeneous equation architecture, completed Brownian ground,
starts, admissions and ConstantInstanceNoise loadings, the specified HomogeneousGroupWorld with
causal memory/input program and its restricted cut-valid composition law, and the declared
native completion menu. All physical coordinates, live pulses, both clocks and world memory
remain. This is entry-only at constant loading, narrower than every admitted mind. It states
this world class exactly; equivalence with all GN6 well-posed causal couplings with sufficient
retained state is not proved here. Conclusion: each full presence/rate/nonlinear-residual value
writer has zero occupation mean. P: all declared market primitives and coordinate indices. E:
invariant entering probability, nonzero mean duration and the exact incoming-coordinate,
occupation-writer and actual-push moments required by this line; covariance also keeps the H and
w first/product moments. These are the entry's stationary holds, ordinary hypotheses. Finiteness
of mean duration is derived from the deadline. No stopped-driver centering, independence or
stationary-law existence is supplied. U: none at this restricted scope. Named parameters and
hypotheses: `A`, `Price`, `N`, `_inst`, `_inst_1`, `_inst_2`, `_inst_3`, `_inst_4`, `_inst_5`,
`_inst_6`, `_inst_7`, `Ω`, `_inst_8`, `n`, `T`, `Λ`, `_inst_9`, `_inst_10`, `J`, `_inst_11`,
`I`, `G`, `stream`, `deadline`, `minimum`, `hd`, `hm`, `price`, `accept`, `jump`, `hj`, `hjump`,
`initialLedger`, `initialPhase`, `ledger_measurable`, `phase_measurable`, `initial_valid`,
`read`, `read_measurable`, `read_bound`, `read_positive`, `read_supported`, `admission`,
`constant`, `complete`, `start`, `π`, `_inst_extra_45`, `invariant`, `positive`, `a`, `i`, `b`,
`t`, `h0`, `hf`. Existing source: NativeMarketLedger.value_balance. -/
@[clause "18.11"]
theorem result_18_11_value_balance
    {A Price : Type} {N : A → ℕ} [_inst : Fintype A] [_inst_1 : Nonempty A]
      [_inst_2 : DecidableEq A] [_inst_3 : MeasurableSpace A] [_inst_4 : MeasurableSingletonClass A] [_inst_5 : Fintype Price]
      [_inst_6 : MeasurableSpace Price] [_inst_7 : MeasurableSingletonClass Price] {Ω : Type u_1} [_inst_8 : MeasurableSpace Ω]
      {n : A → ℕ} {T : A → Type u_2} {Λ : A → Type u_3} [_inst_9 : (a : A) → Fintype (T a)]
      [_inst_10 : (a : A) → Fintype (Λ a)] {J : Type u_4} [_inst_11 : Fintype J]
      {I : (a : A) → MindFormal.EquationInstance (N a) (n a) (T a) (Λ a) J} {G : MindFormal.EquationGround Ω J}
      (stream : MindFormal.HomogeneousGroupWorld I G) (deadline minimum : NNReal) (hd : OfNat.ofNat 0 < deadline)
      (hm : OfNat.ofNat 0 < minimum) (price : Price → ℝ) (accept : (a : A) → Fin (N a) → Bool)
      (jump :
        stream.world.Memory →
          MindFormal.Bilateral.Ledger A →
            MindFormal.MarketReplay.Phase A N Price →
              stream.world.Memory × MindFormal.Bilateral.Ledger A × MindFormal.MarketReplay.Plan A Price)
      (hj :
        ∀ (s : stream.world.Memory) (l : MindFormal.Bilateral.Ledger A) (p : MindFormal.MarketReplay.Phase A N Price),
          MindFormal.MarketReplay.PlanValid deadline minimum (jump s l p).2.2)
      (hjump : Measurable fun (p : MindFormal.MarketReplay.Memory stream.world.Memory A N Price) => jump p.1 p.2.1 p.2.2)
      (initialLedger : Ω → MindFormal.Bilateral.Ledger A) (initialPhase : Ω → MindFormal.MarketReplay.Phase A N Price)
      (ledger_measurable : @Measurable _ _ (G.filtration 0) inferInstance initialLedger) (phase_measurable : @Measurable _ _ (G.filtration 0) inferInstance initialPhase)
      (initial_valid : ∀ (ω : Ω), MindFormal.MarketReplay.PhaseValid deadline minimum (initialPhase ω))
      (read : MindFormal.MarketReplay.ValidMemory stream.world.Memory A N Price deadline minimum → (a : A) → Fin (N a) → ℝ)
      (read_measurable : Measurable read)
      (read_bound :
        ∀ (a : A),
          ∃ (U : ℝ),
            OfNat.ofNat 0 ≤ U ∧
              ∀ (m : MindFormal.MarketReplay.ValidMemory stream.world.Memory A N Price deadline minimum), ‖read m a‖ ≤ U)
      (read_positive :
        ∀ (m : MindFormal.MarketReplay.ValidMemory stream.world.Memory A N Price deadline minimum) (a : A),
          OfNat.ofNat 0 ≤ read m a)
      (read_supported :
        ∀ (m : MindFormal.MarketReplay.ValidMemory stream.world.Memory A N Price deadline minimum) (a : A),
          ∀ i ∉ (I a).sensed, read m a i = OfNat.ofNat 0)
      (admission : ∀ (a : A), MindFormal.InstanceAdmission (I a))
      (constant : (a : A) → MindFormal.ConstantInstanceNoise (I a)) (complete : MindFormal.CompletedEquationGround G)
      (start : (a : A) → MindFormal.EquationStart G (N a) (n a) (T a) (Λ a))
      (π :
        MeasureTheory.Measure
          ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                  initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                  read_positive read_supported).program
              admission constant complete start deadline).State)
      [_inst_extra_45 : MeasureTheory.IsProbabilityMeasure π]
      (invariant :
        π.bind
            (DFunLike.coe
              ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                    initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                    read_positive read_supported).completedKernel
                admission constant complete start deadline
                (MindFormal.MarketReplay.marketMenu deadline minimum hm Prod.snd measurable_snd))) =
          π)
      (positive :
        MindFormal.DurationOccupation.mean
            (π.prod
              ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                      initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                      read_positive read_supported).group
                  admission constant complete start).freshLaw)
            (((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                      initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                      read_positive read_supported).program
                  admission constant complete start deadline).stepDuration
              (MindFormal.MarketReplay.marketMenu deadline minimum hm Prod.snd measurable_snd)) ≠
          OfNat.ofNat 0)
      (a : A) (i : Fin (N a)) (b : Fin (n a)) (t : T a)
      (h0 :
        MeasureTheory.Integrable
          (fun
              (p :
                ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                          initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                          read_positive read_supported).program
                      admission constant complete start deadline).State ×
                  (J ⊕
                      (MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                            initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                            read_positive read_supported).world.Private →
                    C(NNReal, ℝ))) =>
            MindFormal.mindValue (p.1.1 a).1.val i b t)
          (π.prod
            ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                    initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                    read_positive read_supported).group
                admission constant complete start).freshLaw))
      (hf :
        MeasureTheory.Integrable
          (fun
              (z :
                MindFormal.CurrentGroupState A N n T Λ
                  (MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                        initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                        read_positive read_supported).world.Memory) =>
            (MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                  initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                  read_positive read_supported).currentValueWriter
              z a i b t)
          ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound read_positive
                read_supported).completedOccupation
            admission constant complete start deadline
            (MindFormal.MarketReplay.marketMenu deadline minimum hm Prod.snd measurable_snd) π)) :
    ∫ (z :
          ((MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                  initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound
                  read_positive read_supported).program
              admission constant complete start deadline).State),
          (MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound read_positive
                read_supported).currentValueWriter
            z a i b
            t ∂(MindFormal.MarketReplay.market stream deadline minimum hd hm price accept jump hj hjump initialLedger
                initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound read_positive
                read_supported).completedOccupation
            admission constant complete start deadline
            (MindFormal.MarketReplay.marketMenu deadline minimum hm Prod.snd measurable_snd) π =
        OfNat.ofNat 0 :=
  @MindFormal.NativeMarketLedger.value_balance A Price N _inst _inst_1 _inst_2 _inst_3 _inst_4 _inst_5 _inst_6 _inst_7 Ω _inst_8 n T Λ _inst_9 _inst_10 J _inst_11 I G stream deadline minimum hd hm price accept jump hj hjump initialLedger initialPhase ledger_measurable phase_measurable initial_valid read read_measurable read_bound read_positive read_supported admission constant complete start π _inst_extra_45 invariant positive a i b t h0 hf

/-- 18.11; ORDER L32. P: M is any finite normalized parent mark law, ok its acceptance flag and read
the finite grid read. E: hp is strictly positive total accepted mass. Conditioning gives
nonnegative weights summing to one. The statement concerns any finite mark distribution,
regardless of the equations or noise generating it; native market identification is a separate
entry-only result. Named parameters and hypotheses: `R`, `P`, `_inst`, `_inst_1`, `_inst_2`,
`M`, `ok`, `read`, `hp`. Existing source: MarkedMass.accepted_price_normalized. -/
@[clause "18.11" 4]
theorem result_18_11_accepted_normalization
    {R : Type u_1} {P : Type u_2} [_inst : Fintype R]
      [_inst_1 : Fintype P] [_inst_2 : DecidableEq P] (M : MindFormal.MarkedMass R) (ok : R → Bool) (read : R → P)
      (hp : OfNat.ofNat 0 < M.accepted ok) :
    (∀ (p : P), OfNat.ofNat 0 ≤ M.price ok read p) ∧ ∑ p : P, M.price ok read p = OfNat.ofNat 1 :=
  @MindFormal.MarkedMass.accepted_price_normalized R P _inst _inst_1 _inst_2 M ok read hp

/-- 18.11; ORDER L32. P: mass,value are arbitrary finite masses and their represented prices. E: ht
makes their total nonzero. Their normalized variance equals the pairwise half-sum of squared
price differences. This algebra applies to any accepted law; identifying native masses is a
separate group obligation. Named parameters and hypotheses: `P`, `_inst`, `mass`, `value`, `ht`.
Existing source: ConditionalMassResponse.variance_half_sum. -/
@[clause "18.11" 5]
theorem result_18_11_spread_half_sum
    {P : Type u_1} [_inst : Fintype P] (mass value : P → ℝ)
      (ht : ∑ i : P, mass i ≠ OfNat.ofNat 0) :
    MindFormal.ConditionalMassResponse.variance mass value =
        OfNat.ofNat 1 / OfNat.ofNat 2 *
          ∑ i : P, ∑ j : P, (mass i / ∑ k : P, mass k) * (mass j / ∑ k : P, mass k) * (value i - value j) ^ OfNat.ofNat 2 :=
  @MindFormal.ConditionalMassResponse.variance_half_sum P _inst mass value ht

/-- 18.11; ORDER L32. P: X is any measurable state space, pi a selected probability family, D its
derivative functional, a the base and F,dF the moving row and derivative, with C,B their bounds.
E: hd is DifferentiatesReads; hF gives row measurability, bF its bound, hdF derivative
measurability, bdF its bound and hu the uniform difference-quotient limit. The moving
expectation derivative is D(Fa)+pi(dF). No native group-noise restriction occurs and no
product-rule conclusion is assumed. Named parameters and hypotheses: `X`, `_inst`, `π`,
`_inst_extra_3`, `D`, `a`, `hd`, `F`, `hF`, `C`, `bF`, `dF`, `hdF`, `B`, `bdF`, `hu`. Existing
source: VaryingProbability.integral_derivative. -/
@[clause "18.11" 13]
theorem result_18_11_mass_product_rule
    {X : Type u_1} [_inst : MeasurableSpace X]
      (π : ℝ → MeasureTheory.Measure X) [_inst_extra_3 : ∀ (t : ℝ), MeasureTheory.IsProbabilityMeasure (π t)] (D : (X → ℝ) → ℝ) (a : ℝ)
      (hd : MindFormal.VaryingProbability.DifferentiatesReads π D a) (F : ℝ → X → ℝ) (hF : ∀ (t : ℝ), Measurable (F t))
      (C : ℝ → ℝ) (bF : ∀ (t : ℝ) (x : X), ‖F t x‖ ≤ C t) (dF : X → ℝ) (hdF : Measurable dF) {B : ℝ}
      (bdF : ∀ (x : X), ‖dF x‖ ≤ B)
      (hu : TendstoUniformly (fun (t : ℝ) (x : X) => (F t x - F a x) / (t - a)) dF (nhdsWithin a {a}ᶜ)) :
    HasDerivAt (fun (t : ℝ) => ∫ (x : X), F t x ∂π t) (D (F a) + ∫ (x : X), dF x ∂π a) a :=
  @MindFormal.VaryingProbability.integral_derivative X _inst π _inst_extra_3 D a hd F hF C bF dF hdF B bdF hu

/-- 18.11; ORDER L32. P: arbitrary measurable state, Markov kernel family, selected probability
family pi, derivative functional D, base a and bounded measurable test f. E: hd is the selected
measure derivative; invariant is local invariance, while hf,bf,hm,bm,hu give the bounded
measurable test and kernel derivative with its uniform quotient limit. The full invariant
response equation follows. It imposes no existence or convergence beyond the stated component.
Named parameters and hypotheses: `X`, `_inst`, `κ`, `_inst_extra_3`, `π`, `_inst_extra_5`, `D`,
`a`, `hd`, `invariant`, `f`, `hf`, `C`, `bf`, `dKf`, `hm`, `B`, `bm`, `hu`. Existing source:
VaryingProbability.invariant_derivative. -/
@[clause "18.11" 14]
theorem result_18_11_invariant_response
    {X : Type u_1} [_inst : MeasurableSpace X]
      (κ : ℝ → ProbabilityTheory.Kernel X X) [_inst_extra_3 : ∀ (t : ℝ), ProbabilityTheory.IsMarkovKernel (κ t)]
      (π : ℝ → MeasureTheory.Measure X) [_inst_extra_5 : ∀ (t : ℝ), MeasureTheory.IsProbabilityMeasure (π t)] (D : (X → ℝ) → ℝ) (a : ℝ)
      (hd : MindFormal.VaryingProbability.DifferentiatesReads π D a)
      (invariant : ∀ᶠ (t : ℝ) in nhds a, (π t).bind (DFunLike.coe (κ t)) = π t) (f : X → ℝ) (hf : Measurable f) {C : ℝ}
      (bf : ∀ (x : X), ‖f x‖ ≤ C) (dKf : X → ℝ) (hm : Measurable dKf) {B : ℝ} (bm : ∀ (x : X), ‖dKf x‖ ≤ B)
      (hu :
        TendstoUniformly
          (fun (t : ℝ) (x : X) => (∫ (y : X), f y ∂DFunLike.coe (κ t) x - ∫ (y : X), f y ∂DFunLike.coe (κ a) x) / (t - a))
          dKf (nhdsWithin a {a}ᶜ)) :
    (D f - D fun (x : X) => ∫ (y : X), f y ∂DFunLike.coe (κ a) x) = ∫ (x : X), dKf x ∂π a :=
  @MindFormal.VaryingProbability.invariant_derivative X _inst κ _inst_extra_3 π _inst_extra_5 D a hd invariant f hf C bf dKf hm B bm hu

/-- 18.11; ORDER L32. P: X is any measurable state space, pi a selected probability family, D its
derivative functional and a the base. E: hd is the stated DifferentiatesReads hold. The
derivative functional vanishes on the constant one read. This normalization consequence is
independent of native group noise and takes no invariance hypothesis. Named parameters and
hypotheses: `X`, `_inst`, `π`, `_inst_extra_3`, `D`, `a`, `hd`. Existing source:
VaryingProbability.derivative_one. -/
@[clause "18.11" 15]
theorem result_18_11_probability_derivative
    {X : Type u_1} [_inst : MeasurableSpace X]
      (π : ℝ → MeasureTheory.Measure X) [_inst_extra_3 : ∀ (t : ℝ), MeasureTheory.IsProbabilityMeasure (π t)] (D : (X → ℝ) → ℝ) (a : ℝ)
      (hd : MindFormal.VaryingProbability.DifferentiatesReads π D a) :
    (D fun (_x : X) => OfNat.ofNat 1) = OfNat.ofNat 0 :=
  @MindFormal.VaryingProbability.derivative_one X _inst π _inst_extra_3 D a hd

/-- 18.11; ORDER L32. P: f,df are arbitrary finite mass and derivative arrays, x the parameter and i
a grid label. E: hf gives each scalar derivative and ht a nonzero total base mass. The
normalized derivative is (df minus normalized mass times total df) divided by total mass,
including a zero individual mass. No logarithm or native-noise assumption occurs. Named
parameters and hypotheses: `P`, `_inst`, `f`, `df`, `x`, `hf`, `ht`, `i`. Existing source:
ConditionalMassResponse.normalized_mass_derivative. -/
@[clause "18.11" 16]
theorem result_18_11_raw_price_response
    {P : Type u_1} [_inst : Fintype P] (f : ℝ → P → ℝ)
      (df : P → ℝ) (x : ℝ) (hf : ∀ (i : P), HasDerivAt (fun (t : ℝ) => f t i) (df i) x)
      (ht : ∑ i : P, f x i ≠ OfNat.ofNat 0) (i : P) :
    HasDerivAt (fun (t : ℝ) => f t i / ∑ j : P, f t j)
        ((df i - (f x i / ∑ j : P, f x j) * ∑ j : P, df j) / ∑ j : P, f x j) x :=
  @MindFormal.ConditionalMassResponse.normalized_mass_derivative P _inst f df x hf ht i

/-- 18.11; ORDER L32. P: f is any finite mass family, df its derivative, a the parameter and value
the declared price read where present. E: hn is nonnegativity, hf the coordinate derivatives, ht
a nonzero total base mass and hi the positive individual mass where requested. Conclusion: the
normalized derivative at a positive label equals its probability times elasticity minus mean
elasticity. Zero-mass derivative cancellation is proved in the source; these formulas concern
finite masses and have no group-noise scope restriction. Named parameters and hypotheses: `P`,
`_inst`, `f`, `df`, `a`, `hn`, `hf`, `ht`, `i`, `hi`. Existing source:
ConditionalMassResponse.normalized_elasticity_derivative. -/
@[clause "18.11" 17]
theorem result_18_11_elasticity_response
    {P : Type u_1} [_inst : Fintype P]
      (f : ℝ → P → ℝ) (df : P → ℝ) (a : ℝ) (hn : ∀ (t : ℝ) (i : P), OfNat.ofNat 0 ≤ f t i)
      (hf : ∀ (i : P), HasDerivAt (fun (t : ℝ) => f t i) (df i) a) (ht : ∑ i : P, f a i ≠ OfNat.ofNat 0) (i : P)
      (hi : OfNat.ofNat 0 < f a i) :
    HasDerivAt (fun (t : ℝ) => f t i / ∑ j : P, f t j)
        ((f a i / ∑ j : P, f a j) *
          (df i / f a i - MindFormal.ConditionalMassResponse.mean (f a) fun (j : P) => df j / f a j))
        a :=
  @MindFormal.ConditionalMassResponse.normalized_elasticity_derivative P _inst f df a hn hf ht i hi

/-- 18.11; ORDER L32. P: f is any finite mass family, df its derivative, a the parameter and value
the declared price read where present. E: hn is nonnegativity, hf the coordinate derivatives, ht
a nonzero total base mass and hi the positive individual mass where requested. Conclusion: the
conditional mean derivative is covariance of value with accepted-mass elasticity. Zero-mass
derivative cancellation is proved in the source; these formulas concern finite masses and have
no group-noise scope restriction. Named parameters and hypotheses: `P`, `_inst`, `f`, `df`,
`value`, `a`, `hn`, `hf`, `ht`. Existing source:
ConditionalMassResponse.mean_covariance_derivative. -/
@[clause "18.11" 18]
theorem result_18_11_location_response
    {P : Type u_1} [_inst : Fintype P] (f : ℝ → P → ℝ)
      (df value : P → ℝ) (a : ℝ) (hn : ∀ (t : ℝ) (i : P), OfNat.ofNat 0 ≤ f t i)
      (hf : ∀ (i : P), HasDerivAt (fun (t : ℝ) => f t i) (df i) a) (ht : ∑ i : P, f a i ≠ OfNat.ofNat 0) :
    HasDerivAt (fun (t : ℝ) => MindFormal.ConditionalMassResponse.mean (f t) value)
        (MindFormal.ConditionalMassResponse.covariance (f a) value fun (i : P) => df i / f a i) a :=
  @MindFormal.ConditionalMassResponse.mean_covariance_derivative P _inst f df value a hn hf ht

/-- 18.11; ORDER L32. P: f is any finite mass family, df its derivative, a the parameter and value
the declared price read where present. E: hn is nonnegativity, hf the coordinate derivatives, ht
a nonzero total base mass and hi the positive individual mass where requested. Conclusion: the
conditional variance derivative is covariance of squared distance from the changing mean with
elasticity. Zero-mass derivative cancellation is proved in the source; these formulas concern
finite masses and have no group-noise scope restriction. Named parameters and hypotheses: `P`,
`_inst`, `f`, `df`, `value`, `a`, `hn`, `hf`, `ht`. Existing source:
ConditionalMassResponse.variance_covariance_derivative. -/
@[clause "18.11" 19]
theorem result_18_11_spread_response
    {P : Type u_1} [_inst : Fintype P] (f : ℝ → P → ℝ)
      (df value : P → ℝ) (a : ℝ) (hn : ∀ (t : ℝ) (i : P), OfNat.ofNat 0 ≤ f t i)
      (hf : ∀ (i : P), HasDerivAt (fun (t : ℝ) => f t i) (df i) a) (ht : ∑ i : P, f a i ≠ OfNat.ofNat 0) :
    HasDerivAt (fun (t : ℝ) => MindFormal.ConditionalMassResponse.variance (f t) value)
        (MindFormal.ConditionalMassResponse.covariance (f a)
          (fun (i : P) => (value i - MindFormal.ConditionalMassResponse.mean (f a) value) ^ OfNat.ofNat 2) fun (i : P) =>
          df i / f a i)
        a :=
  @MindFormal.ConditionalMassResponse.variance_covariance_derivative P _inst f df value a hn hf ht

/-- 18.11; ORDER L32. P: I is any equation instance, M2 a compared gain, u,q,s the same complete
input/pulse/state and i,j the relation coordinate. The full signed row difference is the gain
difference times prediction plus binding. This is the direct instantaneous partial in section 4,
with subsequent selection retained by the separate kernel-response formulas. Named parameters
and hypotheses: `N`, `n`, `T`, `Λ`, `_inst`, `J`, `I`, `M2`, `u`, `q`, `s`. Existing source:
gain_write_change. -/
@[clause "18.11" 20]
theorem result_18_11_gain_partial
    {N n : ℕ} {T : Type u_1} {Λ : Type u_2} [_inst : Fintype Λ] {J : Type u_3}
      (I : MindFormal.EquationInstance N n T Λ J) (M2 : (T → Fin n → ℝ) → ℝ) (u q : Fin N → ℝ)
      (s : MindFormal.MindState (Fin N) n T Λ) :
    (∀ (i j : Fin N),
          MindFormal.assembledDrift (I.withRates M2 I.η).drift u q s (Sum.inl (i, j)) -
              MindFormal.assembledDrift I.drift u q s (Sum.inl (i, j)) =
            ((M2 fun (a : T) (b : Fin n) => |MindFormal.assembledResidual I.drift u s a b|) -
                MindFormal.currentGain I.drift u s) *
              MindFormal.structuralBracket I.drift u q s i j) ∧
        ∀ (k : Fin N ⊕ Fin N × Fin n × T ⊕ Fin N × Λ),
          MindFormal.assembledDrift (I.withRates M2 I.η).drift u q s (Sum.inr k) =
            MindFormal.assembledDrift I.drift u q s (Sum.inr k) :=
  @MindFormal.gain_write_change N n T Λ _inst J I M2 u q s

/-- 18.11; ORDER L32. P: I,A are any admitted instance and admission, u,q,s its full
input/pulse/state and j the selected receiver. E: hu is nonnegative received input and hq sets
its pulse to zero. The source compares replacing that pulse by one and gives its direct
structural-row term and complete share change. This is entry-only, narrower than the arbitrary
receiver-drive partial in section 4: an isolated zero-to-one native-pulse change is the only
drive change stated. Named parameters and hypotheses: `N`, `n`, `T`, `Λ`, `_inst`, `J`,
`_inst_1`, `_inst_2`, `I`, `A`, `u`, `q`, `s`, `j`, `hu`, `hq`. Existing source:
attention_pulse_change. -/
@[clause "18.11"]
theorem result_18_11_drive_partial
    {N n : ℕ} {T : Type u_1} {Λ : Type u_2} [_inst : Fintype Λ] {J : Type u_3}
      [_inst_1 : Fintype T] [_inst_2 : Fintype J] {I : MindFormal.EquationInstance N n T Λ J}
      (A : MindFormal.InstanceAdmission I) (u q : Fin N → ℝ) (s : MindFormal.MindState (Fin N) n T Λ) (j : Fin N)
      (hu : OfNat.ofNat 0 ≤ u j) (hq : q j = OfNat.ofNat 0) :
    have q' : (a : Fin N) → ℝ := Function.update q j (OfNat.ofNat 1);
      have J0 : (i : Fin N) → ℝ := MindFormal.assembledInputs I.drift u q s;
      have J1 : (i : Fin N) → ℝ := MindFormal.assembledInputs I.drift u q' s;
      have P : ℝ := MindFormal.pool I.activity.σ J0;
      have Δψ : ℝ := J1 j - J0 j;
      have Δe : ℝ :=
        I.drive (u j) (OfNat.ofNat 1) (MindFormal.mindValue s j) - I.drive (u j) (OfNat.ofNat 0) (MindFormal.mindValue s j);
      OfNat.ofNat 0 < Δe ∧
        OfNat.ofNat 0 ≤ Δψ ∧
          (∀ (k : Fin N), k ≠ j → J1 k = J0 k) ∧
            MindFormal.pool I.activity.σ J1 = P + Δψ ∧
              J1 j / MindFormal.pool I.activity.σ J1 - J0 j / P = (P - J0 j) * Δψ / (P * (P + Δψ)) ∧
                (∀ (i : Fin N), i ≠ j → J1 i / MindFormal.pool I.activity.σ J1 - J0 i / P = -(J0 i * Δψ) / (P * (P + Δψ))) ∧
                  MindFormal.normalizedTarget I.activity.σ I.activity.g J0 j ≤
                      MindFormal.normalizedTarget I.activity.σ I.activity.g J1 j ∧
                    (∀ (i : Fin N),
                        i ≠ j →
                          MindFormal.normalizedTarget I.activity.σ I.activity.g J1 i ≤
                            MindFormal.normalizedTarget I.activity.σ I.activity.g J0 i) ∧
                      (∀ (h : Fin N),
                          MindFormal.assembledDrift I.drift u q' s (Sum.inl (j, h)) -
                              MindFormal.assembledDrift I.drift u q s (Sum.inl (j, h)) =
                            MindFormal.currentGain I.drift u s * (OfNat.ofNat 1 - I.β) *
                                I.presence (MindFormal.mindTrace s h) *
                              Δe) ∧
                        ∀ (i h : Fin N),
                          i ≠ j →
                            MindFormal.assembledDrift I.drift u q' s (Sum.inl (i, h)) =
                              MindFormal.assembledDrift I.drift u q s (Sum.inl (i, h)) :=
  @MindFormal.attention_pulse_change N n T Λ _inst J _inst_1 _inst_2 I A u q s j hu hq

/-- 18.11; ORDER L32. P: E,omega,t specify any trader's own-noise state, uprime a compared received
input and i,b,a the value coordinate. The primary-delivery vector difference enters the complete
nonlinear residual response with actual presence and kind rate. This local identity is
independent of the group solve and gives no unconditional accepted-price sign. Named parameters
and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`,
`ω`, `t`, `u'`, `i`, `b`, `a`. Existing source: Transactions.delivery_contribution_own. -/
@[clause "18.11" 23]
theorem result_18_11_delivery_partial
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ}
      {T : Type u_2} {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ) (u' : Fin N → ℝ) (i : Fin N) (b : Fin n) (a : T) :
    have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
      MindFormal.assembledDrift G.data u' (G.pulse t) (DFunLike.coe G.state t) (Sum.inr (Sum.inr (Sum.inl (i, b, a)))) -
          MindFormal.assembledDrift G.data (G.input t) (G.pulse t) (DFunLike.coe G.state t)
            (Sum.inr (Sum.inr (Sum.inl (i, b, a)))) =
        G.p t i * G.data.η b *
          (G.data.response
              (fun (b' : Fin n) =>
                MindFormal.assembledResidual G.data (G.input t) (DFunLike.coe G.state t) a b' +
                  (G.data.reward u' b' - G.data.reward (G.input t) b'))
              b -
            G.data.response (MindFormal.assembledResidual G.data (G.input t) (DFunLike.coe G.state t) a) b) :=
  @MindFormal.Transactions.delivery_contribution_own Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω t u' i b a

/-- 18.11; ORDER L32. P: E,omega,t are any trader's actual own-noise state; arrive,depart are
labels. E: hne,harrive,hdepart give a distinct arriving zero pulse and departing unit pulse. The
direct handoff comparison retains both pulse changes and the full pool, including the unchanged
rows. It is a same-state comparison, with no frozen future trajectory or universal price
direction. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`,
`_inst_2`, `_inst_3`, `E`, `ω`, `t`, `arrive`, `depart`, `hne`, `harrive`, `hdepart`. Existing
source: Transactions.pulse_handoff_own. -/
@[clause "18.11" 24]
theorem result_18_11_attention_partial
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (t : NNReal) (arrive depart : Fin N) (hne : arrive ≠ depart)
      (harrive : (E.supportHistory ω).pulse t.toReal arrive = OfNat.ofNat 0)
      (hdepart : (E.supportHistory ω).pulse t.toReal depart = OfNat.ofNat 1) :
    have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
      have q' : (a : Fin N) → ℝ :=
        Function.update (Function.update (G.pulse t.toReal) depart (OfNat.ofNat 0)) arrive (OfNat.ofNat 1);
      have z : (i : Fin N) → ℝ := G.J t.toReal;
      have z' : (i : Fin N) → ℝ := MindFormal.assembledInputs G.data (G.input t.toReal) q' (DFunLike.coe G.state t.toReal);
      z arrive / MindFormal.pool G.data.activity.σ z ≤ z' arrive / MindFormal.pool G.data.activity.σ z' ∧
        z' depart / MindFormal.pool G.data.activity.σ z' ≤ z depart / MindFormal.pool G.data.activity.σ z ∧
          ∀ (j : Fin N),
            j ≠ arrive →
              j ≠ depart →
                z' j / MindFormal.pool G.data.activity.σ z' - z j / MindFormal.pool G.data.activity.σ z =
                  -(z j * (MindFormal.pool G.data.activity.σ z' - MindFormal.pool G.data.activity.σ z)) /
                    (MindFormal.pool G.data.activity.σ z * MindFormal.pool G.data.activity.σ z') :=
  @MindFormal.Transactions.pulse_handoff_own Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω t arrive depart hne harrive hdepart


/-- 18.15; ORDER L36. P: mass,value are arbitrary finite masses and their represented prices. E: ht
makes their total nonzero. Their normalized variance equals the pairwise half-sum of squared
price differences. This algebra applies to any accepted law; identifying native masses is a
separate group obligation. Named parameters and hypotheses: `P`, `_inst`, `mass`, `value`, `ht`.
Existing source: ConditionalMassResponse.variance_half_sum.
L36: entry-only. The half-sum identity is only part of the positive-variance iff; it does not state the full necessity and sufficiency or stationary persistence. -/
@[clause "18.15"]
theorem result_18_15_half_sum_corner
    {P : Type u_1} [_inst : Fintype P] (mass value : P → ℝ)
      (ht : ∑ i : P, mass i ≠ OfNat.ofNat 0) :
    MindFormal.ConditionalMassResponse.variance mass value =
        OfNat.ofNat 1 / OfNat.ofNat 2 *
          ∑ i : P, ∑ j : P, (mass i / ∑ k : P, mass k) * (mass j / ∑ k : P, mass k) * (value i - value j) ^ OfNat.ofNat 2 :=
  @MindFormal.ConditionalMassResponse.variance_half_sum P _inst mass value ht


/-- 18.15; ORDER L36. P: f is any finite mass family, df its derivative, a the parameter and value
the declared price read where present. E: hn is nonnegativity, hf the coordinate derivatives, ht
a nonzero total base mass and hi the positive individual mass where requested. Conclusion: the
conditional variance derivative is covariance of squared distance from the changing mean with
elasticity. Zero-mass derivative cancellation is proved in the source; these formulas concern
finite masses and have no group-noise scope restriction. Named parameters and hypotheses: `P`,
`_inst`, `f`, `df`, `value`, `a`, `hn`, `hf`, `ht`. Existing source:
ConditionalMassResponse.variance_covariance_derivative.
L36: the clause is the arbitrary finite accepted-mass response itself. No constant-loading group or native settling is a premise; all E holds are explicit above. -/
@[clause "18.15" 2]
theorem result_18_15_spread_response
    {P : Type u_1} [_inst : Fintype P] (f : ℝ → P → ℝ)
      (df value : P → ℝ) (a : ℝ) (hn : ∀ (t : ℝ) (i : P), OfNat.ofNat 0 ≤ f t i)
      (hf : ∀ (i : P), HasDerivAt (fun (t : ℝ) => f t i) (df i) a) (ht : ∑ i : P, f a i ≠ OfNat.ofNat 0) :
    HasDerivAt (fun (t : ℝ) => MindFormal.ConditionalMassResponse.variance (f t) value)
        (MindFormal.ConditionalMassResponse.covariance (f a)
          (fun (i : P) => (value i - MindFormal.ConditionalMassResponse.mean (f a) value) ^ OfNat.ofNat 2) fun (i : P) =>
          df i / f a i)
        a :=
  @MindFormal.ConditionalMassResponse.variance_covariance_derivative P _inst f df value a hn hf ht

end
end MindFormal


/-! ORDER L51: learned refusal, delay, inference and approval. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open Transactions MarketLearning MarketWelfare ItoFiltration
open scoped BigOperators NNReal ENNReal Topology
attribute [local instance] Classical.propDecidable
universe u_1 u_2 u_3 u_4
local instance L51_groundProbability {Ω : Type u_1} [MeasurableSpace Ω]
    {N n : ℕ} {T : Type u_2} {Λ : Type u_3} {J : Type u_4}
    [Fintype T] [Fintype Λ] [Fintype J] (E : StateExperiment Ω N n T Λ J) :
    IsProbabilityMeasure E.ground.μ := E.ground.probability

set_option maxHeartbeats 2000000 in
-- The explicit dependent source type is checked again at this public declaration.
/-- 18.18; ORDER L51. Equation 1.2 subtracts the computed curriculum's constant modes and bounds the
signed actual residual by activity plus twice each separately weighted complete bank error,
keeping unequal kind rates and all query writes. P (primitive data and question): `N`, `T`, `Λ`,
`G`, `a`, `i`, `j`, `tau`, `amplitude`, `coefficient`, `attenuation`, `rp`, `rm`, `avgp`,
`avgm`, `gp`, `gm`, `dip`, `djp`, `dim`, `djm`, `H`, `Ex`, `Evp`, `Evm`. E (standing domain,
named reference holds and complete controls): `_hgp`, `_hgm`, `_hx`, `_hp`, `_hm`, `_hne`.
Anonymous type, finite, measurable and probability instances are P. U: none. Proof:
`MarketLearning.learned_contrast`. Details: L51.md. -/
@[clause "18.18" 3]
theorem result_18_18_learned_two_kind_contrast_L51 :
∀ 
  {N : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (G : PhysicalGlobalData N 2 T Λ) (a : T) (i j : Fin N)
    (tau amplitude coefficient attenuation rp rm avgp avgm gp gm dip djp dim djm H : ℝ)
    {Ex Evp Evm : ℝ} (_hgp : 0 ≤ gp) (_hgm : 0 ≤ gm)
    (_hx : |G.x H i - G.x H j| ≤ Ex)
    (_hp : ∀ k ∈ ({i,j} : Set (Fin N)), |G.v H k 0 a -
      acquiredBank tau amplitude coefficient attenuation rp avgp
        (if k = i then dip else djp) H| ≤ Evp)
    (_hm : ∀ k ∈ ({i,j} : Set (Fin N)), |G.v H k 1 a -
      acquiredBank tau amplitude coefficient attenuation rm avgm
        (if k = i then dim else djm) H| ≤ Evm) (_hne : i ≠ j),
  let leading := gp * contrastGain tau amplitude coefficient attenuation rp H * (dip - djp) -
      gm * contrastGain tau amplitude coefficient attenuation rm H * (dim - djm)
    let actual := G.x H i - G.x H j + gp * (G.v H i 0 a - G.v H j 0 a) -
      gm * (G.v H i 1 a - G.v H j 1 a)
    |actual - leading| ≤ Ex + 2 * gp * Evp + 2 * gm * Evm :=
  @MarketLearning.learned_contrast

set_option maxHeartbeats 2000000 in
-- The explicit dependent source type is checked again at this public declaration.
/-- 18.18; ORDER L51. Equation 1.3 is necessary and sufficient on the entire declared tested span,
including proper subspaces: the difference of the two linear functionals vanishes there. P
(primitive data and question): `V`, `ap`, `am`, `scale`, `wp`, `wm`. E (standing domain, named
reference holds and complete controls): none beyond the declared primitive domain. Anonymous
type, finite, measurable and probability instances are P. U: none. Proof:
`MarketLearning.monetary_calibration_iff`. Details: L51.md. -/
@[clause "18.18" 4]
theorem result_18_18_monetary_calibration_iff_L51 :
∀ 
  {V : Set (ℝ × ℝ)} (ap am scale wp wm : ℝ),
  (∀ v ∈ V, ap * v.1 - am * v.2 = scale * (wp * v.1 - wm * v.2)) ↔
      ∀ v ∈ V, (ap - scale * wp) * v.1 + (-am + scale * wm) * v.2 = 0 :=
  @MarketLearning.monetary_calibration_iff

set_option maxHeartbeats 2000000 in
-- The explicit dependent source type is checked again at this public declaration.
/-- 18.18; ORDER L51. On the full two-dimensional contrast span, the necessary and sufficient
calibration is the separate equality of both oriented kind coefficients to the declared money
scale. P (primitive data and question): `ap`, `am`, `scale`, `wp`, `wm`. E (standing domain,
named reference holds and complete controls): none beyond the declared primitive domain.
Anonymous type, finite, measurable and probability instances are P. U: none. Proof:
`MarketLearning.two_dimensional_calibration`. Details: L51.md. -/
@[clause "18.18" 4]
theorem result_18_18_full_span_calibration_L51 :
∀ 
  (ap am scale wp wm : ℝ),
  (∀ x y, ap * x - am * y = scale * (wp * x - wm * y)) ↔
      ap = scale * wp ∧ am = scale * wm :=
  @MarketLearning.two_dimensional_calibration

set_option maxHeartbeats 2000000 in
-- The explicit dependent source type is checked again at this public declaration.
/-- 18.18; ORDER L51. Retaining the original offer makes saving exactly its positive difference from
the new quote. Finite faithful averaging gives 1.4 and the complete scaled expected-saving-
minus-cost search and stop sign tests. P (primitive data and question): `Q`, `prob`, `quote`,
`price`, `cost`, `scale`. E (standing domain, named reference holds and complete controls):
`_hscale`. Anonymous type, finite, measurable and probability instances are P. U: none. Proof:
`MarketLearning.learned_search_score`. Details: L51.md. -/
@[clause "18.18" 5]
theorem result_18_18_reference_search_score_L51 :
∀ 
  {Q : Type*} [Fintype Q]
    (prob quote : Q → ℝ) (price cost scale : ℝ) (_hscale : 0 < scale),
  (∑ q, prob q * (price - min price (quote q))) = searchSaving prob quote price ∧
    (0 < scale * (searchSaving prob quote price - cost) ↔ cost < searchSaving prob quote price) ∧
    (scale * (searchSaving prob quote price - cost) < 0 ↔ searchSaving prob quote price < cost) :=
  @MarketLearning.learned_search_score

set_option maxHeartbeats 2000000 in
-- The explicit dependent source type is checked again at this public declaration.
/-- 18.18; ORDER L51. The computed separately rated curriculum gains compare delivered benefit and
cost. Full-state reference and mode/bracket controls derive the original native prefix and its
exact failure bill under strict learned consequence gaps. P (primitive data and question): `Ω`,
`_space`, `N`, `n`, `T`, `Λ`, `J`, `_ft`, `_fl`, `_fj`, `E`, `H`, `y`, `g`, `v`, `defect`, `f`,
`clearance`, `b`, `Q`, `L`, `entering`, `mode`, `comparison`, `epsilon`, `cap`, `c`, `K`,
`guardMod`, `scoreMod`, `lo`, `hi`, `winner`, `tau`, `amplitude`, `coefficient`, `attenuation`,
`rp`, `rm`, `training`, `gp`, `gm`, `benefit`, `cost`, `offset`. E (standing domain, named
reference holds and complete controls): `_hH`, `_hadapt`, `_hg`, `_hL`, `_he`, `_hm`, `_hc`,
`_hQ`, `_hb`, `_hpos`, `_hcapm`, `_hcap`, `_budget`, `_href`, `_hrefdriver`, `_hdefect`,
`_hstart`, `_hmodes`, `_hmode`, `_hlip`, `_hclose`, `_hyphys`, `_hgm`, `_hsm`, `_guardLip`,
`_scoreLip`, `_htimes`, `_hreleases`, `_before`, `_qualifies`, `_onWindow`, `_calibrated`,
`_gap`. Anonymous type, finite, measurable and probability instances are P. U: none. Proof:
`MarketLearning.curriculum_native_prefix`. Details: L51.md. -/
@[clause "18.18" 1 2 6]
theorem result_18_18_curriculum_native_decisions_L51 :
∀ {Ω : Type u_1} [_space : MeasurableSpace Ω] {N n : ℕ}
  {T : Type u_2} {Λ : Type u_3} {J : Type u_4}
  [_ft : Fintype T] [_fl : Fintype Λ] [_fj : Fintype J]
  (E : StateExperiment Ω N n T Λ J)
    {H : ℝ≥0} (_hH : H ≤ E.horizon)
    (y : Ω → C(ℝ≥0, MindState (Fin N) n T Λ))
    (_hadapt : StronglyAdapted E.ground.filtration (fun t z ↦ y z t))
    (g : Ω → ℝ → MindState (Fin N) n T Λ)
    (_hg : ∀ z, IntervalIntegrable (g z) volume 0 H)
    (v defect : Ω → C(HorizonTime H, MindState (Fin N) n T Λ))
    (f : CoordinateIndex (Fin N) n T Λ → J →
      Lp ℝ 2 (predMeasure E.ground.filtration E.ground.μ E.horizon))
    (clearance : ℝ≥0) (b Q : CoordinateIndex (Fin N) n T Λ → ℝ)
    {L entering mode comparison epsilon : ℝ}
    (_hL : 0 ≤ L) (_he : 0 ≤ entering) (_hm : 0 ≤ mode) (_hc : 0 ≤ comparison)
    (_hQ : ∀ c, 0 ≤ Q c) (_hb : ∀ c, 0 ≤ b c)
    (_hpos : ∀ c, Q c ≠ 0 → 0 < b c)
    (cap : Set Ω) (_hcapm : MeasurableSet cap)
    (_hcap : 1 - epsilon ≤ E.ground.μ.real cap)
    (_budget : ∀ z ∈ cap, ∀ c, comparisonBracket E (coordinateRead c) (f c)
      (comparisonExit E y clearance) H z ≤ ENNReal.ofReal (Q c))
    (_href : ∀ z ∈ cap, reflectedForcing H.coe_nonneg mindFloor (g z) (_hg z)
      (y z 0) (v z) = referenceRestriction H (y z))
    (_hrefdriver : ∀ z ∈ cap, ∀ t : HorizonTime H, ∀ c,
      v z t c = (haveI := E.ground.probability;
        itoVecCont E.ground.brownian E.horizon (f c) ⟨t, t.property.1⟩ z) + defect z t c)
    (_hdefect : ∀ z ∈ cap, ∀ t, ‖defect z t‖ ≤ comparison)
    (_hstart : ∀ z ∈ cap, ‖(E.supportHistory z).start.val - y z 0‖ ≤ entering)
    (_hmodes : ∀ z ∈ cap, IntervalIntegrable (fun s ↦
      ‖assembledDrift (E.supportHistory z).data
        (((E.supportHistory z).toFinite H).coupledInput s)
        (((E.supportHistory z).toFinite H).coupledMode s)
        ((referenceRestriction H (y z)).IccExtend H.coe_nonneg s) - g z s‖) volume 0 H)
    (_hmode : ∀ z ∈ cap, ∀ t : HorizonTime H, (∫ s in (0 : ℝ)..(t : ℝ),
      ‖assembledDrift (E.supportHistory z).data
        (((E.supportHistory z).toFinite H).coupledInput s)
        (((E.supportHistory z).toFinite H).coupledMode s)
        ((referenceRestriction H (y z)).IccExtend H.coe_nonneg s) - g z s‖) ≤ mode)
    (_hlip : ∀ z ∈ cap, ∀ t : HorizonTime H, ∀ x : MindState (Fin N) n T Λ,
      PhysicalMindState x → ‖x - referenceRestriction H (y z) t‖ ≤ clearance →
      ‖assembledDrift (E.supportHistory z).data
        (((E.supportHistory z).toFinite H).coupledInput t)
        (((E.supportHistory z).toFinite H).coupledMode t) x -
        assembledDrift (E.supportHistory z).data
          (((E.supportHistory z).toFinite H).coupledInput t)
          (((E.supportHistory z).toFinite H).coupledMode t)
          (referenceRestriction H (y z) t)‖ ≤ L * ‖x - referenceRestriction H (y z) t‖)
    (_hclose : transactionError H L entering ‖b‖ mode comparison < clearance)
    (_hyphys : ∀ z t, PhysicalMindState (y z t)) (c : Bool) (K : ℕ)
    (guardMod scoreMod : Fin N → ℝ)
    (_hgm : ∀ j, 0 ≤ guardMod j) (_hsm : ∀ j, 0 ≤ scoreMod j)
    (_guardLip : ∀ z ∈ cap, ∀ t ∈ Icc (0 : ℝ) H, ∀ x : PhysicalState N n T Λ,
      ‖x.val - y z t.toNNReal‖ ≤ clearance → ∀ j,
      |(E.supportHistory z).reads.guards c x j -
        (E.supportHistory z).reads.guards c ⟨y z t.toNNReal, _hyphys z _⟩ j| ≤
          guardMod j * ‖x.val - y z t.toNNReal‖)
    (_scoreLip : ∀ z ∈ cap, ∀ t ∈ Icc (0 : ℝ) H, ∀ x : PhysicalState N n T Λ,
      ‖x.val - y z t.toNNReal‖ ≤ clearance → ∀ j,
      |(E.supportHistory z).reads.scores c x j -
        (E.supportHistory z).reads.scores c ⟨y z t.toNNReal, _hyphys z _⟩ j| ≤
          scoreMod j * ‖x.val - y z t.toNNReal‖)
    (lo hi : Ω → ℕ → ℝ) (winner : Ω → ℕ → Fin N)
    (_htimes : ∀ z ∈ cap, ∀ k ≤ K, 0 ≤ lo z k ∧ lo z k ≤ hi z k ∧ hi z k ≤ H)
    (_hreleases : ∀ z ∈ cap, ∀ k ≤ K,
      windowRelease (hi z) ((E.supportHistory z).pause c) k ≤ hi z k)
    (_before : ∀ z ∈ cap, ∀ k ≤ K,
      ∀ t ∈ Ico (windowRelease (lo z) ((E.supportHistory z).pause c) k) (lo z k), ∀ j,
      (E.supportHistory z).reads.guards c ⟨y z t.toNNReal, _hyphys z _⟩ j +
        guardMod j * transactionError H L entering ‖b‖ mode comparison < 0)
    (_qualifies : ∀ z ∈ cap, ∀ k ≤ K,
      guardMod (winner z k) * transactionError H L entering ‖b‖ mode comparison ≤
        (E.supportHistory z).reads.guards c
          ⟨y z (hi z k).toNNReal, _hyphys z _⟩ (winner z k))
    (tau amplitude coefficient attenuation rp rm training gp gm : ℝ)
    (benefit cost : Ω → ℕ → Fin N → ℝ) (offset : Ω → ℕ → ℝ → ℝ)
    (_onWindow : ∀ z ∈ cap, ∀ k ≤ K, ∀ t ∈ Icc (lo z k) (hi z k),
      guardMod (winner z k) * transactionError H L entering ‖b‖ mode comparison ≤
        (E.supportHistory z).reads.guards c
          ⟨y z t.toNNReal, _hyphys z _⟩ (winner z k))
    (_calibrated : ∀ z ∈ cap, ∀ k ≤ K, ∀ t ∈ Icc (lo z k) (hi z k), ∀ j,
      (E.supportHistory z).reads.scores c ⟨y z t.toNNReal, _hyphys z _⟩ j =
        offset z k t + (fun z k j ↦ gp * contrastGain tau amplitude coefficient attenuation rp
          training * benefit z k j -
      gm * contrastGain tau amplitude coefficient attenuation rm training * cost z k j) z k j)
    (_gap : ∀ z ∈ cap, ∀ k ≤ K, ∀ j, j ≠ winner z k →
      (scoreMod j + scoreMod (winner z k)) *
        transactionError H L entering ‖b‖ mode comparison <
          (fun z k j ↦ gp * contrastGain tau amplitude coefficient attenuation rp training *
            benefit z k j -
      gm * contrastGain tau amplitude coefficient attenuation rm training * cost z k j) z k
        (winner z k) - (fun z k j ↦ gp * contrastGain tau amplitude coefficient attenuation rp
        training * benefit z k j -
      gm * contrastGain tau amplitude coefficient attenuation rm training * cost z k j) z k j),
  ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ cap ∧
      1 - min 1 (epsilon + ∑ j, bracketPrice (b j) (Q j)) ≤ E.ground.μ.real good ∧
      ∀ z ∈ good, ∀ k ≤ K, ∃ t ∈ Icc (lo z k) (hi z k),
        E.supportRecord H c k z = (t,Sum.inl (winner z k)) :=
  @MarketLearning.curriculum_native_prefix

set_option maxHeartbeats 2000000 in
-- The explicit dependent source type is checked again at this public declaration.
/-- 18.18; ORDER L51. The learned expected saving versus fee determines the initial search/stop
code when both options are represented. Each later winner pays strictly less than every
represented rival. The complete original native prefix realizes these derived codes under all
moving-state, return and noise controls. P (primitive data and question): `Ω`, `_space`, `N`,
`n`, `T`, `Λ`, `J`, `_ft`, `_fl`, `_fj`, `E`, `H`, `y`, `g`, `v`, `defect`, `f`, `clearance`,
`b`, `Q`, `L`, `entering`, `mode`, `comparison`, `epsilon`, `cap`, `c`, `K`, `guardMod`,
`scoreMod`, `lo`, `hi`, `winner`, `Quotes`, `prob`, `quote`, `price`, `fee`, `searchCode`,
`paidQuote`, `scale`, `offset`. E (standing domain, named reference holds and complete
controls): `_hH`, `_hadapt`, `_hg`, `_hL`, `_he`, `_hm`, `_hc`, `_hQ`, `_hb`, `_hpos`,
`_hcapm`, `_hcap`, `_budget`, `_href`, `_hrefdriver`, `_hdefect`, `_hstart`, `_hmodes`,
`_hmode`, `_hlip`, `_hclose`, `_hyphys`, `_hgm`, `_hsm`, `_guardLip`, `_scoreLip`, `_htimes`,
`_hreleases`, `_before`, `_qualifies`, `_hscale`, `_onWindow`, `_calibrated`, `_gap`.
Anonymous type, finite, measurable and probability instances are P. U: none. Proof:
`MarketLearning.search_native_prefix`. Details: L51.md. -/
@[clause "18.18" 1 6]
theorem result_18_18_learned_search_native_L51 :
∀ {Ω : Type u_1} [_space : MeasurableSpace Ω] {N n : ℕ}
  {T : Type u_2} {Λ : Type u_3} {J : Type u_4}
  [_ft : Fintype T] [_fl : Fintype Λ] [_fj : Fintype J] (E : StateExperiment Ω N n T Λ J)
    {H : ℝ≥0} (_hH : H ≤ E.horizon)
    (y : Ω → C(ℝ≥0, MindState (Fin N) n T Λ))
    (_hadapt : StronglyAdapted E.ground.filtration (fun t z ↦ y z t))
    (g : Ω → ℝ → MindState (Fin N) n T Λ)
    (_hg : ∀ z, IntervalIntegrable (g z) volume 0 H)
    (v defect : Ω → C(HorizonTime H, MindState (Fin N) n T Λ))
    (f : CoordinateIndex (Fin N) n T Λ → J →
      Lp ℝ 2 (predMeasure E.ground.filtration E.ground.μ E.horizon))
    (clearance : ℝ≥0) (b Q : CoordinateIndex (Fin N) n T Λ → ℝ)
    {L entering mode comparison epsilon : ℝ}
    (_hL : 0 ≤ L) (_he : 0 ≤ entering) (_hm : 0 ≤ mode) (_hc : 0 ≤ comparison)
    (_hQ : ∀ c, 0 ≤ Q c) (_hb : ∀ c, 0 ≤ b c)
    (_hpos : ∀ c, Q c ≠ 0 → 0 < b c)
    (cap : Set Ω) (_hcapm : MeasurableSet cap)
    (_hcap : 1 - epsilon ≤ E.ground.μ.real cap)
    (_budget : ∀ z ∈ cap, ∀ c, comparisonBracket E (coordinateRead c) (f c)
      (comparisonExit E y clearance) H z ≤ ENNReal.ofReal (Q c))
    (_href : ∀ z ∈ cap, reflectedForcing H.coe_nonneg mindFloor (g z) (_hg z)
      (y z 0) (v z) = referenceRestriction H (y z))
    (_hrefdriver : ∀ z ∈ cap, ∀ t : HorizonTime H, ∀ c,
      v z t c = (haveI := E.ground.probability;
        itoVecCont E.ground.brownian E.horizon (f c) ⟨t, t.property.1⟩ z) + defect z t c)
    (_hdefect : ∀ z ∈ cap, ∀ t, ‖defect z t‖ ≤ comparison)
    (_hstart : ∀ z ∈ cap, ‖(E.supportHistory z).start.val - y z 0‖ ≤ entering)
    (_hmodes : ∀ z ∈ cap, IntervalIntegrable (fun s ↦
      ‖assembledDrift (E.supportHistory z).data
        (((E.supportHistory z).toFinite H).coupledInput s)
        (((E.supportHistory z).toFinite H).coupledMode s)
        ((referenceRestriction H (y z)).IccExtend H.coe_nonneg s) - g z s‖) volume 0 H)
    (_hmode : ∀ z ∈ cap, ∀ t : HorizonTime H, (∫ s in (0 : ℝ)..(t : ℝ),
      ‖assembledDrift (E.supportHistory z).data
        (((E.supportHistory z).toFinite H).coupledInput s)
        (((E.supportHistory z).toFinite H).coupledMode s)
        ((referenceRestriction H (y z)).IccExtend H.coe_nonneg s) - g z s‖) ≤ mode)
    (_hlip : ∀ z ∈ cap, ∀ t : HorizonTime H, ∀ x : MindState (Fin N) n T Λ,
      PhysicalMindState x → ‖x - referenceRestriction H (y z) t‖ ≤ clearance →
      ‖assembledDrift (E.supportHistory z).data
        (((E.supportHistory z).toFinite H).coupledInput t)
        (((E.supportHistory z).toFinite H).coupledMode t) x -
        assembledDrift (E.supportHistory z).data
          (((E.supportHistory z).toFinite H).coupledInput t)
          (((E.supportHistory z).toFinite H).coupledMode t)
          (referenceRestriction H (y z) t)‖ ≤ L * ‖x - referenceRestriction H (y z) t‖)
    (_hclose : transactionError H L entering ‖b‖ mode comparison < clearance)
    (_hyphys : ∀ z t, PhysicalMindState (y z t)) (c : Bool) (K : ℕ)
    (guardMod scoreMod : Fin N → ℝ)
    (_hgm : ∀ j, 0 ≤ guardMod j) (_hsm : ∀ j, 0 ≤ scoreMod j)
    (_guardLip : ∀ z ∈ cap, ∀ t ∈ Icc (0 : ℝ) H, ∀ x : PhysicalState N n T Λ,
      ‖x.val - y z t.toNNReal‖ ≤ clearance → ∀ j,
      |(E.supportHistory z).reads.guards c x j -
        (E.supportHistory z).reads.guards c ⟨y z t.toNNReal, _hyphys z _⟩ j| ≤
          guardMod j * ‖x.val - y z t.toNNReal‖)
    (_scoreLip : ∀ z ∈ cap, ∀ t ∈ Icc (0 : ℝ) H, ∀ x : PhysicalState N n T Λ,
      ‖x.val - y z t.toNNReal‖ ≤ clearance → ∀ j,
      |(E.supportHistory z).reads.scores c x j -
        (E.supportHistory z).reads.scores c ⟨y z t.toNNReal, _hyphys z _⟩ j| ≤
          scoreMod j * ‖x.val - y z t.toNNReal‖)
    (lo hi : Ω → ℕ → ℝ) (winner : Ω → ℕ → Fin N)
    (_htimes : ∀ z ∈ cap, ∀ k ≤ K, 0 ≤ lo z k ∧ lo z k ≤ hi z k ∧ hi z k ≤ H)
    (_hreleases : ∀ z ∈ cap, ∀ k ≤ K,
      windowRelease (hi z) ((E.supportHistory z).pause c) k ≤ hi z k)
    (_before : ∀ z ∈ cap, ∀ k ≤ K,
      ∀ t ∈ Ico (windowRelease (lo z) ((E.supportHistory z).pause c) k) (lo z k), ∀ j,
      (E.supportHistory z).reads.guards c ⟨y z t.toNNReal, _hyphys z _⟩ j +
        guardMod j * transactionError H L entering ‖b‖ mode comparison < 0)
    (_qualifies : ∀ z ∈ cap, ∀ k ≤ K,
      guardMod (winner z k) * transactionError H L entering ‖b‖ mode comparison ≤
        (E.supportHistory z).reads.guards c
          ⟨y z (hi z k).toNNReal, _hyphys z _⟩ (winner z k))
    {Quotes : Type*} [Fintype Quotes]
    (prob quote : Ω → ℕ → Quotes → ℝ) (price fee : Ω → ℕ → ℝ)
    (searchCode : Fin N → Bool) (paidQuote : Ω → ℕ → Fin N → ℝ) (scale : ℝ)
    (_hscale : 0 < scale) (offset : Ω → ℕ → ℝ → ℝ)
    (_onWindow : ∀ z ∈ cap, ∀ k ≤ K, ∀ t ∈ Icc (lo z k) (hi z k),
      guardMod (winner z k) * transactionError H L entering ‖b‖ mode comparison ≤
        (E.supportHistory z).reads.guards c
          ⟨y z t.toNNReal, _hyphys z _⟩ (winner z k))
    (_calibrated : ∀ z ∈ cap, ∀ k ≤ K, ∀ t ∈ Icc (lo z k) (hi z k), ∀ j,
      (E.supportHistory z).reads.scores c ⟨y z t.toNNReal, _hyphys z _⟩ j =
        offset z k t + (fun z k j ↦ if k = 0 then (if searchCode j then
      scale * (searchSaving (prob z k) (quote z k) (price z k) - fee z k) else 0)
      else -scale * paidQuote z k j) z k j)
    (_gap : ∀ z ∈ cap, ∀ k ≤ K, ∀ j, j ≠ winner z k →
      (scoreMod j + scoreMod (winner z k)) *
        transactionError H L entering ‖b‖ mode comparison <
          (fun z k j ↦ if k = 0 then (if searchCode j then
      scale * (searchSaving (prob z k) (quote z k) (price z k) - fee z k) else 0)
      else -scale * paidQuote z k j) z k (winner z k) - (fun z k j ↦ if k = 0 then (if searchCode
        j then
      scale * (searchSaving (prob z k) (quote z k) (price z k) - fee z k) else 0)
      else -scale * paidQuote z k j) z k j),
    (∀ z ∈ cap, ∀ s t : Fin N, searchCode s = true → searchCode t = false →
      (fee z 0 < searchSaving (prob z 0) (quote z 0) (price z 0) →
        searchCode (winner z 0) = true) ∧
      (searchSaving (prob z 0) (quote z 0) (price z 0) < fee z 0 →
        searchCode (winner z 0) = false)) ∧
    (∀ z ∈ cap, ∀ k ≤ K, 0 < k → ∀ j, j ≠ winner z k →
      paidQuote z k (winner z k) < paidQuote z k j) ∧
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ cap ∧
      1 - min 1 (epsilon + ∑ j, bracketPrice (b j) (Q j)) ≤ E.ground.μ.real good ∧
      ∀ z ∈ good, ∀ k ≤ K, ∃ t ∈ Icc (lo z k) (hi z k),
        E.supportRecord H c k z = (t,Sum.inl (winner z k)) :=
  @MarketLearning.search_native_prefix

set_option maxHeartbeats 2000000 in
-- The explicit dependent source type is checked again at this public declaration.
/-- 18.18; ORDER L51. The received price/history conditional redemption comparison has buy, sell and
abstention codes. Its strict complete margins derive the actual native decisions under all
continuing writes, focus and returned input. P (primitive data and question): `Ω`, `_space`,
`N`, `n`, `T`, `Λ`, `J`, `_ft`, `_fl`, `_fj`, `E`, `H`, `y`, `g`, `v`, `defect`, `f`,
`clearance`, `b`, `Q`, `L`, `entering`, `mode`, `comparison`, `epsilon`, `cap`, `c`, `K`,
`guardMod`, `scoreMod`, `lo`, `hi`, `winner`, `mean`, `price`, `tradeCode`, `scale`, `offset`. E
(standing domain, named reference holds and complete controls): `_hH`, `_hadapt`, `_hg`, `_hL`,
`_he`, `_hm`, `_hc`, `_hQ`, `_hb`, `_hpos`, `_hcapm`, `_hcap`, `_budget`, `_href`,
`_hrefdriver`, `_hdefect`, `_hstart`, `_hmodes`, `_hmode`, `_hlip`, `_hclose`, `_hyphys`,
`_hgm`, `_hsm`, `_guardLip`, `_scoreLip`, `_htimes`, `_hreleases`, `_before`, `_qualifies`,
`_onWindow`, `_calibrated`, `_gap`. Anonymous type, finite, measurable and probability instances
are P. U: none. Proof: `MarketLearning.trade_native_prefix`. Details: L51.md. -/
@[clause "18.18" 2 6]
theorem result_18_18_learned_inference_native_L51 :
∀ {Ω : Type u_1} [_space : MeasurableSpace Ω] {N n : ℕ}
  {T : Type u_2} {Λ : Type u_3} {J : Type u_4}
  [_ft : Fintype T] [_fl : Fintype Λ] [_fj : Fintype J]
  (E : StateExperiment Ω N n T Λ J)
    {H : ℝ≥0} (_hH : H ≤ E.horizon)
    (y : Ω → C(ℝ≥0, MindState (Fin N) n T Λ))
    (_hadapt : StronglyAdapted E.ground.filtration (fun t z ↦ y z t))
    (g : Ω → ℝ → MindState (Fin N) n T Λ)
    (_hg : ∀ z, IntervalIntegrable (g z) volume 0 H)
    (v defect : Ω → C(HorizonTime H, MindState (Fin N) n T Λ))
    (f : CoordinateIndex (Fin N) n T Λ → J →
      Lp ℝ 2 (predMeasure E.ground.filtration E.ground.μ E.horizon))
    (clearance : ℝ≥0) (b Q : CoordinateIndex (Fin N) n T Λ → ℝ)
    {L entering mode comparison epsilon : ℝ}
    (_hL : 0 ≤ L) (_he : 0 ≤ entering) (_hm : 0 ≤ mode) (_hc : 0 ≤ comparison)
    (_hQ : ∀ c, 0 ≤ Q c) (_hb : ∀ c, 0 ≤ b c)
    (_hpos : ∀ c, Q c ≠ 0 → 0 < b c)
    (cap : Set Ω) (_hcapm : MeasurableSet cap)
    (_hcap : 1 - epsilon ≤ E.ground.μ.real cap)
    (_budget : ∀ z ∈ cap, ∀ c, comparisonBracket E (coordinateRead c) (f c)
      (comparisonExit E y clearance) H z ≤ ENNReal.ofReal (Q c))
    (_href : ∀ z ∈ cap, reflectedForcing H.coe_nonneg mindFloor (g z) (_hg z)
      (y z 0) (v z) = referenceRestriction H (y z))
    (_hrefdriver : ∀ z ∈ cap, ∀ t : HorizonTime H, ∀ c,
      v z t c = (haveI := E.ground.probability;
        itoVecCont E.ground.brownian E.horizon (f c) ⟨t, t.property.1⟩ z) + defect z t c)
    (_hdefect : ∀ z ∈ cap, ∀ t, ‖defect z t‖ ≤ comparison)
    (_hstart : ∀ z ∈ cap, ‖(E.supportHistory z).start.val - y z 0‖ ≤ entering)
    (_hmodes : ∀ z ∈ cap, IntervalIntegrable (fun s ↦
      ‖assembledDrift (E.supportHistory z).data
        (((E.supportHistory z).toFinite H).coupledInput s)
        (((E.supportHistory z).toFinite H).coupledMode s)
        ((referenceRestriction H (y z)).IccExtend H.coe_nonneg s) - g z s‖) volume 0 H)
    (_hmode : ∀ z ∈ cap, ∀ t : HorizonTime H, (∫ s in (0 : ℝ)..(t : ℝ),
      ‖assembledDrift (E.supportHistory z).data
        (((E.supportHistory z).toFinite H).coupledInput s)
        (((E.supportHistory z).toFinite H).coupledMode s)
        ((referenceRestriction H (y z)).IccExtend H.coe_nonneg s) - g z s‖) ≤ mode)
    (_hlip : ∀ z ∈ cap, ∀ t : HorizonTime H, ∀ x : MindState (Fin N) n T Λ,
      PhysicalMindState x → ‖x - referenceRestriction H (y z) t‖ ≤ clearance →
      ‖assembledDrift (E.supportHistory z).data
        (((E.supportHistory z).toFinite H).coupledInput t)
        (((E.supportHistory z).toFinite H).coupledMode t) x -
        assembledDrift (E.supportHistory z).data
          (((E.supportHistory z).toFinite H).coupledInput t)
          (((E.supportHistory z).toFinite H).coupledMode t)
          (referenceRestriction H (y z) t)‖ ≤ L * ‖x - referenceRestriction H (y z) t‖)
    (_hclose : transactionError H L entering ‖b‖ mode comparison < clearance)
    (_hyphys : ∀ z t, PhysicalMindState (y z t)) (c : Bool) (K : ℕ)
    (guardMod scoreMod : Fin N → ℝ)
    (_hgm : ∀ j, 0 ≤ guardMod j) (_hsm : ∀ j, 0 ≤ scoreMod j)
    (_guardLip : ∀ z ∈ cap, ∀ t ∈ Icc (0 : ℝ) H, ∀ x : PhysicalState N n T Λ,
      ‖x.val - y z t.toNNReal‖ ≤ clearance → ∀ j,
      |(E.supportHistory z).reads.guards c x j -
        (E.supportHistory z).reads.guards c ⟨y z t.toNNReal, _hyphys z _⟩ j| ≤
          guardMod j * ‖x.val - y z t.toNNReal‖)
    (_scoreLip : ∀ z ∈ cap, ∀ t ∈ Icc (0 : ℝ) H, ∀ x : PhysicalState N n T Λ,
      ‖x.val - y z t.toNNReal‖ ≤ clearance → ∀ j,
      |(E.supportHistory z).reads.scores c x j -
        (E.supportHistory z).reads.scores c ⟨y z t.toNNReal, _hyphys z _⟩ j| ≤
          scoreMod j * ‖x.val - y z t.toNNReal‖)
    (lo hi : Ω → ℕ → ℝ) (winner : Ω → ℕ → Fin N)
    (_htimes : ∀ z ∈ cap, ∀ k ≤ K, 0 ≤ lo z k ∧ lo z k ≤ hi z k ∧ hi z k ≤ H)
    (_hreleases : ∀ z ∈ cap, ∀ k ≤ K,
      windowRelease (hi z) ((E.supportHistory z).pause c) k ≤ hi z k)
    (_before : ∀ z ∈ cap, ∀ k ≤ K,
      ∀ t ∈ Ico (windowRelease (lo z) ((E.supportHistory z).pause c) k) (lo z k), ∀ j,
      (E.supportHistory z).reads.guards c ⟨y z t.toNNReal, _hyphys z _⟩ j +
        guardMod j * transactionError H L entering ‖b‖ mode comparison < 0)
    (_qualifies : ∀ z ∈ cap, ∀ k ≤ K,
      guardMod (winner z k) * transactionError H L entering ‖b‖ mode comparison ≤
        (E.supportHistory z).reads.guards c
          ⟨y z (hi z k).toNNReal, _hyphys z _⟩ (winner z k))
    (mean price : Ω → ℕ → ℝ) (tradeCode : Fin N → Fin 3) (scale : ℝ) (offset : Ω → ℕ → ℝ → ℝ)
    (_onWindow : ∀ z ∈ cap, ∀ k ≤ K, ∀ t ∈ Icc (lo z k) (hi z k),
      guardMod (winner z k) * transactionError H L entering ‖b‖ mode comparison ≤
        (E.supportHistory z).reads.guards c
          ⟨y z t.toNNReal, _hyphys z _⟩ (winner z k))
    (_calibrated : ∀ z ∈ cap, ∀ k ≤ K, ∀ t ∈ Icc (lo z k) (hi z k), ∀ j,
      (E.supportHistory z).reads.scores c ⟨y z t.toNNReal, _hyphys z _⟩ j =
        offset z k t + (fun z k j ↦ if tradeCode j = 0 then scale * (mean z k - price z k)
      else if tradeCode j = 1 then -scale * (mean z k - price z k) else 0) z k j)
    (_gap : ∀ z ∈ cap, ∀ k ≤ K, ∀ j, j ≠ winner z k →
      (scoreMod j + scoreMod (winner z k)) *
        transactionError H L entering ‖b‖ mode comparison <
          (fun z k j ↦ if tradeCode j = 0 then scale * (mean z k - price z k)
      else if tradeCode j = 1 then -scale * (mean z k - price z k) else 0) z k (winner z k) -
        (fun z k j ↦ if tradeCode j = 0 then scale * (mean z k - price z k)
      else if tradeCode j = 1 then -scale * (mean z k - price z k) else 0) z k j),
  ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ cap ∧
      1 - min 1 (epsilon + ∑ j, bracketPrice (b j) (Q j)) ≤ E.ground.μ.real good ∧
      ∀ z ∈ good, ∀ k ≤ K, ∃ t ∈ Icc (lo z k) (hi z k),
        E.supportRecord H c k z = (t,Sum.inl (winner z k)) :=
  @MarketLearning.trade_native_prefix

set_option maxHeartbeats 2000000 in
-- The explicit dependent source type is checked again at this public declaration.
/-- 18.18; ORDER L51. The signed residual retains its exact decision error bound. A complete strict
gap preserves both signs, while a sufficiently adverse residual reverses the leading decision;
failure of a margin alone asserts no reversal. P (primitive data and question): `leading`,
`residual`, `allowance`. E (standing domain, named reference holds and complete controls):
`_he`. Anonymous type, finite, measurable and probability instances are P. U: none. Proof:
`MarketLearning.residual_decision`. Details: L51.md. -/
@[clause "18.18" 7]
theorem result_18_18_signed_residual_decision_L51 :
∀ 
  (leading residual allowance : ℝ) (_he : |residual| ≤ allowance),
  |(leading + residual) - leading| ≤ allowance ∧
    (allowance < |leading| → (0 < leading + residual ↔ 0 < leading) ∧
      (leading + residual < 0 ↔ leading < 0)) ∧
    (residual < -leading → leading + residual < 0) ∧
    (-leading < residual → 0 < leading + residual) :=
  @MarketLearning.residual_decision

set_option maxHeartbeats 2000000 in
-- The explicit dependent source type is checked again at this public declaration.
/-- 18.18; ORDER L51. A received public record omits the clue coordinate but its sampled redemption
mean changes the acquired bank when the computed difference clears both complete native bank
errors. No unobserved clue is handed to the mind. P (primitive data and question): `Ω`, `N`,
`n`, `T`, `Λ`, `J`, `R`, `O`, `E`, `z`, `a`, `b`, `weight`, `redemption`, `r0`, `r1`, `i`, `j`,
`tau`, `amplitude`, `coefficient`, `attenuation`, `rate`, `average`, `H`, `error`. E (standing
domain, named reference holds and complete controls): `_errorI`, `_errorJ`, `_margin`. Anonymous
type, finite, measurable and probability instances are P. U: none. Proof:
`MarketLearning.record_changes_learning`. Details: L51.md. -/
@[clause "18.18" 8]
theorem result_18_18_record_changes_expectation_L51 :
∀ 
  {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ}
    {T Λ J R O : Type*} [Fintype T] [Fintype Λ] [Fintype J] [Fintype O]
    (E : StateExperiment Ω N n T Λ J) (z : Ω) (a : T) (b : Fin n)
    (weight : R → Bool → O → ℝ) (redemption : O → ℝ)
    (r0 r1 : R) (i j : Fin N)
    (tau amplitude coefficient attenuation rate average H error : ℝ)
    (_errorI : |(E.supportHistory z).v H i b a -
      acquiredBank tau amplitude coefficient attenuation rate average
        (recordMean weight redemption r1) H| ≤ error)
    (_errorJ : |(E.supportHistory z).v H j b a -
      acquiredBank tau amplitude coefficient attenuation rate average
        (recordMean weight redemption r0) H| ≤ error)
    (_margin : 2 * error < contrastGain tau amplitude coefficient attenuation rate H *
      (recordMean weight redemption r1 - recordMean weight redemption r0)),
  (∀ r : R, Prod.fst (r,false) = Prod.fst (r,true)) ∧
      (E.supportHistory z).v H j b a < (E.supportHistory z).v H i b a :=
  @MarketLearning.record_changes_learning

set_option maxHeartbeats 2000000 in
-- The explicit dependent source type is checked again at this public declaration.
/-- 18.18; ORDER L51. Both clue means come from one received joint table. Criterion 1.6 and complete
reference/native margins derive the history-following coded response in each original clue-
conditioned continuation, with separate finite failure bills. P (primitive data and question):
`Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `chosen`, `H`, `y`,
`g`, `v`, `defect`, `f`, `clearance`, `b`, `Q`, `L`, `entering`, `mode`, `comparison`,
`epsilon`, `cap`, `c`, `K`, `guardMod`, `scoreMod`, `lo`, `hi`, `R`, `O`, `_outcomes`, `weight`,
`redemption`, `record`, `price`, `scale`, `tradeCode`, `buy`, `offset`. E (standing domain,
named reference holds and complete controls): `_hH`, `_hadapt`, `_hg`, `_hL`, `_he`, `_hm`,
`_hc`, `_hQ`, `_hb`, `_hpos`, `_hcapm`, `_hcap`, `_budget`, `_hdefect`, `_hstart`, `_hmodes`,
`_hmode`, `_hlip`, `_hclose`, `_hyphys`, `_hgm`, `_hsm`, `_guardLip`, `_scoreLip`, `_htimes`,
`_hreleases`, `_before`, `_qualifies`, `_nonnegative`, `_observed`, `_scale`, `_code`,
`_criterion`, `_onWindow`, `_calibrated`, `_gap`, `_href`, `_hrefdriver`. Anonymous type,
finite, measurable and probability instances are P. U: none. Proof:
`MarketLearning.history_following_both_clues`. Details: L51.md. -/
@[clause "18.18" 9]
theorem result_18_18_history_following_both_clues_L51 :
∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2} {Λ : Type u_3} {J : Type u_4}
  [_inst_1 : Fintype T]
  [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] (E : (caseArg : Bool) → StateExperiment Ω N n T Λ J)
  (chosen : Fin N)
  {H : (caseArg : Bool) → NNReal} (_hH : ∀ (caseArg : Bool), H caseArg ≤ (E caseArg).horizon)
  (y : (caseArg : Bool) → (a : Ω) → C(NNReal, MindState (Fin N) n T Λ))
  (_hadapt : ∀ (caseArg : Bool), MeasureTheory.StronglyAdapted (E caseArg).ground.filtration fun t z
    => (y caseArg z) t)
  (g : (caseArg : Bool) → (a : Ω) → (a : ℝ) → MindState (Fin N) n T Λ)
  (_hg : ∀ (caseArg : Bool) (z : Ω), IntervalIntegrable (g caseArg z) MeasureTheory.volume 0 ↑(H
    caseArg))
  (v defect : (caseArg : Bool) → (a : Ω) → C(↑(HorizonTime ↑(H caseArg)), MindState (Fin N) n T Λ))
  (f :
    (caseArg : Bool) →
      (a : CoordinateIndex (Fin N) n T Λ) →
        (a : J) →
          ↥(MeasureTheory.Lp ℝ 2
              (ItoFiltration.predMeasure (E caseArg).ground.filtration (E caseArg).ground.μ (E
                caseArg).horizon)))
  (clearance : (caseArg : Bool) → NNReal) (b Q : (caseArg : Bool) → (a : CoordinateIndex (Fin N) n T
    Λ) → ℝ)
  {L entering mode comparison epsilon : (caseArg : Bool) → ℝ} (_hL : ∀ (caseArg : Bool), 0 ≤ L
    caseArg)
  (_he : ∀ (caseArg : Bool), 0 ≤ entering caseArg) (_hm : ∀ (caseArg : Bool), 0 ≤ mode caseArg)
  (_hc : ∀ (caseArg : Bool), 0 ≤ comparison caseArg)
  (_hQ : ∀ (caseArg : Bool) (c : CoordinateIndex (Fin N) n T Λ), 0 ≤ Q caseArg c)
  (_hb : ∀ (caseArg : Bool) (c : CoordinateIndex (Fin N) n T Λ), 0 ≤ b caseArg c)
  (_hpos : ∀ (caseArg : Bool) (c : CoordinateIndex (Fin N) n T Λ) (_a : Q caseArg c ≠ 0), 0 < b
    caseArg c)
  (cap : (caseArg : Bool) → Set Ω) (_hcapm : ∀ (caseArg : Bool), MeasurableSet (cap caseArg))
  (_hcap : ∀ (caseArg : Bool), 1 - epsilon caseArg ≤ (E caseArg).ground.μ.real (cap caseArg))
  (_budget :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (c : CoordinateIndex (Fin N) n T Λ),
      Transactions.comparisonBracket (E caseArg) (Transactions.coordinateRead c) (f caseArg c)
          (Transactions.comparisonExit (E caseArg) (y caseArg) (clearance caseArg)) (H caseArg) z ≤
        ENNReal.ofReal (Q caseArg c))
  (_href :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg),
      reflectedForcing (NNReal.coe_nonneg (H caseArg)) mindFloor (g caseArg z) (_hg caseArg z) ((y
        caseArg z) 0)
          (v caseArg z) =
        Transactions.referenceRestriction (H caseArg) (y caseArg z))
  (_hrefdriver :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg)))
      (c : CoordinateIndex (Fin N) n T Λ),
      (v caseArg z) t c =
        ItoFiltration.itoVecCont (E caseArg).ground.brownian (E caseArg).horizon (f caseArg c) ⟨↑t,
          t.property.left⟩ z +
          (defect caseArg z) t c)
  (_hdefect :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg))),
      ‖(defect caseArg z) t‖ ≤ comparison caseArg)
  (_hstart :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg),
      ‖↑((E caseArg).supportHistory z).start - (y caseArg z) 0‖ ≤ entering caseArg)
  (_hmodes :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg),
      IntervalIntegrable
        (fun s =>
          ‖assembledDrift ((E caseArg).supportHistory z).data
                ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledInput s)
                ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledMode s)
                ((ContinuousMap.IccExtend (NNReal.coe_nonneg (H caseArg))
                    (Transactions.referenceRestriction (H caseArg) (y caseArg z)))
                  s) -
              g caseArg z s‖)
        MeasureTheory.volume 0 ↑(H caseArg))
  (_hmode :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg))),
      ∫ (s : ℝ) in 0..↑t,
          ‖assembledDrift ((E caseArg).supportHistory z).data
                ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledInput s)
                ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledMode s)
                ((ContinuousMap.IccExtend (NNReal.coe_nonneg (H caseArg))
                    (Transactions.referenceRestriction (H caseArg) (y caseArg z)))
                  s) -
              g caseArg z s‖ ≤
        mode caseArg)
  (_hlip :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg))) (x :
      MindState (Fin N) n T Λ)
      (_a : PhysicalMindState x)
      (_a : ‖x - (Transactions.referenceRestriction (H caseArg) (y caseArg z)) t‖ ≤ ↑(clearance
        caseArg)),
      ‖assembledDrift ((E caseArg).supportHistory z).data
              ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledInput ↑t)
              ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledMode ↑t) x -
            assembledDrift ((E caseArg).supportHistory z).data
              ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledInput ↑t)
              ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledMode ↑t)
              ((Transactions.referenceRestriction (H caseArg) (y caseArg z)) t)‖ ≤
        L caseArg * ‖x - (Transactions.referenceRestriction (H caseArg) (y caseArg z)) t‖)
  (_hclose :
    ∀ (caseArg : Bool),
      Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode
        caseArg)
          (comparison caseArg) <
        ↑(clearance caseArg))
  (_hyphys : ∀ (caseArg : Bool) (z : Ω) (t : NNReal), PhysicalMindState ((y caseArg z) t))
  (c : (caseArg : Bool) → Bool) (K : (caseArg : Bool) → ℕ) (guardMod scoreMod : (caseArg : Bool) →
    (a : Fin N) → ℝ)
  (_hgm : ∀ (caseArg : Bool) (j : Fin N), 0 ≤ guardMod caseArg j)
  (_hsm : ∀ (caseArg : Bool) (j : Fin N), 0 ≤ scoreMod caseArg j)
  (_guardLip :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin N),
      |(((E caseArg).supportHistory z).reads.guards (c caseArg)) x j -
            (((E caseArg).supportHistory z).reads.guards (c caseArg))
              ⟨(y caseArg z) t.toNNReal, _hyphys caseArg z t.toNNReal⟩ j| ≤
        guardMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (_scoreLip :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin N),
      |(((E caseArg).supportHistory z).reads.scores (c caseArg)) x j -
            (((E caseArg).supportHistory z).reads.scores (c caseArg))
              ⟨(y caseArg z) t.toNNReal, _hyphys caseArg z t.toNNReal⟩ j| ≤
        scoreMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (lo hi : (caseArg : Bool) → (a : Ω) → (a : ℕ) → ℝ)
  (_htimes :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      0 ≤ lo caseArg z k ∧ lo caseArg z k ≤ hi caseArg z k ∧ hi caseArg z k ≤ ↑(H caseArg))
  (_hreleases :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      Transactions.windowRelease (hi caseArg z) (((E caseArg).supportHistory z).pause (c caseArg)) k
        ≤ hi caseArg z k)
  (_before :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg) (t : ℝ)
      (_a :
        t ∈
          Set.Ico (Transactions.windowRelease (lo caseArg z) (((E caseArg).supportHistory z).pause
            (c caseArg)) k)
            (lo caseArg z k))
      (j : Fin N),
      (((E caseArg).supportHistory z).reads.guards (c caseArg)) ⟨(y caseArg z) t.toNNReal, _hyphys
        caseArg z t.toNNReal⟩
            j +
          guardMod caseArg j *
            Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
              (mode caseArg)
              (comparison caseArg) <
        0)
  (_qualifies :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      guardMod caseArg chosen *
          Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
            (mode caseArg)
            (comparison caseArg) ≤
        (((E caseArg).supportHistory z).reads.guards (c caseArg))
          ⟨(y caseArg z) (hi caseArg z k).toNNReal, _hyphys caseArg z (hi caseArg z k).toNNReal⟩
            chosen)
  {R O : Type*} [_outcomes : Fintype O]
  (weight : R → Bool → O → ℝ) (redemption : O → ℝ) (record : R)
  (_nonnegative : ∀ clue o, 0 ≤ weight record clue o)
  (_observed : ∀ clue, 0 < ∑ o, weight record clue o)
  (price scale : ℝ) (_scale : 0 < scale) (tradeCode : Fin N → Fin 3)
  (buy : Bool) (_code : tradeCode chosen = if buy then 0 else 1)
  (_criterion : if buy then price < min (clueMean weight redemption record false)
      (clueMean weight redemption record true)
    else max (clueMean weight redemption record false)
      (clueMean weight redemption record true) < price)
  (offset : Bool → Ω → ℕ → ℝ → ℝ)
  (_onWindow : ∀ o z, z ∈ cap o → ∀ k ≤ K o, ∀ t ∈ Icc (lo o z k) (hi o z k),
    guardMod o chosen * transactionError (H o) (L o) (entering o) ‖b o‖
      (mode o) (comparison o) ≤ ((E o).supportHistory z).reads.guards (c o)
        ⟨y o z t.toNNReal, _hyphys o z _⟩ chosen)
  (_calibrated : ∀ o z, z ∈ cap o → ∀ k ≤ K o, ∀ t ∈ Icc (lo o z k) (hi o z k), ∀ j,
    ((E o).supportHistory z).reads.scores (c o) ⟨y o z t.toNNReal, _hyphys o z _⟩ j =
      offset o z k t + (fun clue j ↦ if tradeCode j = 0 then scale * (clueMean weight redemption
        record clue - price)
      else if tradeCode j = 1 then -scale * (clueMean weight redemption record clue - price)
      else 0) o j)
  (_gap : ∀ o z, z ∈ cap o → ∀ k ≤ K o, ∀ j, j ≠ chosen →
    (scoreMod o j + scoreMod o chosen) *
      transactionError (H o) (L o) (entering o) ‖b o‖ (mode o) (comparison o) <
        (fun clue j ↦ if tradeCode j = 0 then scale * (clueMean weight redemption record clue -
          price)
      else if tradeCode j = 1 then -scale * (clueMean weight redemption record clue - price)
      else 0) o chosen - (fun clue j ↦ if tradeCode j = 0 then scale * (clueMean weight
        redemption record clue - price)
      else if tradeCode j = 1 then -scale * (clueMean weight redemption record clue - price)
      else 0) o j),
  (∀ clue, 0 < (fun clue j ↦ if tradeCode j = 0 then scale * (clueMean weight redemption record
    clue - price)
      else if tradeCode j = 1 then -scale * (clueMean weight redemption record clue - price)
      else 0) clue chosen) ∧
  ∀ clue, ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ cap clue ∧
    1 - min 1 (epsilon clue + ∑ j, bracketPrice (b clue j) (Q clue j)) ≤
      (E clue).ground.μ.real good ∧
    ∀ z ∈ good, ∀ k ≤ K clue, ∃ t ∈ Icc (lo clue z k) (hi clue z k),
      (E clue).supportRecord (H clue) (c clue) k z = (t,Sum.inl chosen) :=
  @MarketLearning.history_following_both_clues

set_option maxHeartbeats 2000000 in
-- The explicit dependent source type is checked again at this public declaration.
/-- 18.18; ORDER L51. Equation 1.5 uses the conditional terminal-redemption mean computed from the
received joint record/clue/outcome table. The calibrated buy-minus-abstain score and sell-minus-
abstain score are exact negatives. P (primitive data and question): `R`, `O`, `weight`,
`redemption`, `record`, `clue`, `price`, `scale`, `baseline`. E (standing domain, named
reference holds and complete controls): none beyond the declared primitive domain. Anonymous
type, finite, measurable and probability instances are P. U: none. Proof:
`MarketLearning.sampled_trade_scores`. Details: L51.md. -/
@[clause "18.18" 11]
theorem result_18_18_reference_buy_sell_scores_L51 :
∀ 
  {R O : Type*} [Fintype O]
    (weight : R → Bool → O → ℝ) (redemption : O → ℝ) (record : R) (clue : Bool)
    (price scale baseline : ℝ),
  (baseline + scale * clueMean weight redemption record clue - scale * price) - baseline =
      scale * (clueMean weight redemption record clue - price) ∧
    (baseline + scale * price - scale * clueMean weight redemption record clue) - baseline =
      -scale * (clueMean weight redemption record clue - price) :=
  @MarketLearning.sampled_trade_scores

set_option maxHeartbeats 2000000 in
-- The explicit dependent source type is checked again at this public declaration.
/-- 18.18; ORDER L51. Equation 1.6 is an iff for strict buying under both clues and strict selling
under both clues, using the minimum and maximum of conditionals from one coherent received joint
table. Actual native decisions are the separately tagged clause 9. P (primitive data and
question): `R`, `O`, `weight`, `redemption`, `record`, `price`, `scale`. E (standing domain,
named reference holds and complete controls): `_hs`. Anonymous type, finite, measurable and
probability instances are P. U: none. Proof: `MarketLearning.coherent_two_clue_criterion`.
Details: L51.md. -/
@[clause "18.18" 12]
theorem result_18_18_two_clue_criterion_L51 :
∀ 
  {R O : Type*} [Fintype O]
    (weight : R → Bool → O → ℝ) (redemption : O → ℝ) (record : R)
    (price : ℝ) {scale : ℝ} (_hs : 0 < scale),
  ((∀ clue, 0 < scale * (clueMean weight redemption record clue - price)) ↔
      price < min (clueMean weight redemption record false)
        (clueMean weight redemption record true)) ∧
    ((∀ clue, 0 < -scale * (clueMean weight redemption record clue - price)) ↔
      max (clueMean weight redemption record false)
        (clueMean weight redemption record true) < price) :=
  @MarketLearning.coherent_two_clue_criterion

set_option maxHeartbeats 2000000 in
-- The explicit dependent source type is checked again at this public declaration.
/-- 18.26; ORDER L51. For any finite population and fixed comparison battery, complete net drift
beyond entering disadvantage and original noise allowance derives positive endpoint approval on
one simultaneous measurable event. P (primitive data and question): `Ω`, `_space`, `N`, `n`,
`T`, `Λ`, `J`, `_ft`, `_fl`, `_fj`, `P`, `K`, `G`, `E`, `a`, `H`, `allowance`, `Q`, `lower`,
`upper`, `cap`, `epsilon`. E (standing domain, named reference holds and complete controls):
`_ground`, `_ha`, `_hH`, `_hQ`, `_hallow`, `_hpos`, `_hm`, `_hcap`, `_budget`, `_drift`,
`_teaching`. Anonymous type, finite, measurable and probability instances are P. U: none. Proof:
`MarketWelfare.approval_taught`. Details: L51.md. -/
@[clause "18.26" 1]
theorem result_18_26_approval_taught_L51 :
∀ {Ω : Type u_1} [_space : MeasurableSpace Ω] {N n : ℕ}
  {T : Type u_2} {Λ : Type u_3} {J : Type u_4}
  [_ft : Fintype T] [_fl : Fintype Λ] [_fj : Fintype J]
  {P K : Type*} [Fintype P] [Fintype K]
    (G : EquationGround Ω J) (E : P → StateExperiment Ω N n T Λ J)
    (_ground : ∀ p, (E p).ground = G)
    (a : P → K → CoordinateIndex (Fin N) n T Λ → ℝ)
    (_ha : ∀ p k c, mindFloor c = true → a p k c = 0)
    {H : ℝ≥0} (_hH : ∀ p, H ≤ (E p).horizon) (allowance Q lower upper : P × K → ℝ)
    (_hQ : ∀ k, 0 ≤ Q k) (_hallow : ∀ k, 0 ≤ allowance k)
    (_hpos : ∀ k, Q k ≠ 0 → 0 < allowance k)
    (cap : Set Ω) (_hm : MeasurableSet cap) {epsilon : ℝ}
    (_hcap : 1 - epsilon ≤ G.μ.real cap)
    (_budget : ∀ z ∈ cap, ∀ k : P × K,
      linearBracket (E k.1) (a k.1 k.2) H z ≤ ENNReal.ofReal (Q k))
    (_drift : ∀ z ∈ cap, ∀ k : P × K,
      lower k ≤ (∫ s in (0 : ℝ)..H, linearDrift ((E k.1).supportHistory z) (a k.1 k.2) s) ∧
      (∫ s in (0 : ℝ)..H, linearDrift ((E k.1).supportHistory z) (a k.1 k.2) s) ≤ upper k)
    (_teaching : ∀ z ∈ cap, ∀ k : P × K,
      -linearValue ((E k.1).supportHistory z) (a k.1 k.2) 0 + allowance k < lower k),
  ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ cap ∧
      max 0 (1 - epsilon - ∑ k, bracketPrice (allowance k) (Q k)) ≤ G.μ.real good ∧
      ∀ z ∈ good, ∀ k : P × K,
        0 < linearValue ((E k.1).supportHistory z) (a k.1 k.2) H :=
  @MarketWelfare.approval_taught

set_option maxHeartbeats 2000000 in
-- The explicit dependent source type is checked again at this public declaration.
/-- 18.26; ORDER L51. Equations Q2.1-Q2.2 give simultaneous lower and upper judging intervals around
every person's entering comparison, with the exact finite sum of original state-dependent
bracket prices. P (primitive data and question): `Ω`, `_space`, `N`, `n`, `T`, `Λ`, `J`, `_ft`,
`_fl`, `_fj`, `P`, `K`, `G`, `E`, `a`, `H`, `allowance`, `Q`, `lower`, `upper`, `cap`,
`epsilon`. E (standing domain, named reference holds and complete controls): `_ground`, `_ha`,
`_hH`, `_hQ`, `_hallow`, `_hpos`, `_hm`, `_hcap`, `_budget`, `_drift`. Anonymous type, finite,
measurable and probability instances are P. U: none. Proof:
`MarketWelfare.approval_population_intervals`. Details: L51.md. -/
@[clause "18.26" 2]
theorem result_18_26_entering_disagreement_bounds_L51 :
∀ {Ω : Type u_1} [_space : MeasurableSpace Ω] {N n : ℕ}
  {T : Type u_2} {Λ : Type u_3} {J : Type u_4}
  [_ft : Fintype T] [_fl : Fintype Λ] [_fj : Fintype J]
  {P K : Type*} [Fintype P] [Fintype K]
    (G : EquationGround Ω J) (E : P → StateExperiment Ω N n T Λ J)
    (_ground : ∀ p, (E p).ground = G)
    (a : P → K → CoordinateIndex (Fin N) n T Λ → ℝ)
    (_ha : ∀ p k c, mindFloor c = true → a p k c = 0)
    {H : ℝ≥0} (_hH : ∀ p, H ≤ (E p).horizon) (allowance Q lower upper : P × K → ℝ)
    (_hQ : ∀ k, 0 ≤ Q k) (_hallow : ∀ k, 0 ≤ allowance k)
    (_hpos : ∀ k, Q k ≠ 0 → 0 < allowance k)
    (cap : Set Ω) (_hm : MeasurableSet cap) {epsilon : ℝ}
    (_hcap : 1 - epsilon ≤ G.μ.real cap)
    (_budget : ∀ z ∈ cap, ∀ k : P × K,
      linearBracket (E k.1) (a k.1 k.2) H z ≤ ENNReal.ofReal (Q k))
    (_drift : ∀ z ∈ cap, ∀ k : P × K,
      lower k ≤ (∫ s in (0 : ℝ)..H, linearDrift ((E k.1).supportHistory z) (a k.1 k.2) s) ∧
      (∫ s in (0 : ℝ)..H, linearDrift ((E k.1).supportHistory z) (a k.1 k.2) s) ≤ upper k),
  ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ cap ∧
      max 0 (1 - epsilon - ∑ k, bracketPrice (allowance k) (Q k)) ≤ G.μ.real good ∧
      ∀ z ∈ good, ∀ k : P × K,
        linearValue ((E k.1).supportHistory z) (a k.1 k.2) 0 + lower k - allowance k ≤
          linearValue ((E k.1).supportHistory z) (a k.1 k.2) H ∧
        linearValue ((E k.1).supportHistory z) (a k.1 k.2) H ≤
          linearValue ((E k.1).supportHistory z) (a k.1 k.2) 0 + upper k + allowance k :=
  @MarketWelfare.approval_population_intervals

set_option maxHeartbeats 2000000 in
-- The explicit dependent source type is checked again at this public declaration.
/-- 18.26; ORDER L51. Equation Q2.4 compares separately received judging continuations on their
common coupling ground and horizon. Unmatched entering judgments remain; the bracket squares the
difference of their full signed original loadings before the exact exponential bill. P
(primitive data and question): `Ω`, `_space`, `N`, `n`, `T`, `Λ`, `J`, `_ft`, `_fl`, `_fj`, `P`,
`K`, `G`, `E`, `F`, `a`, `b`, `H`, `allowance`, `Q`, `lower`, `upper`, `cap`, `epsilon`. E
(standing domain, named reference holds and complete controls): `_groundE`, `_groundF`,
`_horizon`, `_ha`, `_hb`, `_hH`, `_hQ`, `_hallow`, `_hpos`, `_hm`, `_hcap`, `_budget`, `_drift`.
Anonymous type, finite, measurable and probability instances are P. U: none. Proof:
`MarketWelfare.paired_profile_intervals`. Details: L51.md. -/
@[clause "18.26" 3]
theorem result_18_26_separate_profile_bounds_L51 :
∀ {Ω : Type u_1} [_space : MeasurableSpace Ω] {N n : ℕ}
  {T : Type u_2} {Λ : Type u_3} {J : Type u_4}
  [_ft : Fintype T] [_fl : Fintype Λ] [_fj : Fintype J]
  {P K : Type*} [Fintype P] [Fintype K]
    (G : EquationGround Ω J) (E F : P → StateExperiment Ω N n T Λ J)
    (_groundE : ∀ p, (E p).ground = G) (_groundF : ∀ p, (F p).ground = G)
    (_horizon : ∀ p, (E p).horizon = (F p).horizon)
    (a b : P → K → CoordinateIndex (Fin N) n T Λ → ℝ)
    (_ha : ∀ p k c, mindFloor c = true → a p k c = 0)
    (_hb : ∀ p k c, mindFloor c = true → b p k c = 0)
    {H : ℝ≥0} (_hH : ∀ p, H ≤ (E p).horizon) (allowance Q lower upper : P × K → ℝ)
    (_hQ : ∀ k, 0 ≤ Q k) (_hallow : ∀ k, 0 ≤ allowance k)
    (_hpos : ∀ k, Q k ≠ 0 → 0 < allowance k)
    (cap : Set Ω) (_hm : MeasurableSet cap) {epsilon : ℝ}
    (_hcap : 1 - epsilon ≤ G.μ.real cap)
    (_budget : ∀ z ∈ cap, ∀ k : P × K,
      pairedValueBracket (E k.1) (F k.1) (a k.1 k.2) (b k.1 k.2) H z ≤
        ENNReal.ofReal (Q k))
    (_drift : ∀ z ∈ cap, ∀ k : P × K,
      lower k ≤ (∫ s in (0 : ℝ)..H,
        linearDrift ((E k.1).supportHistory z) (a k.1 k.2) s -
          linearDrift ((F k.1).supportHistory z) (b k.1 k.2) s) ∧
      (∫ s in (0 : ℝ)..H, linearDrift ((E k.1).supportHistory z) (a k.1 k.2) s -
        linearDrift ((F k.1).supportHistory z) (b k.1 k.2) s) ≤ upper k),
  let difference := fun z (k : P × K) t ↦
      linearValue ((E k.1).supportHistory z) (a k.1 k.2) t -
        linearValue ((F k.1).supportHistory z) (b k.1 k.2) t
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ cap ∧
      max 0 (1 - epsilon - ∑ k, bracketPrice (allowance k) (Q k)) ≤ G.μ.real good ∧
      ∀ z ∈ good, ∀ k : P × K,
        difference z k 0 + lower k - allowance k ≤ difference z k H ∧
        difference z k H ≤ difference z k 0 + upper k + allowance k :=
  @MarketWelfare.paired_profile_intervals

set_option maxHeartbeats 2000000 in
-- The explicit dependent source type is checked again at this public declaration.
/-- 18.26; ORDER L51. The full common-source bracket expansion retains both variances and minus
twice their covariance. This is the algebra used by the separately tagged original paired-
profile intervals. P (primitive data and question): `J`, `_fj`, `left`, `right`. E (standing
domain, named reference holds and complete controls): none beyond the declared primitive domain.
Anonymous type, finite, measurable and probability instances are P. U: none. Proof:
`MarketWelfare.paired_bracket_covariance`. Details: L51.md. -/
@[clause "18.26" 3]
theorem result_18_26_paired_covariance_L51 :
∀ {J : Type*} [_fj : Fintype J]
  (left right : J → ℝ),
  (∑ j, (left j - right j)^2) =
      (∑ j, (left j)^2) + (∑ j, (right j)^2) - 2 * ∑ j, left j * right j :=
  @MarketWelfare.paired_bracket_covariance

set_option maxHeartbeats 2000000 in
-- The explicit dependent source type is checked again at this public declaration.
/-- 18.26; ORDER L51. At a fixed endpoint, full-domain budget maxima of transitive locally
nonsatiated judging relations imply Pareto efficiency for any finite population. The resource-
price contradiction needs no utility representation or frozen history. P (primitive data and
question): `P`, `C`, `_fp`, `_fc`, `domain`, `pref`, `price`, `holding`, `endowment`. E
(standing domain, named reference holds and complete controls): `_trans`, `_nonsatiated`,
`_nonnegative`, `_best`. Anonymous type, finite, measurable and probability instances are P. U:
none. Proof: `MarketWelfare.endpoint_efficiency`. Details: L51.md. -/
@[clause "18.26" 4]
theorem result_18_26_endpoint_efficiency_L51 :
∀ {P C : Type*} [_fp : Fintype P] [_fc : Fintype C]
  (domain : P → Set (C → ℝ))
    (pref : P → (C → ℝ) → (C → ℝ) → Prop)
    (_trans : ∀ l, ∀ ⦃x y z⦄, pref l x y → pref l y z → pref l x z)
    (_nonsatiated : ∀ l, RelationNonsatiated (domain l) (pref l))
    (price : C → ℝ) (_nonnegative : ∀ c, 0 ≤ price c)
    (holding endowment : P → C → ℝ)
    (_best : ∀ l y, y ∈ domain l → spending price y ≤ spending price (endowment l) →
      pref l (holding l) y),
  ¬∃ y : P → C → ℝ, (∀ l, y l ∈ domain l) ∧
      (∀ c, (∑ l, y l c) ≤ ∑ l, endowment l c) ∧
      (∀ l, pref l (y l) (holding l)) ∧
      ∃ l, ¬pref l (holding l) (y l) :=
  @MarketWelfare.endpoint_efficiency

set_option maxHeartbeats 2000000 in
-- The explicit dependent source type is checked again at this public declaration.
/-- 18.26; ORDER L51. Balanced target resources make transfers sum to zero and finance exactly each
target at those same prices. Support of the produced judging profile on the implemented budget
is equivalent to support at target wealth; no compatible fixed point is assumed or proved here.
P (primitive data and question): `P`, `C`, `_fp`, `_fc`, `price`, `target`, `endowment`,
`domain`, `produced`. E (standing domain, named reference holds and complete controls):
`_resources`. Anonymous type, finite, measurable and probability instances are P. U: none.
Proof: `MarketWelfare.redistribution_finance`. Details: L51.md. -/
@[clause "18.26" 5]
theorem result_18_26_implementation_finance_L51 :
∀ {P C : Type*} [_fp : Fintype P] [_fc : Fintype C]
  (price : C → ℝ) (target endowment : P → C → ℝ)
    (_resources : ∀ c, (∑ l, target l c) = ∑ l, endowment l c)
    (domain : P → Set (C → ℝ))
    (produced : P → (C → ℝ) → (C → ℝ) → Prop),
  let transfer := fun l ↦ spending price (fun c ↦ target l c - endowment l c);
    (∑ l, transfer l) = 0 ∧
    (∀ l, spending price (endowment l) + transfer l = spending price (target l)) ∧
    ((∀ l y, y ∈ domain l → spending price y ≤ spending price (endowment l) + transfer l →
      produced l (target l) y) ↔
    (∀ l y, y ∈ domain l → spending price y ≤ spending price (target l) →
      produced l (target l) y)) :=
  @MarketWelfare.redistribution_finance

set_option maxHeartbeats 2000000 in
-- The explicit dependent source type is checked again at this public declaration.
/-- IL16.1; ORDER L51. Paid-price realization coding gives a positive winner-sale and negative
loser-sale shift relative to matched alternatives. Both actual native sale chances and their
mismatch bills are derived. Reference switching mass beyond the two bills implies strictly
higher actual winner sales and positive actual switching mass. P (primitive data and question):
`Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `sale`, `H`, `y`,
`g`, `v`, `defect`, `f`, `clearance`, `b`, `Q`, `L`, `entering`, `mode`, `comparison`,
`epsilon`, `cap`, `c`, `K`, `guardMod`, `scoreMod`, `lo`, `hi`, `winner`, `current`, `paid`,
`baseline`, `Ap`, `Am`, `pool`, `Dp`, `Dm`, `offset`. E (standing domain, named reference holds
and complete controls): `_hH`, `_hadapt`, `_hg`, `_hL`, `_he`, `_hm`, `_hc`, `_hQ`, `_hb`,
`_hpos`, `_hcapm`, `_hcap`, `_budget`, `_hdefect`, `_hstart`, `_hmodes`, `_hmode`, `_hlip`,
`_hclose`, `_hyphys`, `_hgm`, `_hsm`, `_guardLip`, `_scoreLip`, `_htimes`, `_hreleases`,
`_before`, `_qualifies`, `_hAp`, `_hAm`, `_hpool`, `_hDp`, `_hDm`, `_winnerCoding`,
`_loserCoding`, `_onWindow`, `_calibrated`, `_gap`, `_measure_match`, `_href`, `_hrefdriver`.
Anonymous type, finite, measurable and probability instances are P. U: none. Proof:
`MarketLearning.disposition_native_sales`. Details: L51.md. -/
theorem result_IL16_1_native_disposition_sales_L51 :
∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2} {Λ : Type u_3} {J : Type u_4}
  [_inst_1 : Fintype T]
  [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] (E : (caseArg : Bool) → StateExperiment Ω N n T Λ J)
  (sale : Fin N)
  {H : (caseArg : Bool) → NNReal} (_hH : ∀ (caseArg : Bool), H caseArg ≤ (E caseArg).horizon)
  (y : (caseArg : Bool) → (a : Ω) → C(NNReal, MindState (Fin N) n T Λ))
  (_hadapt : ∀ (caseArg : Bool), MeasureTheory.StronglyAdapted (E caseArg).ground.filtration fun t z
    => (y caseArg z) t)
  (g : (caseArg : Bool) → (a : Ω) → (a : ℝ) → MindState (Fin N) n T Λ)
  (_hg : ∀ (caseArg : Bool) (z : Ω), IntervalIntegrable (g caseArg z) MeasureTheory.volume 0 ↑(H
    caseArg))
  (v defect : (caseArg : Bool) → (a : Ω) → C(↑(HorizonTime ↑(H caseArg)), MindState (Fin N) n T Λ))
  (f :
    (caseArg : Bool) →
      (a : CoordinateIndex (Fin N) n T Λ) →
        (a : J) →
          ↥(MeasureTheory.Lp ℝ 2
              (ItoFiltration.predMeasure (E caseArg).ground.filtration (E caseArg).ground.μ (E
                caseArg).horizon)))
  (clearance : (caseArg : Bool) → NNReal) (b Q : (caseArg : Bool) → (a : CoordinateIndex (Fin N) n T
    Λ) → ℝ)
  {L entering mode comparison epsilon : (caseArg : Bool) → ℝ} (_hL : ∀ (caseArg : Bool), 0 ≤ L
    caseArg)
  (_he : ∀ (caseArg : Bool), 0 ≤ entering caseArg) (_hm : ∀ (caseArg : Bool), 0 ≤ mode caseArg)
  (_hc : ∀ (caseArg : Bool), 0 ≤ comparison caseArg)
  (_hQ : ∀ (caseArg : Bool) (c : CoordinateIndex (Fin N) n T Λ), 0 ≤ Q caseArg c)
  (_hb : ∀ (caseArg : Bool) (c : CoordinateIndex (Fin N) n T Λ), 0 ≤ b caseArg c)
  (_hpos : ∀ (caseArg : Bool) (c : CoordinateIndex (Fin N) n T Λ) (_a : Q caseArg c ≠ 0), 0 < b
    caseArg c)
  (cap : (caseArg : Bool) → Set Ω) (_hcapm : ∀ (caseArg : Bool), MeasurableSet (cap caseArg))
  (_hcap : ∀ (caseArg : Bool), 1 - epsilon caseArg ≤ (E caseArg).ground.μ.real (cap caseArg))
  (_budget :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (c : CoordinateIndex (Fin N) n T Λ),
      Transactions.comparisonBracket (E caseArg) (Transactions.coordinateRead c) (f caseArg c)
          (Transactions.comparisonExit (E caseArg) (y caseArg) (clearance caseArg)) (H caseArg) z ≤
        ENNReal.ofReal (Q caseArg c))
  (_href :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg),
      reflectedForcing (NNReal.coe_nonneg (H caseArg)) mindFloor (g caseArg z) (_hg caseArg z) ((y
        caseArg z) 0)
          (v caseArg z) =
        Transactions.referenceRestriction (H caseArg) (y caseArg z))
  (_hrefdriver :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg)))
      (c : CoordinateIndex (Fin N) n T Λ),
      (v caseArg z) t c =
        ItoFiltration.itoVecCont (E caseArg).ground.brownian (E caseArg).horizon (f caseArg c) ⟨↑t,
          t.property.left⟩ z +
          (defect caseArg z) t c)
  (_hdefect :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg))),
      ‖(defect caseArg z) t‖ ≤ comparison caseArg)
  (_hstart :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg),
      ‖↑((E caseArg).supportHistory z).start - (y caseArg z) 0‖ ≤ entering caseArg)
  (_hmodes :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg),
      IntervalIntegrable
        (fun s =>
          ‖assembledDrift ((E caseArg).supportHistory z).data
                ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledInput s)
                ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledMode s)
                ((ContinuousMap.IccExtend (NNReal.coe_nonneg (H caseArg))
                    (Transactions.referenceRestriction (H caseArg) (y caseArg z)))
                  s) -
              g caseArg z s‖)
        MeasureTheory.volume 0 ↑(H caseArg))
  (_hmode :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg))),
      ∫ (s : ℝ) in 0..↑t,
          ‖assembledDrift ((E caseArg).supportHistory z).data
                ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledInput s)
                ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledMode s)
                ((ContinuousMap.IccExtend (NNReal.coe_nonneg (H caseArg))
                    (Transactions.referenceRestriction (H caseArg) (y caseArg z)))
                  s) -
              g caseArg z s‖ ≤
        mode caseArg)
  (_hlip :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg))) (x :
      MindState (Fin N) n T Λ)
      (_a : PhysicalMindState x)
      (_a : ‖x - (Transactions.referenceRestriction (H caseArg) (y caseArg z)) t‖ ≤ ↑(clearance
        caseArg)),
      ‖assembledDrift ((E caseArg).supportHistory z).data
              ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledInput ↑t)
              ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledMode ↑t) x -
            assembledDrift ((E caseArg).supportHistory z).data
              ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledInput ↑t)
              ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledMode ↑t)
              ((Transactions.referenceRestriction (H caseArg) (y caseArg z)) t)‖ ≤
        L caseArg * ‖x - (Transactions.referenceRestriction (H caseArg) (y caseArg z)) t‖)
  (_hclose :
    ∀ (caseArg : Bool),
      Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode
        caseArg)
          (comparison caseArg) <
        ↑(clearance caseArg))
  (_hyphys : ∀ (caseArg : Bool) (z : Ω) (t : NNReal), PhysicalMindState ((y caseArg z) t))
  (c : (caseArg : Bool) → Bool) (K : (caseArg : Bool) → ℕ) (guardMod scoreMod : (caseArg : Bool) →
    (a : Fin N) → ℝ)
  (_hgm : ∀ (caseArg : Bool) (j : Fin N), 0 ≤ guardMod caseArg j)
  (_hsm : ∀ (caseArg : Bool) (j : Fin N), 0 ≤ scoreMod caseArg j)
  (_guardLip :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin N),
      |(((E caseArg).supportHistory z).reads.guards (c caseArg)) x j -
            (((E caseArg).supportHistory z).reads.guards (c caseArg))
              ⟨(y caseArg z) t.toNNReal, _hyphys caseArg z t.toNNReal⟩ j| ≤
        guardMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (_scoreLip :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin N),
      |(((E caseArg).supportHistory z).reads.scores (c caseArg)) x j -
            (((E caseArg).supportHistory z).reads.scores (c caseArg))
              ⟨(y caseArg z) t.toNNReal, _hyphys caseArg z t.toNNReal⟩ j| ≤
        scoreMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (lo hi : (caseArg : Bool) → (a : Ω) → (a : ℕ) → ℝ) (winner : (caseArg : Bool) → (a : Ω) → (a : ℕ)
    → Fin N)
  (_htimes :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      0 ≤ lo caseArg z k ∧ lo caseArg z k ≤ hi caseArg z k ∧ hi caseArg z k ≤ ↑(H caseArg))
  (_hreleases :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      Transactions.windowRelease (hi caseArg z) (((E caseArg).supportHistory z).pause (c caseArg)) k
        ≤ hi caseArg z k)
  (_before :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg) (t : ℝ)
      (_a :
        t ∈
          Set.Ico (Transactions.windowRelease (lo caseArg z) (((E caseArg).supportHistory z).pause
            (c caseArg)) k)
            (lo caseArg z k))
      (j : Fin N),
      (((E caseArg).supportHistory z).reads.guards (c caseArg)) ⟨(y caseArg z) t.toNNReal, _hyphys
        caseArg z t.toNNReal⟩
            j +
          guardMod caseArg j *
            Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
              (mode caseArg)
              (comparison caseArg) <
        0)
  (_qualifies :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      guardMod caseArg (winner caseArg z k) *
          Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
            (mode caseArg)
            (comparison caseArg) ≤
        (((E caseArg).supportHistory z).reads.guards (c caseArg))
          ⟨(y caseArg z) (hi caseArg z k).toNNReal, _hyphys caseArg z (hi caseArg z k).toNNReal⟩
            (winner caseArg z k))
  (current paid : Bool → Ω → ℕ → ℝ) (baseline : Ω → ℕ → Fin N → ℝ)
  (Ap Am pool Dp Dm : ℝ) (_hAp : 0 < Ap) (_hAm : 0 < Am) (_hpool : 0 < pool)
  (_hDp : 0 ≤ Dp) (_hDm : 0 ≤ Dm)
  (_winnerCoding : ∀ z ∈ cap true, ∀ k ≤ K true, paid true z k < current true z k)
  (_loserCoding : ∀ z ∈ cap false, ∀ k ≤ K false, current false z k < paid false z k)
  (offset : Bool → Ω → ℕ → ℝ → ℝ)
  (_onWindow : ∀ o z, z ∈ cap o → ∀ k ≤ K o, ∀ t ∈ Icc (lo o z k) (hi o z k),
    guardMod o (winner o z k) * transactionError (H o) (L o) (entering o) ‖b o‖
      (mode o) (comparison o) ≤ ((E o).supportHistory z).reads.guards (c o)
        ⟨y o z t.toNNReal, _hyphys o z _⟩ (winner o z k))
  (_calibrated : ∀ o z, z ∈ cap o → ∀ k ≤ K o, ∀ t ∈ Icc (lo o z k) (hi o z k), ∀ j,
    ((E o).supportHistory z).reads.scores (c o) ⟨y o z t.toNNReal, _hyphys o z _⟩ j =
      offset o z k t + (fun o z k j ↦ baseline z k j + if j = sale then
    Prospect.branch Ap pool Dp (max (current o z k - paid o z k) 0) -
      Prospect.branch Am pool Dm (max (paid o z k - current o z k) 0) else 0) o z k j)
  (_gap : ∀ o z, z ∈ cap o → ∀ k ≤ K o, ∀ j, j ≠ winner o z k →
    (scoreMod o j + scoreMod o (winner o z k)) *
      transactionError (H o) (L o) (entering o) ‖b o‖ (mode o) (comparison o) <
        (fun o z k j ↦ baseline z k j + if j = sale then
    Prospect.branch Ap pool Dp (max (current o z k - paid o z k) 0) -
      Prospect.branch Am pool Dm (max (paid o z k - current o z k) 0) else 0) o z k (winner o z
        k) - (fun o z k j ↦ baseline z k j + if j = sale then
    Prospect.branch Ap pool Dp (max (current o z k - paid o z k) 0) -
      Prospect.branch Am pool Dm (max (paid o z k - current o z k) 0) else 0) o z k j)
  (_measure_match : (E true).ground.μ = (E false).ground.μ),
  (∀ z ∈ cap true, ∀ k ≤ K true,
    0 < realizationShift Ap Am pool Dp Dm (current true z k) (paid true z k)) ∧
  (∀ z ∈ cap false, ∀ k ≤ K false,
    realizationShift Ap Am pool Dp Dm (current false z k) (paid false z k) < 0) ∧
  let probability := fun o ↦ (E o).ground.μ.real
    {z | ((E o).supportRecord (H o) (c o) (K o) z).2 = Sum.inl sale}
  let reference := fun o ↦ (E o).ground.μ.real {z | winner o z (K o) = sale}
  let failure := fun o ↦ min 1 (epsilon o + ∑ j, bracketPrice (b o j) (Q o j))
  (∀ o, |probability o - reference o| ≤ failure o) ∧
  |(probability true - probability false) - (reference true - reference false)| ≤
    failure true + failure false ∧
  (failure true + failure false < reference true - reference false →
    probability false < probability true ∧ 0 < (E false).ground.μ.real {z |
      ((E true).supportRecord (H true) (c true) (K true) z).2 = Sum.inl sale ∧
      ((E false).supportRecord (H false) (c false) (K false) z).2 ≠ Sum.inl sale}) :=
  @MarketLearning.disposition_native_sales

set_option maxHeartbeats 2000000 in
-- The explicit dependent source type is checked again at this public declaration.
/-- IL16.2; ORDER L51. The faithful independent one-round and three-round codes give both exact
reference scores and their per-round difference. This arithmetic is accompanied by the native
nine-round expectation theorem. P (primitive data and question): `Ap`, `Am`, `pool`, `Q`. E
(standing domain, named reference holds and complete controls): none beyond the declared
primitive domain. Anonymous type, finite, measurable and probability instances are P. U: none.
Proof: `MarketLearning.lottery_accounts`. Details: L51.md. -/
theorem result_IL16_2_lottery_account_codes_L51 :
∀ 
  (Ap Am pool Q : ℝ),
  (1 / 3 : ℝ) * (Ap * (5 * Q / 2) / pool) - (2 / 3 : ℝ) * (Am * Q / pool) =
      singleAccount Ap Am pool Q ∧
    (12 / 27 : ℝ) * (Ap * (Q / 2) / pool) + (6 / 27 : ℝ) * (Ap * (4 * Q) / pool) +
      (1 / 27 : ℝ) * (Ap * (15 * Q / 2) / pool) - (8 / 27 : ℝ) * (Am * (3 * Q) / pool) =
        groupedAccount Ap Am pool Q ∧
    groupedAccount Ap Am pool Q / 3 - singleAccount Ap Am pool Q =
      10 * Q * (Am - Ap) / (27 * pool) :=
  @MarketLearning.lottery_accounts

set_option maxHeartbeats 2000000 in
-- The explicit dependent source type is checked again at this public declaration.
/-- IL16.2; ORDER L51. The stated gain/loss ratio interval makes the one-round account strictly
decreasing and grouped account strictly increasing over the whole common bet menu. P (primitive
data and question): `Ap`, `Am`, `pool`. E (standing domain, named reference holds and complete
controls): `_hA`, `_hP`, `_ratio`. Anonymous type, finite, measurable and probability instances
are P. U: none. Proof: `MarketLearning.lottery_account_slopes`. Details: L51.md. -/
theorem result_IL16_2_lottery_account_slopes_L51 :
∀ 
  {Ap Am pool : ℝ} (_hA : 0 < Ap) (_hP : 0 < pool)
    (_ratio : (5 / 4 : ℝ) < Am / Ap ∧ Am / Ap < (25 / 16 : ℝ)),
  StrictAnti (singleAccount Ap Am pool) ∧ StrictMono (groupedAccount Ap Am pool) :=
  @MarketLearning.lottery_account_slopes

set_option maxHeartbeats 2000000 in
-- The explicit dependent source type is checked again at this public declaration.
/-- IL16.2; ORDER L51. The two complete continuing native histories derive all nine separate or
three committed betting marks under the stated account coding. The expected first-nine-round
difference is at least full endowment times one minus twice the derived joint failure bill, and
is strictly positive when that bill is below one half. P (primitive data and question): `Ω`,
`_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `lower`, `upper`, `bet`,
`W`, `H`, `y`, `g`, `v`, `defect`, `f`, `clearance`, `b`, `Q`, `L`, `entering`, `mode`,
`comparison`, `epsilon`, `cap`, `K`, `guardMod`, `scoreMod`, `lo`, `hi`, `Ap`, `Am`, `pool`,
`scale`, `offset`. E (standing domain, named reference holds and complete controls): `_hH`,
`_hadapt`, `_hg`, `_hL`, `_he`, `_hm`, `_hc`, `_hQ`, `_hb`, `_hpos`, `_hcapm`, `_hcap`,
`_budget`, `_hdefect`, `_hstart`, `_hmodes`, `_hmode`, `_hlip`, `_hclose`, `_hyphys`, `_hgm`,
`_hsm`, `_guardLip`, `_scoreLip`, `_htimes`, `_hreleases`, `_before`, `_qualifies`, `_hA`,
`_hP`, `_hs`, `_ratio`, `_hW`, `_bounds`, `_lower`, `_upper`, `_nine`, `_onWindow`,
`_calibrated`, `_gap`, `_measure_match`, `_small`, `_href`, `_hrefdriver`. Anonymous type,
finite, measurable and probability instances are P. U: none. Proof:
`MarketLearning.grouping_increases_native_bet`. Details: L51.md. -/
theorem result_IL16_2_grouping_native_mean_bet_L51 :
∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2} {Λ : Type u_3} {J : Type u_4}
  [_inst_1 : Fintype T]
  [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] (E : (caseArg : Bool) → StateExperiment Ω N n T Λ J)
  (lower upper : Fin N) (bet : Fin N → ℝ) (W : ℝ)
  {H : (caseArg : Bool) → NNReal} (_hH : ∀ (caseArg : Bool), H caseArg ≤ (E caseArg).horizon)
  (y : (caseArg : Bool) → (a : Ω) → C(NNReal, MindState (Fin N) n T Λ))
  (_hadapt : ∀ (caseArg : Bool), MeasureTheory.StronglyAdapted (E caseArg).ground.filtration fun t z
    => (y caseArg z) t)
  (g : (caseArg : Bool) → (a : Ω) → (a : ℝ) → MindState (Fin N) n T Λ)
  (_hg : ∀ (caseArg : Bool) (z : Ω), IntervalIntegrable (g caseArg z) MeasureTheory.volume 0 ↑(H
    caseArg))
  (v defect : (caseArg : Bool) → (a : Ω) → C(↑(HorizonTime ↑(H caseArg)), MindState (Fin N) n T Λ))
  (f :
    (caseArg : Bool) →
      (a : CoordinateIndex (Fin N) n T Λ) →
        (a : J) →
          ↥(MeasureTheory.Lp ℝ 2
              (ItoFiltration.predMeasure (E caseArg).ground.filtration (E caseArg).ground.μ (E
                caseArg).horizon)))
  (clearance : (caseArg : Bool) → NNReal) (b Q : (caseArg : Bool) → (a : CoordinateIndex (Fin N) n T
    Λ) → ℝ)
  {L entering mode comparison epsilon : (caseArg : Bool) → ℝ} (_hL : ∀ (caseArg : Bool), 0 ≤ L
    caseArg)
  (_he : ∀ (caseArg : Bool), 0 ≤ entering caseArg) (_hm : ∀ (caseArg : Bool), 0 ≤ mode caseArg)
  (_hc : ∀ (caseArg : Bool), 0 ≤ comparison caseArg)
  (_hQ : ∀ (caseArg : Bool) (c : CoordinateIndex (Fin N) n T Λ), 0 ≤ Q caseArg c)
  (_hb : ∀ (caseArg : Bool) (c : CoordinateIndex (Fin N) n T Λ), 0 ≤ b caseArg c)
  (_hpos : ∀ (caseArg : Bool) (c : CoordinateIndex (Fin N) n T Λ) (_a : Q caseArg c ≠ 0), 0 < b
    caseArg c)
  (cap : (caseArg : Bool) → Set Ω) (_hcapm : ∀ (caseArg : Bool), MeasurableSet (cap caseArg))
  (_hcap : ∀ (caseArg : Bool), 1 - epsilon caseArg ≤ (E caseArg).ground.μ.real (cap caseArg))
  (_budget :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (c : CoordinateIndex (Fin N) n T Λ),
      Transactions.comparisonBracket (E caseArg) (Transactions.coordinateRead c) (f caseArg c)
          (Transactions.comparisonExit (E caseArg) (y caseArg) (clearance caseArg)) (H caseArg) z ≤
        ENNReal.ofReal (Q caseArg c))
  (_href :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg),
      reflectedForcing (NNReal.coe_nonneg (H caseArg)) mindFloor (g caseArg z) (_hg caseArg z) ((y
        caseArg z) 0)
          (v caseArg z) =
        Transactions.referenceRestriction (H caseArg) (y caseArg z))
  (_hrefdriver :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg)))
      (c : CoordinateIndex (Fin N) n T Λ),
      (v caseArg z) t c =
        ItoFiltration.itoVecCont (E caseArg).ground.brownian (E caseArg).horizon (f caseArg c) ⟨↑t,
          t.property.left⟩ z +
          (defect caseArg z) t c)
  (_hdefect :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg))),
      ‖(defect caseArg z) t‖ ≤ comparison caseArg)
  (_hstart :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg),
      ‖↑((E caseArg).supportHistory z).start - (y caseArg z) 0‖ ≤ entering caseArg)
  (_hmodes :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg),
      IntervalIntegrable
        (fun s =>
          ‖assembledDrift ((E caseArg).supportHistory z).data
                ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledInput s)
                ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledMode s)
                ((ContinuousMap.IccExtend (NNReal.coe_nonneg (H caseArg))
                    (Transactions.referenceRestriction (H caseArg) (y caseArg z)))
                  s) -
              g caseArg z s‖)
        MeasureTheory.volume 0 ↑(H caseArg))
  (_hmode :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg))),
      ∫ (s : ℝ) in 0..↑t,
          ‖assembledDrift ((E caseArg).supportHistory z).data
                ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledInput s)
                ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledMode s)
                ((ContinuousMap.IccExtend (NNReal.coe_nonneg (H caseArg))
                    (Transactions.referenceRestriction (H caseArg) (y caseArg z)))
                  s) -
              g caseArg z s‖ ≤
        mode caseArg)
  (_hlip :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg))) (x :
      MindState (Fin N) n T Λ)
      (_a : PhysicalMindState x)
      (_a : ‖x - (Transactions.referenceRestriction (H caseArg) (y caseArg z)) t‖ ≤ ↑(clearance
        caseArg)),
      ‖assembledDrift ((E caseArg).supportHistory z).data
              ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledInput ↑t)
              ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledMode ↑t) x -
            assembledDrift ((E caseArg).supportHistory z).data
              ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledInput ↑t)
              ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledMode ↑t)
              ((Transactions.referenceRestriction (H caseArg) (y caseArg z)) t)‖ ≤
        L caseArg * ‖x - (Transactions.referenceRestriction (H caseArg) (y caseArg z)) t‖)
  (_hclose :
    ∀ (caseArg : Bool),
      Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode
        caseArg)
          (comparison caseArg) <
        ↑(clearance caseArg))
  (_hyphys : ∀ (caseArg : Bool) (z : Ω) (t : NNReal), PhysicalMindState ((y caseArg z) t))
  (K : (caseArg : Bool) → ℕ) (guardMod scoreMod : (caseArg : Bool) →
    (a : Fin N) → ℝ)
  (_hgm : ∀ (caseArg : Bool) (j : Fin N), 0 ≤ guardMod caseArg j)
  (_hsm : ∀ (caseArg : Bool) (j : Fin N), 0 ≤ scoreMod caseArg j)
  (_guardLip :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin N),
      |(((E caseArg).supportHistory z).reads.guards false) x j -
            (((E caseArg).supportHistory z).reads.guards false)
              ⟨(y caseArg z) t.toNNReal, _hyphys caseArg z t.toNNReal⟩ j| ≤
        guardMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (_scoreLip :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin N),
      |(((E caseArg).supportHistory z).reads.scores false) x j -
            (((E caseArg).supportHistory z).reads.scores false)
              ⟨(y caseArg z) t.toNNReal, _hyphys caseArg z t.toNNReal⟩ j| ≤
        scoreMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (lo hi : (caseArg : Bool) → (a : Ω) → (a : ℕ) → ℝ)
  (_htimes :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      0 ≤ lo caseArg z k ∧ lo caseArg z k ≤ hi caseArg z k ∧ hi caseArg z k ≤ ↑(H caseArg))
  (_hreleases :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      Transactions.windowRelease (hi caseArg z) (((E caseArg).supportHistory z).pause false) k
        ≤ hi caseArg z k)
  (_before :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg) (t : ℝ)
      (_a :
        t ∈
          Set.Ico (Transactions.windowRelease (lo caseArg z) (((E caseArg).supportHistory z).pause
            false) k)
            (lo caseArg z k))
      (j : Fin N),
      (((E caseArg).supportHistory z).reads.guards false) ⟨(y caseArg z) t.toNNReal, _hyphys
        caseArg z t.toNNReal⟩
            j +
          guardMod caseArg j *
            Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
              (mode caseArg)
              (comparison caseArg) <
        0)
  (_qualifies :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      guardMod caseArg (if caseArg then upper else lower) *
          Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
            (mode caseArg)
            (comparison caseArg) ≤
        (((E caseArg).supportHistory z).reads.guards false)
          ⟨(y caseArg z) (hi caseArg z k).toNNReal, _hyphys caseArg z (hi caseArg z k).toNNReal⟩
            (if caseArg then upper else lower))
  (Ap Am pool scale : ℝ) (_hA : 0 < Ap) (_hP : 0 < pool) (_hs : 0 < scale)
  (_ratio : (5 / 4 : ℝ) < Am / Ap ∧ Am / Ap < (25 / 16 : ℝ))
  (_hW : 0 < W) (_bounds : ∀ j, 0 ≤ bet j ∧ bet j ≤ W)
  (_lower : bet lower = 0) (_upper : bet upper = W)
  (_nine : 8 ≤ K false ∧ 2 ≤ K true)
  (offset : Bool → Ω → ℕ → ℝ → ℝ)
  (_onWindow : ∀ o z, z ∈ cap o → ∀ k ≤ K o, ∀ t ∈ Icc (lo o z k) (hi o z k),
    guardMod o (if o then upper else lower) *
      transactionError (H o) (L o) (entering o) ‖b o‖ (mode o) (comparison o) ≤
        ((E o).supportHistory z).reads.guards false
          ⟨y o z t.toNNReal, _hyphys o z _⟩ (if o then upper else lower))
  (_calibrated : ∀ o z, z ∈ cap o → ∀ k ≤ K o, ∀ t ∈ Icc (lo o z k) (hi o z k), ∀ j,
    ((E o).supportHistory z).reads.scores false ⟨y o z t.toNNReal, _hyphys o z _⟩ j =
      offset o z k t + (fun o j ↦ scale * (if o then groupedAccount Ap Am pool (bet j)
      else singleAccount Ap Am pool (bet j))) o j)
  (_gap : ∀ o z, z ∈ cap o → ∀ k ≤ K o, ∀ j, j ≠ (if o then upper else lower) →
    (scoreMod o j + scoreMod o (if o then upper else lower)) *
      transactionError (H o) (L o) (entering o) ‖b o‖ (mode o) (comparison o) <
        (fun o j ↦ scale * (if o then groupedAccount Ap Am pool (bet j)
      else singleAccount Ap Am pool (bet j))) o (if o then upper else lower) - (fun o j ↦ scale *
        (if o then groupedAccount Ap Am pool (bet j)
      else singleAccount Ap Am pool (bet j))) o j)
  (_measure_match : (E true).ground.μ = (E false).ground.μ)
  (_small : (min 1 (epsilon true + ∑ j, bracketPrice (b true j) (Q true j))) +
    (min 1 (epsilon false + ∑ j, bracketPrice (b false j) (Q false j))) < 1 / 2),
  let failure := fun o ↦ min 1 (epsilon o + ∑ j, bracketPrice (b o j) (Q o j))
  StrictAnti (singleAccount Ap Am pool) ∧ StrictMono (groupedAccount Ap Am pool) ∧
  W * (1 - 2 * (failure true + failure false)) ≤
    ∫ z, nineRoundMean (E true) (H true) false 3 bet z -
      nineRoundMean (E false) (H false) false 1 bet z ∂(E false).ground.μ ∧
  0 < ∫ z, nineRoundMean (E true) (H true) false 3 bet z -
      nineRoundMean (E false) (H false) false 1 bet z ∂(E false).ground.μ :=
  @MarketLearning.grouping_increases_native_bet

end
end MindFormal
