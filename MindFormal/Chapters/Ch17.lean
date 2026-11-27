import MindFormal.Chapters.Ch17.SecurityMathematics.Cases
import MindFormal.Chapters.Ch17.KindConditioning
import MindFormal.Chapters.Ch17.KindRecovery
import MindFormal.Chapters.Ch17.NativeEvents
import MindFormal.Chapters.Ch17.NumericalCode
import MindFormal.Chapters.Ch17.NumericalComparisons
import MindFormal.Chapters.Ch17.NumericalNative
import MindFormal.Chapters.Ch17.NumericalTiming
import MindFormal.Chapters.Ch17.PartnerCertificate
import MindFormal.Chapters.Ch17.PartnerInformation
import MindFormal.Chapters.Ch17.PartnerProbe
import MindFormal.Chapters.Ch17.PartnerWriter
import MindFormal.Chapters.Ch17.PayCredit
import MindFormal.Chapters.Ch17.PayNative
import MindFormal.Chapters.Ch17.ReceiptAcquisition
import MindFormal.Chapters.Ch17.ReceiptPassing
import MindFormal.Chapters.Ch17.ClausePackages
import MindFormal.Chapters.Ch17.ConstantReadout
import MindFormal.Chapters.Ch17.ConstantReadoutRecords
import MindFormal.Chapters.Ch17.FocalMatching
import MindFormal.Chapters.Ch17.ForecastFilters
import MindFormal.Chapters.Ch17.ForecastNative
import MindFormal.Chapters.Ch17.PolicyCoverage
import MindFormal.Chapters.Ch17.PolicyTelescoping
import MindFormal.Chapters.Ch17.PolicyTests
import MindFormal.Chapters.Ch17.RecordLearners
import MindFormal.Chapters.Ch17.RecordPayoff
import MindFormal.Chapters.Ch17.ReplayAccounting
import MindFormal.Chapters.Ch17.ReplayCredit
import MindFormal.Chapters.Ch17.ReplayLoad
import MindFormal.Chapters.Ch17.ReplayPulse
import MindFormal.Chapters.Ch17.SequentialConsistency
import MindFormal.Chapters.Ch17.EquilibriumMap
import MindFormal.Chapters.Ch17.GaussianQuantal
import MindFormal.Chapters.Ch17.NativeSettledBalance
import MindFormal.Chapters.Ch17.Messages
import MindFormal.Chapters.Ch17.Settled
import MindFormal.Chapters.Ch17.StageTests
import MindFormal.Run.CompletedBalance
import MindFormal.Run.CompletedKernel
import MindFormal.Run.CompletedMarkLimit
import MindFormal.Run.CompletedMarkRows
import MindFormal.Run.CompletedTraceBalance
import MindFormal.Run.PhysicalGroupGlobal
import MindFormal.Tools.FellerInvariant
import MindFormal.Tools.FiniteDecisionTests
import MindFormal.Tools.KernelDerivative
import MindFormal.Tools.KernelResponse
import MindFormal.Tools.MinorizedInvariant
import MindTag
import MindFormal.Chapters.Ch17.AffineMessages
import MindFormal.Chapters.Ch17.AllocationComparisons
import MindFormal.Chapters.Ch17.AllocationLocation
import MindFormal.Chapters.Ch17.AllocationMeans
import MindFormal.Chapters.Ch17.AllocationMenus
import MindFormal.Chapters.Ch17.DirectorDiagnostic
import MindFormal.Chapters.Ch17.GumbelComparison
import MindFormal.Chapters.Ch17.GumbelGaps
import MindFormal.Chapters.Ch17.GumbelNative
import MindFormal.Chapters.Ch17.MessageApplications
import MindFormal.Chapters.Ch17.RecordMeans
import MindFormal.Chapters.Ch17.ContractPerformance.Comparison
import MindFormal.Chapters.Ch17.ContractPerformance.Necessity
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Chapter 17: L32 statements and readings, applying existing proofs unchanged.
Entry-only tags keep their exact narrower scope; clause tags await the reader. -/
namespace MindFormal
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
universe u_1 u_2 u_3 u_4 u_5 u_6 u_7 u_8 u_9 u_10 u_11 u_12 u_13 u_14 u_15 u_16

/-- 19.13; ORDER L32. P: the finite heterogeneous equation architecture, completed Brownian ground,
starts, admissions and ConstantInstanceNoise loadings, the specified HomogeneousGroupWorld with
causal memory/input program and its restricted cut-valid composition law, and the declared
native completion menu. All physical coordinates, live pulses, both clocks and world memory
remain. This is entry-only at constant loading, narrower than every admitted mind. It states
this world class exactly; equivalence with all GN6 well-posed causal couplings with sufficient
retained state is not proved here. The actual completed native coordinate equation retains its
complete forcing integral, stopped driver and actual floor push. P: the chosen entering
state/source pair and coordinate. E: none beyond the declared native domain. It accounts for
encountered learning rather than substituting averaged payoff updates. U: none at this
restricted scope. Named parameters and hypotheses: `Ω`, `A`, `_inst`, `_inst_1`, `_inst_2`, `N`,
`n`, `T`, `Λ`, `_inst_3`, `_inst_4`, `J`, `_inst_5`, `I`, `G`, `W`, `admission`, `constant`,
`complete`, `start`, `H`, `participants`, `p`, `a`, `j`. Existing source:
HomogeneousGroupWorld.completed_coordinate_equation. -/
@[clause "19.13"]
theorem result_19_13_native_coordinate
    {Ω : Type u_1} {A : Type u_2}
      [_inst : MeasurableSpace Ω] [_inst_1 : Fintype A] [_inst_2 : Nonempty A] {N n : A → ℕ} {T : A → Type u_3}
      {Λ : A → Type u_4} [_inst_3 : (a : A) → Fintype (T a)] [_inst_4 : (a : A) → Fintype (Λ a)] {J : Type u_5}
      [_inst_5 : Fintype J] {I : (a : A) → MindFormal.EquationInstance (N a) (n a) (T a) (Λ a) J}
      {G : MindFormal.EquationGround Ω J} (W : MindFormal.HomogeneousGroupWorld I G)
      (admission : ∀ (a : A), MindFormal.InstanceAdmission (I a))
      (constant : (a : A) → MindFormal.ConstantInstanceNoise (I a)) (complete : MindFormal.CompletedEquationGround G)
      (start : (a : A) → MindFormal.EquationStart G (N a) (n a) (T a) (Λ a)) (H : NNReal)
      (participants : MindFormal.CompletionMenu (W.program admission constant complete start H).State A H.toReal)
      (p : (W.program admission constant complete start H).State × (J ⊕ W.world.Private → C(NNReal, ℝ))) (a : A)
      (j : MindFormal.CoordinateIndex (Fin (N a)) (n a) (T a) (Λ a)) :
    ((W.completedUpdate admission constant complete start H participants p).1 a).1.val j - (p.1.1 a).1.val j =
        (∫ (t : ℝ) in OfNat.ofNat 0..(W.completionCut admission constant complete start H participants p).val,
              ((W.program admission constant complete start H).residual p).forcing a t j) +
            DFunLike.coe ((W.program admission constant complete start H).driver p.2 a)
              (W.completionCut admission constant complete start H participants p) j +
          ((W.program admission constant complete start H).residual p).push a
            (W.completionCut admission constant complete start H participants p) j :=
  @MindFormal.HomogeneousGroupWorld.completed_coordinate_equation Ω A _inst _inst_1 _inst_2 N n T Λ _inst_3 _inst_4 J _inst_5 I G W admission constant complete start H participants p a j

/-- 19.13; ORDER L32. P: the finite heterogeneous equation architecture, completed Brownian ground,
starts, admissions and ConstantInstanceNoise loadings, the specified HomogeneousGroupWorld with
causal memory/input program and its restricted cut-valid composition law, and the declared
native completion menu. All physical coordinates, live pulses, both clocks and world memory
remain. This is entry-only at constant loading, narrower than every admitted mind. It states
this world class exactly; equivalence with all GN6 well-posed causal couplings with sufficient
retained state is not proved here. P: entering probability, finite measurable complete-record
mark, free flag and act read. The completed free-act probability equals the ratio of the
integrated conditional rows of this same native kernel. No invariant or positive-mass premise is
added to this algebraic identity; its stationary application uses the entry's invariant
positive-free component. U: none at this restricted scope. Named parameters and hypotheses: `Ω`,
`A`, `_inst`, `_inst_1`, `_inst_2`, `N`, `n`, `T`, `Λ`, `_inst_3`, `_inst_4`, `J`, `_inst_5`,
`I`, `G`, `W`, `admission`, `constant`, `complete`, `start`, `R`, `_inst_6`, `_inst_7`,
`_inst_8`, `H`, `participants`, `π`, `_inst_9`, `mark`, `hm`, `ok`, `C`, `_inst_10`, `read`,
`c`. Existing source: HomogeneousGroupWorld.completed_price_eq_ratio. -/
@[clause "19.13"]
theorem result_19_13_native_free_ratio
    {Ω : Type u_1} {A : Type u_2} [_inst : MeasurableSpace Ω]
      [_inst_1 : Fintype A] [_inst_2 : Nonempty A] {N n : A → ℕ} {T : A → Type u_3} {Λ : A → Type u_4}
      [_inst_3 : (a : A) → Fintype (T a)] [_inst_4 : (a : A) → Fintype (Λ a)] {J : Type u_5} [_inst_5 : Fintype J]
      {I : (a : A) → MindFormal.EquationInstance (N a) (n a) (T a) (Λ a) J} {G : MindFormal.EquationGround Ω J}
      (W : MindFormal.HomogeneousGroupWorld I G) (admission : ∀ (a : A), MindFormal.InstanceAdmission (I a))
      (constant : (a : A) → MindFormal.ConstantInstanceNoise (I a)) (complete : MindFormal.CompletedEquationGround G)
      (start : (a : A) → MindFormal.EquationStart G (N a) (n a) (T a) (Λ a)) {R : Type u_6} [_inst_6 : Fintype R]
      [_inst_7 : MeasurableSpace R] [_inst_8 : MeasurableSingletonClass R] (H : NNReal)
      (participants : MindFormal.CompletionMenu (W.program admission constant complete start H).State A H.toReal)
      (π : MeasureTheory.Measure (W.program admission constant complete start H).State)
      [_inst_9 : MeasureTheory.IsProbabilityMeasure π]
      (mark : (W.program admission constant complete start H).Record × NNReal → R) (hm : Measurable mark) (ok : R → Bool)
      {C : Type u_7} [_inst_10 : DecidableEq C] (read : R → C) (c : C) :
    (W.completedMarkedLaw admission constant complete start H participants π mark hm).price ok read c =
        MindFormal.KernelPoisson.freeRatio π
          (W.completedMarkRow admission constant complete start H participants mark fun (r : R) =>
            ok r && Decidable.decide (read r = c))
          (W.completedMarkRow admission constant complete start H participants mark ok) :=
  @MindFormal.HomogeneousGroupWorld.completed_price_eq_ratio Ω A _inst _inst_1 _inst_2 N n T Λ _inst_3 _inst_4 J _inst_5 I G W admission constant complete start R _inst_6 _inst_7 _inst_8 H participants π _inst_9 mark hm ok C _inst_10 read c

/-- 19.13; ORDER L32. P: M is any normalized finite parent mark law, free its flag and act its
finite act read. E: positiveFree is strictly positive retained free mass. Restriction and
normalization give a nonnegative probability summing to one; forced and no-act outcomes stay in
the parent law. This is an arbitrary-distribution theorem with no noise restriction; native
kernel identification remains entry-only. Named parameters and hypotheses: `R`, `C`, `_inst`,
`_inst_1`, `_inst_2`, `M`, `free`, `act`, `positiveFree`. Existing source:
Settled.free_encounter_read_finite_corner. -/
@[clause "19.13" 3]
theorem result_19_13_free_normalization
    {R : Type u_1} {C : Type u_2} [_inst : Fintype R]
      [_inst_1 : Fintype C] [_inst_2 : DecidableEq C] (M : MindFormal.MarkedMass R) (free : R → Bool) (act : R → C)
      (positiveFree : OfNat.ofNat 0 < M.accepted free) :
    (∀ (c : C),
          OfNat.ofNat 0 ≤ (∑ r : R, if free r = Bool.true ∧ act r = c then M.mass r else OfNat.ofNat 0) / M.accepted free) ∧
        ∑ c : C, (∑ r : R, if free r = Bool.true ∧ act r = c then M.mass r else OfNat.ofNat 0) / M.accepted free =
          OfNat.ofNat 1 :=
  @MindFormal.Settled.free_encounter_read_finite_corner R C _inst _inst_1 _inst_2 M free act positiveFree

/-- 19.13; ORDER L32. P: the finite heterogeneous equation architecture, completed Brownian ground,
starts, admissions and ConstantInstanceNoise loadings, the specified HomogeneousGroupWorld with
causal memory/input program and its restricted cut-valid composition law, and the declared
native completion menu. All physical coordinates, live pulses, both clocks and world memory
remain. This is entry-only at constant loading, narrower than every admitted mind. It states
this world class exactly; equivalence with all GN6 well-posed causal couplings with sufficient
retained state is not proved here. P: entering probability and real complete-state read. E: the
read's absolute native time-occupation moment. The signed occupation integral is its expected
within-encounter time integral divided by mean duration. This identity alone asserts no
stationary time splice or invariant existence. U: none at this restricted scope. Named
parameters and hypotheses: `Ω`, `A`, `_inst`, `_inst_1`, `_inst_2`, `N`, `n`, `T`, `Λ`,
`_inst_3`, `_inst_4`, `J`, `_inst_5`, `I`, `G`, `W`, `admission`, `constant`, `complete`,
`start`, `H`, `participants`, `π`, `_inst_extra_22`, `f`, `hf`, `hi`. Existing source:
HomogeneousGroupWorld.completedOccupation_integral. -/
@[clause "19.13"]
theorem result_19_13_duration_occupation
    {Ω : Type u_1} {A : Type u_2}
      [_inst : MeasurableSpace Ω] [_inst_1 : Fintype A] [_inst_2 : Nonempty A] {N n : A → ℕ} {T : A → Type u_3}
      {Λ : A → Type u_4} [_inst_3 : (a : A) → Fintype (T a)] [_inst_4 : (a : A) → Fintype (Λ a)] {J : Type u_5}
      [_inst_5 : Fintype J] {I : (a : A) → MindFormal.EquationInstance (N a) (n a) (T a) (Λ a) J}
      {G : MindFormal.EquationGround Ω J} (W : MindFormal.HomogeneousGroupWorld I G)
      (admission : ∀ (a : A), MindFormal.InstanceAdmission (I a))
      (constant : (a : A) → MindFormal.ConstantInstanceNoise (I a)) (complete : MindFormal.CompletedEquationGround G)
      (start : (a : A) → MindFormal.EquationStart G (N a) (n a) (T a) (Λ a)) (H : NNReal)
      (participants : MindFormal.CompletionMenu (W.program admission constant complete start H).State A H.toReal)
      (π : MeasureTheory.Measure (W.program admission constant complete start H).State)
      [_inst_extra_22 : MeasureTheory.IsProbabilityMeasure π] (f : (W.program admission constant complete start H).State → ℝ)
      (hf : Measurable f)
      (hi :
        MeasureTheory.Integrable
          (fun
              (q :
                ((W.program admission constant complete start H).State ×
                    ((j : J ⊕ (W.group admission constant complete start).world.Private) → C(NNReal, ℝ))) ×
                  ℝ) =>
            f
              (W.stateAt admission constant complete start H q.1
                (Set.projIcc (OfNat.ofNat 0) H.toReal (NNReal.coe_nonneg H) q.2)))
          (MindFormal.DurationOccupation.timeMeasure (π.prod (W.group admission constant complete start).freshLaw)
            ((W.program admission constant complete start H).stepDuration participants))) :
    ∫ (z : (W.program admission constant complete start H).State),
          f z ∂W.completedOccupation admission constant complete start H participants π =
        (MindFormal.DurationOccupation.mean (π.prod (W.group admission constant complete start).freshLaw)
                ((W.program admission constant complete start H).stepDuration participants)).toReal⁻¹ *
          ∫ (p :
            (W.program admission constant complete start H).State ×
              ((j : J ⊕ (W.group admission constant complete start).world.Private) → C(NNReal, ℝ))),
            ∫ (t : ℝ) in
              Set.Ico (OfNat.ofNat 0) ((W.program admission constant complete start H).stepDuration participants p).toReal,
              f
                (W.stateAt admission constant complete start H p
                  (Set.projIcc (OfNat.ofNat 0) H.toReal (NNReal.coe_nonneg H)
                    t)) ∂volume ∂(π.prod (W.group admission constant complete start).freshLaw) :=
  @MindFormal.HomogeneousGroupWorld.completedOccupation_integral Ω A _inst _inst_1 _inst_2 N n T Λ _inst_3 _inst_4 J _inst_5 I G W admission constant complete start H participants π _inst_extra_22 f hf hi

/-- 19.13; ORDER L32. P: the finite heterogeneous equation architecture, completed Brownian ground,
starts, admissions and ConstantInstanceNoise loadings, the specified HomogeneousGroupWorld with
causal memory/input program and its restricted cut-valid composition law, and the declared
native completion menu. All physical coordinates, live pulses, both clocks and world memory
remain. This is entry-only at constant loading, narrower than every admitted mind. It states
this world class exactly; equivalence with all GN6 well-posed causal couplings with sufficient
retained state is not proved here. Conclusion: the full gain-weighted relation balance, with
prediction error and binding retained. P: the player and exact coordinate/trace/kind/horizon
indices. E: invariant probability, positive mean completed duration, incoming-coordinate first
moment, the line's separate absolute occupation moments and actual activity-push moment where
required. The deadline supplies finite duration; driver centering is proved in the existing
source. All stationary holds are ordinary E hypotheses, not supplied proof steps. U: none at
this restricted scope. Named parameters and hypotheses: `Ω`, `A`, `_inst`, `_inst_1`, `_inst_2`,
`N`, `n`, `T`, `Λ`, `_inst_3`, `_inst_4`, `J`, `_inst_5`, `I`, `G`, `W`, `admission`,
`constant`, `complete`, `start`, `H`, `participants`, `π`, `_inst_extra_22`, `invariant`,
`positive`, `a`, `i`, `j`, `h0`, `hW`, `hC`, `hE`. Existing source:
HomogeneousGroupWorld.completed_relation_occupation_balance. -/
@[clause "19.13"]
theorem result_19_13_relation_balance
    {Ω : Type u_1} {A : Type u_2}
      [_inst : MeasurableSpace Ω] [_inst_1 : Fintype A] [_inst_2 : Nonempty A] {N n : A → ℕ} {T : A → Type u_3}
      {Λ : A → Type u_4} [_inst_3 : (a : A) → Fintype (T a)] [_inst_4 : (a : A) → Fintype (Λ a)] {J : Type u_5}
      [_inst_5 : Fintype J] {I : (a : A) → MindFormal.EquationInstance (N a) (n a) (T a) (Λ a) J}
      {G : MindFormal.EquationGround Ω J} (W : MindFormal.HomogeneousGroupWorld I G)
      (admission : ∀ (a : A), MindFormal.InstanceAdmission (I a))
      (constant : (a : A) → MindFormal.ConstantInstanceNoise (I a)) (complete : MindFormal.CompletedEquationGround G)
      (start : (a : A) → MindFormal.EquationStart G (N a) (n a) (T a) (Λ a)) (H : NNReal)
      (participants : MindFormal.CompletionMenu (W.program admission constant complete start H).State A H.toReal)
      (π : MeasureTheory.Measure (W.program admission constant complete start H).State)
      [_inst_extra_22 : MeasureTheory.IsProbabilityMeasure π]
      (invariant : π.bind (DFunLike.coe (W.completedKernel admission constant complete start H participants)) = π)
      (positive :
        MindFormal.DurationOccupation.mean (π.prod (W.group admission constant complete start).freshLaw)
            ((W.program admission constant complete start H).stepDuration participants) ≠
          OfNat.ofNat 0)
      (a : A) (i j : Fin (N a))
      (h0 :
        MeasureTheory.Integrable
          (fun (p : (W.program admission constant complete start H).State × (J ⊕ W.world.Private → C(NNReal, ℝ))) =>
            MindFormal.mindRelation (p.1.1 a).1.val i j)
          (π.prod (W.group admission constant complete start).freshLaw))
      (hW :
        MeasureTheory.Integrable
          (fun (z : MindFormal.CurrentGroupState A N n T Λ W.world.Memory) => W.weightedRelation z a i j)
          (W.completedOccupation admission constant complete start H participants π))
      (hC :
        MeasureTheory.Integrable
          (fun (z : MindFormal.CurrentGroupState A N n T Λ W.world.Memory) => W.weightedPresence z a i j)
          (W.completedOccupation admission constant complete start H participants π))
      (hE :
        MeasureTheory.Integrable
          (fun (z : MindFormal.CurrentGroupState A N n T Λ W.world.Memory) => W.weightedPredictionError z a i j)
          (W.completedOccupation admission constant complete start H participants π)) :
    ∫ (z : (W.program admission constant complete start H).State),
          W.weightedRelation z a i j ∂W.completedOccupation admission constant complete start H participants π =
        ∫ (z : (W.program admission constant complete start H).State),
            W.weightedPresence z a i j ∂W.completedOccupation admission constant complete start H participants π +
          (OfNat.ofNat 1 - (I a).β) / (I a).β *
            ∫ (z : (W.program admission constant complete start H).State),
              W.weightedPredictionError z a i j ∂W.completedOccupation admission constant complete start H participants π :=
  @MindFormal.HomogeneousGroupWorld.completed_relation_occupation_balance Ω A _inst _inst_1 _inst_2 N n T Λ _inst_3 _inst_4 J _inst_5 I G W admission constant complete start H participants π _inst_extra_22 invariant positive a i j h0 hW hC hE

/-- 19.13; ORDER L32. P: the finite heterogeneous equation architecture, completed Brownian ground,
starts, admissions and ConstantInstanceNoise loadings, the specified HomogeneousGroupWorld with
causal memory/input program and its restricted cut-valid composition law, and the declared
native completion menu. All physical coordinates, live pulses, both clocks and world memory
remain. This is entry-only at constant loading, narrower than every admitted mind. It states
this world class exactly; equivalence with all GN6 well-posed causal couplings with sufficient
retained state is not proved here. Conclusion: zero full writer expectation for the separately
named value kind and horizon. P: the player and exact coordinate/trace/kind/horizon indices. E:
invariant probability, positive mean completed duration, incoming-coordinate first moment, the
line's separate absolute occupation moments and actual activity-push moment where required. The
deadline supplies finite duration; driver centering is proved in the existing source. All
stationary holds are ordinary E hypotheses, not supplied proof steps. U: none at this restricted
scope. Named parameters and hypotheses: `Ω`, `A`, `_inst`, `_inst_1`, `_inst_2`, `N`, `n`, `T`,
`Λ`, `_inst_3`, `_inst_4`, `J`, `_inst_5`, `I`, `G`, `W`, `admission`, `constant`, `complete`,
`start`, `H`, `participants`, `π`, `_inst_extra_22`, `invariant`, `positive`, `a`, `i`, `b`,
`t`, `h0`, `hf`. Existing source: HomogeneousGroupWorld.completed_value_occupation_balance. -/
@[clause "19.13"]
theorem result_19_13_value_balance
    {Ω : Type u_1} {A : Type u_2}
      [_inst : MeasurableSpace Ω] [_inst_1 : Fintype A] [_inst_2 : Nonempty A] {N n : A → ℕ} {T : A → Type u_3}
      {Λ : A → Type u_4} [_inst_3 : (a : A) → Fintype (T a)] [_inst_4 : (a : A) → Fintype (Λ a)] {J : Type u_5}
      [_inst_5 : Fintype J] {I : (a : A) → MindFormal.EquationInstance (N a) (n a) (T a) (Λ a) J}
      {G : MindFormal.EquationGround Ω J} (W : MindFormal.HomogeneousGroupWorld I G)
      (admission : ∀ (a : A), MindFormal.InstanceAdmission (I a))
      (constant : (a : A) → MindFormal.ConstantInstanceNoise (I a)) (complete : MindFormal.CompletedEquationGround G)
      (start : (a : A) → MindFormal.EquationStart G (N a) (n a) (T a) (Λ a)) (H : NNReal)
      (participants : MindFormal.CompletionMenu (W.program admission constant complete start H).State A H.toReal)
      (π : MeasureTheory.Measure (W.program admission constant complete start H).State)
      [_inst_extra_22 : MeasureTheory.IsProbabilityMeasure π]
      (invariant : π.bind (DFunLike.coe (W.completedKernel admission constant complete start H participants)) = π)
      (positive :
        MindFormal.DurationOccupation.mean (π.prod (W.group admission constant complete start).freshLaw)
            ((W.program admission constant complete start H).stepDuration participants) ≠
          OfNat.ofNat 0)
      (a : A) (i : Fin (N a)) (b : Fin (n a)) (t : T a)
      (h0 :
        MeasureTheory.Integrable
          (fun (p : (W.program admission constant complete start H).State × (J ⊕ W.world.Private → C(NNReal, ℝ))) =>
            MindFormal.mindValue (p.1.1 a).1.val i b t)
          (π.prod (W.group admission constant complete start).freshLaw))
      (hf :
        MeasureTheory.Integrable
          (fun (z : MindFormal.CurrentGroupState A N n T Λ W.world.Memory) => W.currentValueWriter z a i b t)
          (W.completedOccupation admission constant complete start H participants π)) :
    ∫ (z : (W.program admission constant complete start H).State),
          W.currentValueWriter z a i b t ∂W.completedOccupation admission constant complete start H participants π =
        OfNat.ofNat 0 :=
  @MindFormal.HomogeneousGroupWorld.completed_value_occupation_balance Ω A _inst _inst_1 _inst_2 N n T Λ _inst_3 _inst_4 J _inst_5 I G W admission constant complete start H participants π _inst_extra_22 invariant positive a i b t h0 hf

/-- 19.13; ORDER L32. P: the finite heterogeneous equation architecture, completed Brownian ground,
starts, admissions and ConstantInstanceNoise loadings, the specified HomogeneousGroupWorld with
causal memory/input program and its restricted cut-valid composition law, and the declared
native completion menu. All physical coordinates, live pulses, both clocks and world memory
remain. This is entry-only at constant loading, narrower than every admitted mind. It states
this world class exactly; equivalence with all GN6 well-posed causal couplings with sufficient
retained state is not proved here. Conclusion: equal trace and activity occupation means. P: the
player and exact coordinate/trace/kind/horizon indices. E: invariant probability, positive mean
completed duration, incoming-coordinate first moment, the line's separate absolute occupation
moments and actual activity-push moment where required. The deadline supplies finite duration;
driver centering is proved in the existing source. All stationary holds are ordinary E
hypotheses, not supplied proof steps. U: none at this restricted scope. Named parameters and
hypotheses: `Ω`, `A`, `_inst`, `_inst_1`, `_inst_2`, `N`, `n`, `T`, `Λ`, `_inst_3`, `_inst_4`,
`J`, `_inst_5`, `I`, `G`, `W`, `admission`, `constant`, `complete`, `start`, `H`,
`participants`, `π`, `_inst_extra_22`, `invariant`, `positive`, `a`, `i`, `l`, `h0`, `hx`, `hr`.
Existing source: HomogeneousGroupWorld.completed_trace_occupation_balance. -/
@[clause "19.13"]
theorem result_19_13_trace_balance
    {Ω : Type u_1} {A : Type u_2}
      [_inst : MeasurableSpace Ω] [_inst_1 : Fintype A] [_inst_2 : Nonempty A] {N n : A → ℕ} {T : A → Type u_3}
      {Λ : A → Type u_4} [_inst_3 : (a : A) → Fintype (T a)] [_inst_4 : (a : A) → Fintype (Λ a)] {J : Type u_5}
      [_inst_5 : Fintype J] {I : (a : A) → MindFormal.EquationInstance (N a) (n a) (T a) (Λ a) J}
      {G : MindFormal.EquationGround Ω J} (W : MindFormal.HomogeneousGroupWorld I G)
      (admission : ∀ (a : A), MindFormal.InstanceAdmission (I a))
      (constant : (a : A) → MindFormal.ConstantInstanceNoise (I a)) (complete : MindFormal.CompletedEquationGround G)
      (start : (a : A) → MindFormal.EquationStart G (N a) (n a) (T a) (Λ a)) (H : NNReal)
      (participants : MindFormal.CompletionMenu (W.program admission constant complete start H).State A H.toReal)
      (π : MeasureTheory.Measure (W.program admission constant complete start H).State)
      [_inst_extra_22 : MeasureTheory.IsProbabilityMeasure π]
      (invariant : π.bind (DFunLike.coe (W.completedKernel admission constant complete start H participants)) = π)
      (positive :
        MindFormal.DurationOccupation.mean (π.prod (W.group admission constant complete start).freshLaw)
            ((W.program admission constant complete start H).stepDuration participants) ≠
          OfNat.ofNat 0)
      (a : A) (i : Fin (N a)) (l : Λ a)
      (h0 :
        MeasureTheory.Integrable
          (fun (p : (W.program admission constant complete start H).State × (J ⊕ W.world.Private → C(NNReal, ℝ))) =>
            MindFormal.mindTrace (p.1.1 a).1.val i l)
          (π.prod (W.group admission constant complete start).freshLaw))
      (hx :
        MeasureTheory.Integrable
          (fun
              (q :
                ((W.program admission constant complete start H).State ×
                    ((j : J ⊕ (W.group admission constant complete start).world.Private) → C(NNReal, ℝ))) ×
                  ℝ) =>
            MindFormal.mindActivity
              ((W.stateAt admission constant complete start H q.1
                        (Set.projIcc (OfNat.ofNat 0) H.toReal (NNReal.coe_nonneg H) q.2)).1
                    a).1.val
              i)
          (MindFormal.DurationOccupation.timeMeasure (π.prod (W.group admission constant complete start).freshLaw)
            ((W.program admission constant complete start H).stepDuration participants)))
      (hr :
        MeasureTheory.Integrable
          (fun
              (q :
                ((W.program admission constant complete start H).State ×
                    ((j : J ⊕ (W.group admission constant complete start).world.Private) → C(NNReal, ℝ))) ×
                  ℝ) =>
            MindFormal.mindTrace
              ((W.stateAt admission constant complete start H q.1
                        (Set.projIcc (OfNat.ofNat 0) H.toReal (NNReal.coe_nonneg H) q.2)).1
                    a).1.val
              i l)
          (MindFormal.DurationOccupation.timeMeasure (π.prod (W.group admission constant complete start).freshLaw)
            ((W.program admission constant complete start H).stepDuration participants))) :
    ∫ (z : (W.program admission constant complete start H).State),
          MindFormal.mindTrace (z.1 a).1.val i l ∂W.completedOccupation admission constant complete start H participants π =
        ∫ (z : (W.program admission constant complete start H).State),
          MindFormal.mindActivity (z.1 a).1.val i ∂W.completedOccupation admission constant complete start H participants π :=
  @MindFormal.HomogeneousGroupWorld.completed_trace_occupation_balance Ω A _inst _inst_1 _inst_2 N n T Λ _inst_3 _inst_4 J _inst_5 I G W admission constant complete start H participants π _inst_extra_22 invariant positive a i l h0 hx hr

/-- 19.13; ORDER L32. P: the finite heterogeneous equation architecture, completed Brownian ground,
starts, admissions and ConstantInstanceNoise loadings, the specified HomogeneousGroupWorld with
causal memory/input program and its restricted cut-valid composition law, and the declared
native completion menu. All physical coordinates, live pulses, both clocks and world memory
remain. This is entry-only at constant loading, narrower than every admitted mind. It states
this world class exactly; equivalence with all GN6 well-posed causal couplings with sufficient
retained state is not proved here. Conclusion: nu times mean activity-minus-target equals the
nonnegative actual floor-push rate. P: the player and exact coordinate/trace/kind/horizon
indices. E: invariant probability, positive mean completed duration, incoming-coordinate first
moment, the line's separate absolute occupation moments and actual activity-push moment where
required. The deadline supplies finite duration; driver centering is proved in the existing
source. All stationary holds are ordinary E hypotheses, not supplied proof steps. U: none at
this restricted scope. Named parameters and hypotheses: `Ω`, `A`, `_inst`, `_inst_1`, `_inst_2`,
`N`, `n`, `T`, `Λ`, `_inst_3`, `_inst_4`, `J`, `_inst_5`, `I`, `G`, `W`, `admission`,
`constant`, `complete`, `start`, `H`, `participants`, `π`, `_inst_extra_22`, `invariant`,
`positive`, `a`, `i`, `h0`, `hx`, `hT`, `hp`. Existing source:
HomogeneousGroupWorld.completed_activity_occupation_balance. -/
@[clause "19.13"]
theorem result_19_13_activity_balance
    {Ω : Type u_1} {A : Type u_2}
      [_inst : MeasurableSpace Ω] [_inst_1 : Fintype A] [_inst_2 : Nonempty A] {N n : A → ℕ} {T : A → Type u_3}
      {Λ : A → Type u_4} [_inst_3 : (a : A) → Fintype (T a)] [_inst_4 : (a : A) → Fintype (Λ a)] {J : Type u_5}
      [_inst_5 : Fintype J] {I : (a : A) → MindFormal.EquationInstance (N a) (n a) (T a) (Λ a) J}
      {G : MindFormal.EquationGround Ω J} (W : MindFormal.HomogeneousGroupWorld I G)
      (admission : ∀ (a : A), MindFormal.InstanceAdmission (I a))
      (constant : (a : A) → MindFormal.ConstantInstanceNoise (I a)) (complete : MindFormal.CompletedEquationGround G)
      (start : (a : A) → MindFormal.EquationStart G (N a) (n a) (T a) (Λ a)) (H : NNReal)
      (participants : MindFormal.CompletionMenu (W.program admission constant complete start H).State A H.toReal)
      (π : MeasureTheory.Measure (W.program admission constant complete start H).State)
      [_inst_extra_22 : MeasureTheory.IsProbabilityMeasure π]
      (invariant : π.bind (DFunLike.coe (W.completedKernel admission constant complete start H participants)) = π)
      (positive :
        MindFormal.DurationOccupation.mean (π.prod (W.group admission constant complete start).freshLaw)
            ((W.program admission constant complete start H).stepDuration participants) ≠
          OfNat.ofNat 0)
      (a : A) (i : Fin (N a))
      (h0 :
        MeasureTheory.Integrable
          (fun (p : (W.program admission constant complete start H).State × (J ⊕ W.world.Private → C(NNReal, ℝ))) =>
            MindFormal.mindActivity (p.1.1 a).1.val i)
          (π.prod (W.group admission constant complete start).freshLaw))
      (hx :
        MeasureTheory.Integrable
          (fun (z : (W.program admission constant complete start H).State) => MindFormal.mindActivity (z.1 a).1.val i)
          (W.completedOccupation admission constant complete start H participants π))
      (hT :
        MeasureTheory.Integrable (fun (z : MindFormal.CurrentGroupState A N n T Λ W.world.Memory) => W.currentTarget z a i)
          (W.completedOccupation admission constant complete start H participants π))
      (hp :
        MeasureTheory.Integrable (W.completedPush admission constant complete start H participants a (Sum.inr (Sum.inl i)))
          (π.prod (W.group admission constant complete start).freshLaw)) :
    (I a).activity.ν *
            (∫ (z : (W.program admission constant complete start H).State),
                MindFormal.mindActivity (z.1 a).1.val
                  i ∂W.completedOccupation admission constant complete start H participants π -
              ∫ (z : (W.program admission constant complete start H).State),
                W.currentTarget z a i ∂W.completedOccupation admission constant complete start H participants π) =
          W.completedPushRate admission constant complete start H participants π a (Sum.inr (Sum.inl i)) ∧
        OfNat.ofNat 0 ≤ W.completedPushRate admission constant complete start H participants π a (Sum.inr (Sum.inl i)) :=
  @MindFormal.HomogeneousGroupWorld.completed_activity_occupation_balance Ω A _inst _inst_1 _inst_2 N n T Λ _inst_3 _inst_4 J _inst_5 I G W admission constant complete start H participants π _inst_extra_22 invariant positive a i h0 hx hT hp

/-- 19.13; ORDER S288. P: G is any PhysicalGroupGlobalData realization, H a nonnegative horizon and
c a player/native-clock pair. Its actual global record has at most one plus floor(H/pause)
events, including endpoint hits. G's driver is an arbitrary continuous additive path with zero
trace components; there is no ConstantInstanceNoise or HomogeneousGroupWorld parameter. The
count follows from the built native refractory spacing theorem and does not require a
state-independent innovation law. This remains entry-only because the wrapper does not identify
the complete book class of native group records/worlds with its G. The missing next work is that
native application, not a general state-dependent group solver.
Named parameters and hypotheses: `A`, `N`, `n`, `T`, `Λ`, `_inst`, `_inst_1`,
`_inst_2`, `_inst_3`, `G`, `H`, `c`. Existing source: physicalGroupGlobal_event_count. -/
@[clause "19.13"]
theorem result_19_13_timing_bound
    {A : Type u_1} {N n : A → ℕ} {T : A → Type u_2} {Λ : A → Type u_3}
      [_inst : (a : A) → Fintype (T a)] [_inst_1 : (a : A) → Fintype (Λ a)] [_inst_2 : Fintype A] [_inst_3 : Nonempty A]
      (G : MindFormal.PhysicalGroupGlobalData A N n T Λ) (H : NNReal) (c : A × Bool) :
    {j : ℕ | MindFormal.censorNativeEvent H.toReal (G.event c j) ≠ Option.none}.Finite ∧
        {j : ℕ | MindFormal.censorNativeEvent H.toReal (G.event c j) ≠ Option.none}.ncard ≤
          OfNat.ofNat 1 + ⌊H.toReal / G.pause c.1 c.2⌋₊ :=
  @MindFormal.physicalGroupGlobal_event_count A N n T Λ _inst _inst_1 _inst_2 _inst_3 G H c

/-- 19.13; ORDER L32. P: X is any measurable retained state space; kappa,kappaprime are Markov
kernels, nu a probability reference, epsilon and m the block parameters, pi,piprime selected
invariant probabilities, and G,Gprime,w,wprime bounded measurable numerator/free rows with the
displayed bounds. E: hepsilon,positiveepsilon,hm,minor give positive baseline block
minorization; invariant,invariantprime and positive,positiveprime are the two components'
invariance and free-mass holds. The existing source constructs the centered Poisson series and
proves the exact signed response including changed future transitions. No state-dependent group
solve is presumed; this is the full arbitrary-kernel formula. Named parameters and hypotheses:
`X`, `_inst`, `κ`, `κ'`, `_inst_extra_3`, `_inst_extra_4`, `ν`, `_inst_extra_6`, `ε`, `hε`,
`positiveε`, `m`, `hm`, `minor`, `π`, `π'`, `_inst_extra_14`, `_inst_extra_15`, `invariant`,
`invariant'`, `G`, `G'`, `w`, `w'`, `hG`, `hG'`, `hw`, `hw'`, `CG`, `CG'`, `Cw`, `Cw'`, `bG`,
`bG'`, `bw`, `bw'`, `positive`, `positive'`. Existing source:
KernelPoisson.freeRatio_difference. -/
@[clause "19.13" 11]
theorem result_19_13_kernel_response
    {X : Type u_1} [_inst : MeasurableSpace X]
      (κ κ' : ProbabilityTheory.Kernel X X) [_inst_extra_3 : ProbabilityTheory.IsMarkovKernel κ] [_inst_extra_4 : ProbabilityTheory.IsMarkovKernel κ']
      (ν : MeasureTheory.Measure X) [_inst_extra_6 : MeasureTheory.IsProbabilityMeasure ν] (ε : ENNReal) (hε : ε ≤ OfNat.ofNat 1)
      (positiveε : ε ≠ OfNat.ofNat 0) (m : ℕ) (hm : OfNat.ofNat 0 < m)
      (minor : ∀ (x : X), ε • ν ≤ DFunLike.coe (MindFormal.MinorizedInvariant.power κ m) x) (π π' : MeasureTheory.Measure X)
      [_inst_extra_14 : MeasureTheory.IsProbabilityMeasure π] [_inst_extra_15 : MeasureTheory.IsProbabilityMeasure π']
      (invariant : π.bind (DFunLike.coe κ) = π) (invariant' : π'.bind (DFunLike.coe κ') = π') {G G' w w' : X → ℝ}
      (hG : Measurable G) (hG' : Measurable G') (hw : Measurable w) (hw' : Measurable w') {CG CG' Cw Cw' : ℝ}
      (bG : ∀ (x : X), ‖G x‖ ≤ CG) (bG' : ∀ (x : X), ‖G' x‖ ≤ CG') (bw : ∀ (x : X), ‖w x‖ ≤ Cw)
      (bw' : ∀ (x : X), ‖w' x‖ ≤ Cw') (positive : OfNat.ofNat 0 < ∫ (x : X), w x ∂π)
      (positive' : OfNat.ofNat 0 < ∫ (x : X), w' x ∂π') :
    have μ : ℝ := MindFormal.KernelPoisson.freeRatio π G w;
      have h : (x : X) → ℝ := MindFormal.KernelPoisson.solution κ fun (x : X) => G x - μ * w x;
      MindFormal.KernelPoisson.freeRatio π' G' w' - μ =
        (∫ (x : X),
            G' x - G x - μ * (w' x - w x) + (∫ (y : X), h y ∂DFunLike.coe κ' x - ∫ (y : X), h y ∂DFunLike.coe κ x) ∂π') /
          ∫ (x : X), w' x ∂π' :=
  @MindFormal.KernelPoisson.freeRatio_difference X _inst κ κ' _inst_extra_3 _inst_extra_4 ν _inst_extra_6 ε hε positiveε m hm minor π π' _inst_extra_14 _inst_extra_15 invariant invariant' G G' w w' hG hG' hw hw' CG CG' Cw Cw' bG bG' bw bw' positive positive'

/-- 19.13; ORDER L32. P: arbitrary measurable retained state, Markov kernel and probability
families, base a, bounded measurable numerator/free rows, reference measure, block parameters,
derivative reads and their bounds. E: invariantAt,invariantNear select the locally invariant
component; positiveAt,positiveNear its positive free denominators;
minor,hepsilon,positiveepsilon,hm give baseline mixing; converges is the stated bounded-read
selection convergence; derG,derw,derK and their bounded measurability hypotheses are the uniform
norm derivative holds. The derivative includes the constructed Poisson solution's kernel
derivative. No response equation is a premise and no native noise restriction occurs. Named
parameters and hypotheses: `X`, `_inst`, `κ`, `_inst_extra_3`, `π`, `_inst_extra_5`, `a`,
`invariantAt`, `invariantNear`, `ν`, `_inst_extra_10`, `ε`, `hε`, `positiveε`, `m`, `hm`,
`minor`, `G`, `w`, `hG`, `hw`, `CG`, `Cw`, `bG`, `bw`, `positiveAt`, `positiveNear`,
`converges`, `dG`, `dw`, `dKH`, `hdG`, `hdw`, `hdKH`, `DG`, `Dw`, `DK`, `bdG`, `bdw`, `bdKH`,
`derG`, `derw`, `derK`. Existing source: KernelPoisson.freeRatio_derivative. -/
@[clause "19.13" 12]
theorem result_19_13_kernel_derivative
    {X : Type u_1} [_inst : MeasurableSpace X]
      (κ : ℝ → ProbabilityTheory.Kernel X X) [_inst_extra_3 : ∀ (t : ℝ), ProbabilityTheory.IsMarkovKernel (κ t)]
      (π : ℝ → MeasureTheory.Measure X) [_inst_extra_5 : ∀ (t : ℝ), MeasureTheory.IsProbabilityMeasure (π t)] (a : ℝ)
      (invariantAt : (π a).bind (DFunLike.coe (κ a)) = π a)
      (invariantNear : ∀ᶠ (t : ℝ) in nhdsWithin a {a}ᶜ, (π t).bind (DFunLike.coe (κ t)) = π t) (ν : MeasureTheory.Measure X)
      [_inst_extra_10 : MeasureTheory.IsProbabilityMeasure ν] (ε : ENNReal) (hε : ε ≤ OfNat.ofNat 1) (positiveε : ε ≠ OfNat.ofNat 0) (m : ℕ)
      (hm : OfNat.ofNat 0 < m) (minor : ∀ (x : X), ε • ν ≤ DFunLike.coe (MindFormal.MinorizedInvariant.power (κ a) m) x)
      (G w : ℝ → X → ℝ) (hG : ∀ (t : ℝ), Measurable (G t)) (hw : ∀ (t : ℝ), Measurable (w t)) (CG Cw : ℝ → ℝ)
      (bG : ∀ (t : ℝ) (x : X), ‖G t x‖ ≤ CG t) (bw : ∀ (t : ℝ) (x : X), ‖w t x‖ ≤ Cw t)
      (positiveAt : OfNat.ofNat 0 < ∫ (x : X), w a x ∂π a)
      (positiveNear : ∀ᶠ (t : ℝ) in nhdsWithin a {a}ᶜ, OfNat.ofNat 0 < ∫ (x : X), w t x ∂π t)
      (converges : MindFormal.VaryingProbability.ReadsTendsto π (π a) (nhdsWithin a {a}ᶜ)) (dG dw dKH : X → ℝ)
      (hdG : Measurable dG) (hdw : Measurable dw) (hdKH : Measurable dKH) (DG Dw DK : ℝ) (bdG : ∀ (x : X), ‖dG x‖ ≤ DG)
      (bdw : ∀ (x : X), ‖dw x‖ ≤ Dw) (bdKH : ∀ (x : X), ‖dKH x‖ ≤ DK)
      (derG : TendstoUniformly (fun (t : ℝ) (x : X) => (G t x - G a x) / (t - a)) dG (nhdsWithin a {a}ᶜ))
      (derw : TendstoUniformly (fun (t : ℝ) (x : X) => (w t x - w a x) / (t - a)) dw (nhdsWithin a {a}ᶜ))
      (derK :
        have H : (x : X) → ℝ :=
          MindFormal.KernelPoisson.solution (κ a) fun (x : X) =>
            G a x - MindFormal.KernelPoisson.freeRatio (π a) (G a) (w a) * w a x;
        TendstoUniformly
          (fun (t : ℝ) (x : X) => (∫ (y : X), H y ∂DFunLike.coe (κ t) x - ∫ (y : X), H y ∂DFunLike.coe (κ a) x) / (t - a))
          dKH (nhdsWithin a {a}ᶜ)) :
    HasDerivAt (fun (t : ℝ) => MindFormal.KernelPoisson.freeRatio (π t) (G t) (w t))
        ((∫ (x : X), dG x - MindFormal.KernelPoisson.freeRatio (π a) (G a) (w a) * dw x + dKH x ∂π a) /
          ∫ (x : X), w a x ∂π a)
        a :=
  @MindFormal.KernelPoisson.freeRatio_derivative X _inst κ _inst_extra_3 π _inst_extra_5 a invariantAt invariantNear ν _inst_extra_10 ε hε positiveε m hm minor G w hG hw CG Cw bG bw positiveAt positiveNear converges dG dw dKH hdG hdw hdKH DG Dw DK bdG bdw bdKH derG derw derK

/-- 19.13; ORDER L32. P: kappa is any Markov kernel on a measurable state space, nu a probability
reference, epsilon its common mass and m the block length. E: hepsilon bounds epsilon by one,
hpos makes it positive and block is the uniform m-step minorization. An invariant probability
and the displayed original-iterate setwise TV bound are constructed for every initial
probability. No invariant witness is assumed; the positive-length convergence conclusion is
separately stated. Named parameters and hypotheses: `X`, `_inst`, `κ`, `_inst_extra_3`, `ν`,
`_inst_extra_5`, `ε`, `hε`, `m`, `hpos`, `block`. Existing source:
MinorizedInvariant.exists_invariant_blocks. -/
@[clause "19.13" 24 25]
theorem result_19_13_minorized_existence
    {X : Type u_1} [_inst : MeasurableSpace X]
      (κ : ProbabilityTheory.Kernel X X) [_inst_extra_3 : ProbabilityTheory.IsMarkovKernel κ] (ν : MeasureTheory.Measure X)
      [_inst_extra_5 : MeasureTheory.IsProbabilityMeasure ν] (ε : ENNReal) (hε : ε ≤ OfNat.ofNat 1) (m : ℕ) (hpos : ε ≠ OfNat.ofNat 0)
      (block : ∀ (x : X), ε • ν ≤ DFunLike.coe (MindFormal.MinorizedInvariant.power κ m) x) :
    ∃ (π : MeasureTheory.Measure X),
        MeasureTheory.IsProbabilityMeasure π ∧
          π.bind (DFunLike.coe κ) = π ∧
            ∀ (μ : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure μ] (k : ℕ) (s : Set X),
              |(DFunLike.coe (MindFormal.MinorizedInvariant.iterate κ μ k) s).toReal - (DFunLike.coe π s).toReal| ≤
                (OfNat.ofNat 1 - ε).toReal ^ (k / m) :=
  @MindFormal.MinorizedInvariant.exists_invariant_blocks X _inst κ _inst_extra_3 ν _inst_extra_5 ε hε m hpos block

/-- 19.13; ORDER L32. P: an arbitrary measurable-state Markov kernel, probability reference nu,
block mass epsilon, block length m and probabilities pi,zeta. E: hepsilon,hpos,block are common
positive minorization and hpi,hzeta invariance. The two invariant laws are equal. No group or
arbitrary settling claim is inserted into these hypotheses. Named parameters and hypotheses:
`X`, `_inst`, `κ`, `_inst_extra_3`, `ν`, `_inst_extra_5`, `ε`, `hε`, `m`, `hpos`, `block`, `π`,
`ζ`, `_inst_extra_12`, `_inst_extra_13`, `hπ`, `hζ`. Existing source:
MinorizedInvariant.invariant_unique_blocks. -/
@[clause "19.13" 26]
theorem result_19_13_minorized_uniqueness
    {X : Type u_1} [_inst : MeasurableSpace X]
      (κ : ProbabilityTheory.Kernel X X) [_inst_extra_3 : ProbabilityTheory.IsMarkovKernel κ] (ν : MeasureTheory.Measure X)
      [_inst_extra_5 : MeasureTheory.IsProbabilityMeasure ν] (ε : ENNReal) (hε : ε ≤ OfNat.ofNat 1) (m : ℕ) (hpos : ε ≠ OfNat.ofNat 0)
      (block : ∀ (x : X), ε • ν ≤ DFunLike.coe (MindFormal.MinorizedInvariant.power κ m) x) (π ζ : MeasureTheory.Measure X)
      [_inst_extra_12 : MeasureTheory.IsProbabilityMeasure π] [_inst_extra_13 : MeasureTheory.IsProbabilityMeasure ζ] (hπ : π.bind (DFunLike.coe κ) = π)
      (hζ : ζ.bind (DFunLike.coe κ) = ζ) :
    π = ζ :=
  @MindFormal.MinorizedInvariant.invariant_unique_blocks X _inst κ _inst_extra_3 ν _inst_extra_5 ε hε m hpos block π ζ _inst_extra_12 _inst_extra_13 hπ hζ

/-- 19.13; ORDER L32. P: epsilon is the minorization mass and m the block length. E: hepsilon places
it at most one, hpos makes it positive and hm makes the block length positive. The displayed
geometric rate with exponent floor(k/m) tends to zero, including epsilon=1. It is an abstract
numerical consequence, not verification of minorization for a native world. Named parameters and
hypotheses: `ε`, `hε`, `hpos`, `m`, `hm`. Existing source: MinorizedInvariant.rate_tendsto. -/
@[clause "19.13" 27]
theorem result_19_13_minorized_rate
    (ε : ENNReal) (hε : ε ≤ OfNat.ofNat 1) (hpos : ε ≠ OfNat.ofNat 0) {m : ℕ}
      (hm : OfNat.ofNat 0 < m) :
    Filter.Tendsto (fun (k : ℕ) => (OfNat.ofNat 1 - ε).toReal ^ (k / m)) Filter.atTop (nhds (OfNat.ofNat 0)) :=
  @MindFormal.MinorizedInvariant.rate_tendsto ε hε hpos m hm

/-- 19.13; ORDER L32. P: X is a separable metric state with its Borel measurable structure, kappa
its Markov kernel and mu an initial probability. E: feller is continuity of the kernel action on
weak probability laws and tight is tightness of its computed Cesaro family. The source
constructs an invariant probability. No unique law, convergence of preparations or confined
native group is asserted. Named parameters and hypotheses: `X`, `_inst`, `κ`, `_inst_1`,
`_inst_2`, `_inst_3`, `_inst_extra_6`, `μ`, `feller`, `tight`. Existing source:
FellerInvariant.exists_invariant. -/
@[clause "19.13" 28]
theorem result_19_13_feller_existence
    {X : Type u_1} [_inst : MeasurableSpace X]
      (κ : ProbabilityTheory.Kernel X X) [_inst_1 : ProbabilityTheory.IsMarkovKernel κ] [_inst_2 : MetricSpace X]
      [_inst_3 : BorelSpace X] [_inst_extra_6 : TopologicalSpace.SeparableSpace X] (μ : MeasureTheory.ProbabilityMeasure X)
      (feller : Continuous (MindFormal.FellerInvariant.step κ))
      (tight :
        MeasureTheory.IsTightMeasureSet
          {ν : MeasureTheory.Measure X | ∃ (n : ℕ), ν = (MindFormal.FellerInvariant.average κ μ n).toMeasure}) :
    ∃ (π : MeasureTheory.ProbabilityMeasure X), π.toMeasure.bind (DFunLike.coe κ) = π.toMeasure :=
  @MindFormal.FellerInvariant.exists_invariant X _inst κ _inst_1 _inst_2 _inst_3 _inst_extra_6 μ feller tight

/-- 19.13; ORDER L32. P: the finite heterogeneous equation architecture, completed Brownian ground,
starts, admissions and ConstantInstanceNoise loadings, the specified HomogeneousGroupWorld with
causal memory/input program and its restricted cut-valid composition law, and the declared
native completion menu. All physical coordinates, live pulses, both clocks and world memory
remain. This is entry-only at constant loading, narrower than every admitted mind. It states
this world class exactly; equivalence with all GN6 well-posed causal couplings with sufficient
retained state is not proved here. The constructed complete-state completed encounter kernel is
Markov. P: the homogeneous memory program, starts, native menu and the source-derived fresh law.
Restart and conditional encounter identification are proved by the existing stack, never assumed
as an E hypothesis. This theorem states the homogeneous-world class, including retained phase
and sufficient memory, rather than an equivalence with every GN6 world. U: none at this
restricted scope. Named parameters and hypotheses: `Ω`, `A`, `_inst`, `_inst_1`, `_inst_2`, `N`,
`n`, `T`, `Λ`, `_inst_3`, `_inst_4`, `J`, `_inst_5`, `I`, `G`, `W`, `admission`, `constant`,
`complete`, `start`, `H`, `participants`. Existing source:
HomogeneousGroupWorld.completedKernel_markov. -/
@[clause "19.13"]
theorem result_19_13_completed_markov
    {Ω : Type u_1} {A : Type u_2} [_inst : MeasurableSpace Ω]
      [_inst_1 : Fintype A] [_inst_2 : Nonempty A] {N n : A → ℕ} {T : A → Type u_3} {Λ : A → Type u_4}
      [_inst_3 : (a : A) → Fintype (T a)] [_inst_4 : (a : A) → Fintype (Λ a)] {J : Type u_5} [_inst_5 : Fintype J]
      {I : (a : A) → MindFormal.EquationInstance (N a) (n a) (T a) (Λ a) J} {G : MindFormal.EquationGround Ω J}
      (W : MindFormal.HomogeneousGroupWorld I G) (admission : ∀ (a : A), MindFormal.InstanceAdmission (I a))
      (constant : (a : A) → MindFormal.ConstantInstanceNoise (I a)) (complete : MindFormal.CompletedEquationGround G)
      (start : (a : A) → MindFormal.EquationStart G (N a) (n a) (T a) (Λ a)) (H : NNReal)
      (participants : MindFormal.CompletionMenu (W.program admission constant complete start H).State A H.toReal) :
    ProbabilityTheory.IsMarkovKernel (W.completedKernel admission constant complete start H participants) :=
  @MindFormal.HomogeneousGroupWorld.completedKernel_markov Ω A _inst _inst_1 _inst_2 N n T Λ _inst_3 _inst_4 J _inst_5 I G W admission constant complete start H participants

/-- 19.13; ORDER L32. P: the finite heterogeneous equation architecture, completed Brownian ground,
starts, admissions and ConstantInstanceNoise loadings, the specified HomogeneousGroupWorld with
causal memory/input program and its restricted cut-valid composition law, and the declared
native completion menu. All physical coordinates, live pulses, both clocks and world memory
remain. This is entry-only at constant loading, narrower than every admitted mind. It states
this world class exactly; equivalence with all GN6 well-posed causal couplings with sufficient
retained state is not proved here. P: finite measurable actual record mark, free flag, queried
read and entering probability sequence. E: complete entering laws converge against all bounded
measurable reads, the limit is a probability and its free mass is positive. The actual native
free-read probabilities converge. This is the entry's sufficient route, not a new definition of
settling. U: none at this restricted scope. Named parameters and hypotheses: `Ω`, `A`, `_inst`,
`_inst_1`, `_inst_2`, `N`, `n`, `T`, `Λ`, `_inst_3`, `_inst_4`, `J`, `_inst_5`, `I`, `G`, `W`,
`admission`, `constant`, `complete`, `start`, `ι`, `l`, `H`, `participants`, `π`, `_inst_6`,
`π₀`, `_inst_7`, `converges`, `R`, `C`, `_inst_8`, `_inst_9`, `_inst_10`, `_inst_11`, `mark`,
`hm`, `free`, `read`, `c`, `positive`. Existing source:
HomogeneousGroupWorld.completed_price_tendsto. -/
@[clause "19.13"]
theorem result_19_13_native_free_limit
    {Ω : Type u_1} {A : Type u_2} [_inst : MeasurableSpace Ω]
      [_inst_1 : Fintype A] [_inst_2 : Nonempty A] {N n : A → ℕ} {T : A → Type u_3} {Λ : A → Type u_4}
      [_inst_3 : (a : A) → Fintype (T a)] [_inst_4 : (a : A) → Fintype (Λ a)] {J : Type u_5} [_inst_5 : Fintype J]
      {I : (a : A) → MindFormal.EquationInstance (N a) (n a) (T a) (Λ a) J} {G : MindFormal.EquationGround Ω J}
      (W : MindFormal.HomogeneousGroupWorld I G) (admission : ∀ (a : A), MindFormal.InstanceAdmission (I a))
      (constant : (a : A) → MindFormal.ConstantInstanceNoise (I a)) (complete : MindFormal.CompletedEquationGround G)
      (start : (a : A) → MindFormal.EquationStart G (N a) (n a) (T a) (Λ a)) {ι : Type u_6} {l : Filter ι} (H : NNReal)
      (participants : List A) (π : ι → MeasureTheory.Measure (W.program admission constant complete start H).State)
      [_inst_6 : ∀ (t : ι), MeasureTheory.IsProbabilityMeasure (π t)]
      (π₀ : MeasureTheory.Measure (W.program admission constant complete start H).State)
      [_inst_7 : MeasureTheory.IsProbabilityMeasure π₀] (converges : MindFormal.VaryingProbability.ReadsTendsto π π₀ l)
      {R : Type u_7} {C : Type u_8} [_inst_8 : Fintype R] [_inst_9 : MeasurableSpace R] [_inst_10 : MeasurableSingletonClass R]
      [_inst_11 : DecidableEq C] (mark : (W.program admission constant complete start H).Record × NNReal → R)
      (hm : Measurable mark) (free : R → Bool) (read : R → C) (c : C)
      (positive :
        OfNat.ofNat 0 <
          ∫ (x : (W.program admission constant complete start H).State),
            W.completedMarkRow admission constant complete start H (MindFormal.CompletionMenu.fixed participants) mark free
              x ∂π₀) :
    Filter.Tendsto
        (fun (t : ι) =>
          (W.completedMarkedLaw admission constant complete start H (MindFormal.CompletionMenu.fixed participants) (π t)
                mark hm).price
            free read c)
        l
        (nhds
          ((W.completedMarkedLaw admission constant complete start H (MindFormal.CompletionMenu.fixed participants) π₀ mark
                hm).price
            free read c)) :=
  @MindFormal.HomogeneousGroupWorld.completed_price_tendsto Ω A _inst _inst_1 _inst_2 N n T Λ _inst_3 _inst_4 J _inst_5 I G W admission constant complete start ι l H participants π _inst_6 π₀ _inst_7 converges R C _inst_8 _inst_9 _inst_10 _inst_11 mark hm free read c positive

/-- 19.15; ORDER L32. P: the finite heterogeneous equation architecture, completed Brownian ground,
starts, admissions and ConstantInstanceNoise loadings, the specified HomogeneousGroupWorld with
causal memory/input program and its restricted cut-valid composition law, and the declared
native completion menu. All physical coordinates, live pulses, both clocks and world memory
remain. This is entry-only at constant loading, narrower than every admitted mind. It states
this world class exactly; equivalence with all GN6 well-posed causal couplings with sufficient
retained state is not proved here. P: actual stopping-time GroupPreparation, native parent mark,
finite StageInstrument, declared game/payoffs/comparisons and a map member. E: membership
supplies exactly reached invariance, complete entering-law convergence and positive free mass.
The member is actually reached, and its normalized acts and finite record channels come from the
same native completed law; its labels and separate level comparison are exactly the declared
tests. This finite stage instrument is additionally narrower than the entry's full iterated
adaptive controlled-record channel. U: none at this restricted scope. Named parameters and
hypotheses: `Ω`, `A`, `_inst`, `_inst_1`, `_inst_2`, `N`, `n`, `T`, `Λ`, `_inst_3`, `_inst_4`,
`J`, `_inst_5`, `I`, `G`, `W`, `admission`, `constant`, `complete`, `start`, `R`, `C`, `D`,
`_inst_6`, `_inst_7`, `_inst_8`, `_inst_9`, `_inst_10`, `_inst_11`, `_inst_12`, `preparation`,
`H`, `participants`, `mark`, `hm`, `instrument`, `d`, `v`, `_hv`, `_inst_13`. Existing source:
HomogeneousGroupWorld.equilibriumMap_reached, HomogeneousGroupWorld.equilibriumMap_channel. -/
@[clause "19.15"]
theorem result_19_15_equilibrium_map :
    (∀ {Ω : Type u_1} {A : Type u_2} [_inst : MeasurableSpace Ω]
      [_inst_1 : Fintype A] [_inst_2 : Nonempty A] {N n : A → ℕ} {T : A → Type u_3} {Λ : A → Type u_4}
      [_inst_3 : (a : A) → Fintype (T a)] [_inst_4 : (a : A) → Fintype (Λ a)] {J : Type u_5} [_inst_5 : Fintype J]
      {I : (a : A) → MindFormal.EquationInstance (N a) (n a) (T a) (Λ a) J} {G : MindFormal.EquationGround Ω J}
      (W : MindFormal.HomogeneousGroupWorld I G) (admission : ∀ (a : A), MindFormal.InstanceAdmission (I a))
      (constant : (a : A) → MindFormal.ConstantInstanceNoise (I a)) (complete : MindFormal.CompletedEquationGround G)
      (start : (a : A) → MindFormal.EquationStart G (N a) (n a) (T a) (Λ a)) {R : Type u_6} {C : Type u_7} {D : Type u_8}
      [_inst_6 : Fintype R] [_inst_7 : MeasurableSpace R] [_inst_8 : MeasurableSingletonClass R] [_inst_9 : Fintype C]
      [_inst_10 : DecidableEq A] [_inst_11 : LinearOrder C] [_inst_12 : DecidableEq D]
      {preparation : MindFormal.GroupPreparation G} {H : NNReal} {participants : List A}
      {mark : (W.program admission constant complete start H).Record × NNReal → R} {hm : Measurable mark}
      {instrument : MindFormal.StageInstrument R A (Option C) D} {d : MindFormal.Games.GameDeclaration A C}
      {v :
        MeasureTheory.Measure (W.program admission constant complete start H).State ×
          MindFormal.Games.StageClassification R A C D}
      (_hv : v ∈ W.equilibriumMap admission constant complete start preparation H participants mark hm instrument d),
      W.completedReached admission constant complete start preparation.time H participants v.1 ∧
        v.2.labels = MindFormal.Games.declaredLabels v.2.flow d ∧
          v.2.levelMatches = MindFormal.Games.declaredLevel v.2.flow d) ∧
    (∀ {Ω : Type u_1} {A : Type u_2} [_inst : MeasurableSpace Ω]
      [_inst_1 : Fintype A] [_inst_2 : Nonempty A] {N n : A → ℕ} {T : A → Type u_3} {Λ : A → Type u_4}
      [_inst_3 : (a : A) → Fintype (T a)] [_inst_4 : (a : A) → Fintype (Λ a)] {J : Type u_5} [_inst_5 : Fintype J]
      {I : (a : A) → MindFormal.EquationInstance (N a) (n a) (T a) (Λ a) J} {G : MindFormal.EquationGround Ω J}
      (W : MindFormal.HomogeneousGroupWorld I G) (admission : ∀ (a : A), MindFormal.InstanceAdmission (I a))
      (constant : (a : A) → MindFormal.ConstantInstanceNoise (I a)) (complete : MindFormal.CompletedEquationGround G)
      (start : (a : A) → MindFormal.EquationStart G (N a) (n a) (T a) (Λ a)) {R : Type u_6} {C : Type u_7} {D : Type u_8}
      [_inst_6 : Fintype R] [_inst_7 : MeasurableSpace R] [_inst_8 : MeasurableSingletonClass R] [_inst_9 : Fintype C]
      [_inst_10 : Fintype D] [_inst_11 : DecidableEq A] [_inst_12 : LinearOrder C] [_inst_13 : DecidableEq D]
      {preparation : MindFormal.GroupPreparation G} {H : NNReal} {participants : List A}
      {mark : (W.program admission constant complete start H).Record × NNReal → R} {hm : Measurable mark}
      {instrument : MindFormal.StageInstrument R A (Option C) D} {d : MindFormal.Games.GameDeclaration A C}
      {v :
        MeasureTheory.Measure (W.program admission constant complete start H).State ×
          MindFormal.Games.StageClassification R A C D}
      (_hv : v ∈ W.equilibriumMap admission constant complete start preparation H participants mark hm instrument d),
      MindFormal.FiniteDecision.Probability v.2.flow.joint ∧
        (∀ (i : A) (s : A → Option C), MindFormal.FiniteDecision.Probability (v.2.flow.channel i s)) ∧
          ∀ (i : A) (s : A → Option C) (r : D),
            v.2.flow.marks.price v.2.flow.instrument.free
                (fun (x : R) => (v.2.flow.instrument.act x, v.2.flow.instrument.record x i)) (s, r) =
              v.2.flow.joint s * v.2.flow.channel i s r) :=
  ⟨@MindFormal.HomogeneousGroupWorld.equilibriumMap_reached, @MindFormal.HomogeneousGroupWorld.equilibriumMap_channel⟩

/-- 19.15; ORDER S288. P: S is a finite StageFlow on one common act menu C, u its declared game on
profiles A -> C. The equivalence derives product play plus zero unilateral regret for this
common-menu stage test. The source permits separate finite menus A_i; no dependent-menu
statement or joint-law/payoff/deviation transport is supplied. This is an entry-only common-menu
test, with no native noise restriction or supplied regret conclusion.
Named parameters
and hypotheses: `R`, `A`, `C`, `D`, `_inst`, `_inst_1`, `_inst_2`, `_inst_3`, `_inst_4`,
`_inst_5`, `S`, `u`. Existing source: Games.stage_nash_iff. -/
@[clause "19.15"]
theorem result_19_15_nash_test
    {R : Type u_1} {A : Type u_2} {C : Type u_3} {D : Type u_4} [_inst : Fintype R]
      [_inst_1 : Fintype A] [_inst_2 : Fintype C] [_inst_3 : Nonempty C] [_inst_4 : DecidableEq A] [_inst_5 : DecidableEq C]
      (S : MindFormal.StageFlow R A C D) (u : A → (A → C) → ℝ) :
    MindFormal.Games.StageNash S u ↔
        MindFormal.Games.ProductLaw S.joint S.marginal ∧
          ∀ (i : A),
            Finset.univ.sup' Finset.univ_nonempty (MindFormal.Games.gamePayoff S.marginal u i) -
                MindFormal.FiniteDecision.mean (S.marginal i) (MindFormal.Games.gamePayoff S.marginal u i) =
              OfNat.ofNat 0 :=
  @MindFormal.Games.stage_nash_iff R A C D _inst _inst_1 _inst_2 _inst_3 _inst_4 _inst_5 S u

/-- 19.15; ORDER S288. P: S is a finite StageFlow on common menu C, u the declared game and g its
fixed independent strictly positive GaussianSpecification. Unfolding StageQuantal gives product
play and this Gaussian fixed point. The source's map allows a specified response family and
player-specific menus; neither that general branch nor its menu transport is stated here. This
Gaussian common-menu corner is entry-only. No calibration or native noise restriction is
assumed.
Named parameters and hypotheses: `R`,
`A`, `C`, `D`, `_inst`, `_inst_1`, `_inst_2`, `_inst_3`, `_inst_4`, `_inst_5`, `_inst_6`, `S`,
`u`, `g`. Existing source: Games.StageQuantal. -/
@[clause "19.15"]
theorem result_19_15_quantal_test
    {R : Type u_1} {A : Type u_2}
          {C : Type u_3} {D : Type u_4} [_inst : Fintype R] [_inst_1 : Fintype A]
          [_inst_2 : Fintype C] [_inst_3 : Nonempty C] [_inst_4 : DecidableEq A]
          [_inst_5 : DecidableEq C] [_inst_6 : LinearOrder C]
          (S : MindFormal.StageFlow R A C D) (u : A → (A → C) → ℝ)
          (g : MindFormal.Games.GaussianSpecification A C) :
    (@MindFormal.Games.StageQuantal R A C D _inst _inst_1 _inst_2 _inst_3 _inst_4 _inst_5 _inst_6 S u g) ↔ (MindFormal.Games.ProductLaw S.joint S.marginal ∧ ∀ i, S.marginal i = MindFormal.Quantal.response (MeasureTheory.Measure.pi (fun a ↦ ProbabilityTheory.gaussianReal 0 (g.variance i a))) (MindFormal.Games.gamePayoff S.marginal u i)) :=
  Iff.rfl

/-- 19.15; ORDER L32. P: S is any finite StageFlow, u its payoff table, belief the declared
conjecture array and obligation the prediction-row declaration where present. The theorem gives
the unitary probability conjecture, optimality and finite feedback-kernel conditions. Product
play and all belief/fit conditions are tested, not assumed. This is entry-only because the
finite StageFlow record channel does not construct or quantify over the complete adaptive
controlled-record experiments allowed by the broader clause. No group noise premise occurs in
this abstract finite-channel result. Named parameters and hypotheses: `R`, `A`, `C`, `D`,
`_inst`, `_inst_1`, `_inst_2`, `_inst_3`, `_inst_4`, `_inst_5`, `S`, `u`, `belief`. Existing
source: Games.stage_unitary_iff. -/
@[clause "19.15"]
theorem result_19_15_unitary_test
    {R : Type u_1} {A : Type u_2} {C : Type u_3} {D : Type u_4} [_inst : Fintype R]
      [_inst_1 : Fintype A] [_inst_2 : Fintype C] [_inst_3 : DecidableEq A] [_inst_4 : DecidableEq C] [_inst_5 : DecidableEq D]
      (S : MindFormal.StageFlow R A C D) (u : A → (A → C) → ℝ) (belief : (i : A) → MindFormal.StageFlow.Opponents i → ℝ) :
    MindFormal.Games.StageUnitary S u belief ↔
        MindFormal.Games.ProductLaw S.joint S.marginal ∧
          (∀ (i : A), MindFormal.FiniteDecision.Probability (belief i)) ∧
            ∀ (i : A) (a : C),
              OfNat.ofNat 0 < S.marginal i a →
                (∀ (b : C),
                    MindFormal.Games.beliefPayoff u i (belief i) b ≤ MindFormal.Games.beliefPayoff u i (belief i) a) ∧
                  belief i - S.opponents i ∈ (S.feedback i a).ker :=
  @MindFormal.Games.stage_unitary_iff R A C D _inst _inst_1 _inst_2 _inst_3 _inst_4 _inst_5 S u belief

/-- 19.15; ORDER L32. P: S is any finite StageFlow, u its payoff table, belief the declared
conjecture array and obligation the prediction-row declaration where present. The theorem gives
the action-dependent probability conjectures, optimality and exactly the declared finite
prediction rows. Product play and all belief/fit conditions are tested, not assumed. This is
entry-only because the finite StageFlow record channel does not construct or quantify over the
complete adaptive controlled-record experiments allowed by the broader clause. No group noise
premise occurs in this abstract finite-channel result. Named parameters and hypotheses: `R`,
`A`, `C`, `D`, `_inst`, `_inst_1`, `_inst_2`, `_inst_3`, `_inst_4`, `_inst_5`, `S`, `u`,
`obligation`, `belief`. Existing source: Games.stage_actionDependent_iff. -/
@[clause "19.15"]
theorem result_19_15_action_dependent_test
    {R : Type u_1} {A : Type u_2} {C : Type u_3} {D : Type u_4}
      [_inst : Fintype R] [_inst_1 : Fintype A] [_inst_2 : Fintype C] [_inst_3 : DecidableEq A] [_inst_4 : DecidableEq C]
      [_inst_5 : DecidableEq D] (S : MindFormal.StageFlow R A C D) (u : A → (A → C) → ℝ)
      (obligation : MindFormal.Games.PredictionObligations A C)
      (belief : (i : A) → C → MindFormal.StageFlow.Opponents i → ℝ) :
    MindFormal.Games.StageActionDependent S u obligation belief ↔
        MindFormal.Games.ProductLaw S.joint S.marginal ∧
          ∀ (i : A) (a : C),
            OfNat.ofNat 0 < S.marginal i a →
              MindFormal.FiniteDecision.Probability (belief i a) ∧
                (∀ (b : C),
                    MindFormal.Games.beliefPayoff u i (belief i a) b ≤ MindFormal.Games.beliefPayoff u i (belief i a) a) ∧
                  ∀ (c : C), obligation.predicts i a c → belief i a - S.opponents i ∈ (S.feedback i c).ker :=
  @MindFormal.Games.stage_actionDependent_iff R A C D _inst _inst_1 _inst_2 _inst_3 _inst_4 _inst_5 S u obligation belief

/-- 19.15; ORDER S288. P: S is a finite StageFlow on common menu C and u its declared game on
profiles A -> C. The result gives the recommendation-conditioned deterministic-deviation test
for deviations C -> C on this law. The source permits distinct menus A_i and their permitted
deviations; no dependent-menu statement or joint-law/payoff/deviation transport is supplied.
This is an entry-only common-menu test, not a native-noise corner.
Named parameters and hypotheses: `R`, `A`, `C`, `D`,
`_inst`, `_inst_1`, `_inst_2`, `_inst_3`, `_inst_4`, `S`, `u`. Existing source:
Games.stage_correlated_iff. -/
@[clause "19.15"]
theorem result_19_15_correlated_test
    {R : Type u_1} {A : Type u_2} {C : Type u_3} {D : Type u_4}
      [_inst : Fintype R] [_inst_1 : Fintype A] [_inst_2 : Fintype C] [_inst_3 : DecidableEq A] [_inst_4 : DecidableEq C]
      (S : MindFormal.StageFlow R A C D) (u : A → (A → C) → ℝ) :
    MindFormal.Games.StageCorrelated S u ↔
        ∀ (i : A) (f : C → C), OfNat.ofNat 0 ≤ ∑ a : C, MindFormal.Games.obedienceGain S.joint u i a (f a) :=
  @MindFormal.Games.stage_correlated_iff R A C D _inst _inst_1 _inst_2 _inst_3 _inst_4 S u

/-- 19.15; ORDER L32. P: gain is any finite recommendation/deviation gain table and q any randomized
deviation weights. E: hg is the pure nonnegative obedience test and hq nonnegativity of those
weights. Their weighted sum is nonnegative, proving the randomized implication at every actual
signal. Probability normalization of q is unnecessary and is not added as an unused hypothesis.
Named parameters and hypotheses: `A`, `_inst`, `gain`, `hg`, `q`, `hq`. Existing source:
FiniteDecision.randomized_obedience. -/
@[clause "19.15" 7]
theorem result_19_15_randomized_obedience
    {A : Type u_1} [_inst : Fintype A] (gain : A → A → ℝ)
      (hg : ∀ (a b : A), OfNat.ofNat 0 ≤ gain a b) (q : A → A → ℝ) (hq : ∀ (a b : A), OfNat.ofNat 0 ≤ q a b) :
    OfNat.ofNat 0 ≤ ∑ a : A, ∑ b : A, q a b * gain a b :=
  @MindFormal.FiniteDecision.randomized_obedience A _inst gain hg q hq

/-- 19.15; ORDER L32. P: V,W are arbitrary real modules with additive groups, L the declared linear
diagnostic channel, b the conjecture tuple and t the true tuple. Equality of predicted feedback
is exactly membership of b minus t in ker L. This is OM2.5's finite memoryless diagnostic
algebra; no acquisition, visit, testing-error or adaptive-channel identification is asserted.
Named parameters and hypotheses: `V`, `W`, `_inst`, `_inst_1`, `_inst_2`, `_inst_3`, `L`, `b`,
`t`. Existing source: FiniteDecision.feedback_fiber. -/
@[clause "19.15" 14]
theorem result_19_15_diagnostic_fiber
    {V : Type u_1} {W : Type u_2} [_inst : AddCommGroup V]
      [_inst_1 : Module ℝ V] [_inst_2 : AddCommGroup W] [_inst_3 : Module ℝ W] (L : V →ₗ[ℝ] W) (b t : V) :
    DFunLike.coe L b = DFunLike.coe L t ↔ b - t ∈ L.ker :=
  @MindFormal.FiniteDecision.feedback_fiber V W _inst _inst_1 _inst_2 _inst_3 L b t

/-- 19.15; ORDER L32. P: finite nonempty ordered action menu and players, fixed independent Gaussian
variance arrays with positive giving strict positivity, p a profile, learned and payoff the
declared acquired and subsequent free-play payoff vectors. E: learnedResponse is the named
Gaussian learned-response representation. Equality with the specified game response is
equivalent to equality of every learned/payoff contrast. This abstract comparison identifies the
calibration test; it does not derive the learned vector from a native training reset or infer
calibration from a constant dominant gap. Named parameters and hypotheses: `A`, `C`, `_inst`,
`_inst_1`, `_inst_2`, `variance`, `positive`, `p`, `learned`, `payoff`, `learnedResponse`.
Existing source: Games.gaussian_quantal_calibration. -/
@[clause "19.15" 16]
theorem result_19_15_gaussian_calibration
    {A : Type u_1} {C : Type u_2} [_inst : Fintype C]
      [_inst_1 : Nonempty C] [_inst_2 : LinearOrder C] (variance : A → C → NNReal)
      (positive : ∀ (i : A) (a : C), OfNat.ofNat 0 < variance i a) (p learned payoff : A → C → ℝ)
      (learnedResponse :
        ∀ (i : A),
          p i =
            MindFormal.Quantal.response
              (MeasureTheory.Measure.pi fun (a : C) => ProbabilityTheory.gaussianReal (OfNat.ofNat 0) (variance i a))
              (learned i)) :
    (∀ (i : A),
          p i =
            MindFormal.Quantal.response
              (MeasureTheory.Measure.pi fun (a : C) => ProbabilityTheory.gaussianReal (OfNat.ofNat 0) (variance i a))
              (payoff i)) ↔
        ∀ (i : A) (a b : C), learned i a - learned i b = payoff i a - payoff i b :=
  @MindFormal.Games.gaussian_quantal_calibration A C _inst _inst_1 _inst_2 variance positive p learned payoff learnedResponse


/-- 19.31; ORDER L36. P: X is any measurable retained state space; kappa,kappaprime are Markov
kernels, nu a probability reference, epsilon and m the block parameters, pi,piprime selected
invariant probabilities, and G,Gprime,w,wprime bounded measurable numerator/free rows with the
displayed bounds. E: hepsilon,positiveepsilon,hm,minor give positive baseline block
minorization; invariant,invariantprime and positive,positiveprime are the two components'
invariance and free-mass holds. The existing source constructs the centered Poisson series and
proves the exact signed response including changed future transitions. No state-dependent group
solve is presumed; this is the full arbitrary-kernel formula. Named parameters and hypotheses:
`X`, `_inst`, `κ`, `κ'`, `_inst_extra_3`, `_inst_extra_4`, `ν`, `_inst_extra_6`, `ε`, `hε`,
`positiveε`, `m`, `hm`, `minor`, `π`, `π'`, `_inst_extra_14`, `_inst_extra_15`, `invariant`,
`invariant'`, `G`, `G'`, `w`, `w'`, `hG`, `hG'`, `hw`, `hw'`, `CG`, `CG'`, `Cw`, `Cw'`, `bG`,
`bG'`, `bw`, `bw'`, `positive`, `positive'`. Existing source:
KernelPoisson.freeRatio_difference.
L36: entry-only because this response proof requires positive block minorization; the general clause 12 assumes centered-Poisson summability without requiring minorization. -/
@[clause "19.31"]
theorem result_19_31_minorized_response_corner
    {X : Type u_1} [_inst : MeasurableSpace X]
      (κ κ' : ProbabilityTheory.Kernel X X) [_inst_extra_3 : ProbabilityTheory.IsMarkovKernel κ] [_inst_extra_4 : ProbabilityTheory.IsMarkovKernel κ']
      (ν : MeasureTheory.Measure X) [_inst_extra_6 : MeasureTheory.IsProbabilityMeasure ν] (ε : ENNReal) (hε : ε ≤ OfNat.ofNat 1)
      (positiveε : ε ≠ OfNat.ofNat 0) (m : ℕ) (hm : OfNat.ofNat 0 < m)
      (minor : ∀ (x : X), ε • ν ≤ DFunLike.coe (MindFormal.MinorizedInvariant.power κ m) x) (π π' : MeasureTheory.Measure X)
      [_inst_extra_14 : MeasureTheory.IsProbabilityMeasure π] [_inst_extra_15 : MeasureTheory.IsProbabilityMeasure π']
      (invariant : π.bind (DFunLike.coe κ) = π) (invariant' : π'.bind (DFunLike.coe κ') = π') {G G' w w' : X → ℝ}
      (hG : Measurable G) (hG' : Measurable G') (hw : Measurable w) (hw' : Measurable w') {CG CG' Cw Cw' : ℝ}
      (bG : ∀ (x : X), ‖G x‖ ≤ CG) (bG' : ∀ (x : X), ‖G' x‖ ≤ CG') (bw : ∀ (x : X), ‖w x‖ ≤ Cw)
      (bw' : ∀ (x : X), ‖w' x‖ ≤ Cw') (positive : OfNat.ofNat 0 < ∫ (x : X), w x ∂π)
      (positive' : OfNat.ofNat 0 < ∫ (x : X), w' x ∂π') :
    have μ : ℝ := MindFormal.KernelPoisson.freeRatio π G w;
      have h : (x : X) → ℝ := MindFormal.KernelPoisson.solution κ fun (x : X) => G x - μ * w x;
      MindFormal.KernelPoisson.freeRatio π' G' w' - μ =
        (∫ (x : X),
            G' x - G x - μ * (w' x - w x) + (∫ (y : X), h y ∂DFunLike.coe κ' x - ∫ (y : X), h y ∂DFunLike.coe κ x) ∂π') /
          ∫ (x : X), w' x ∂π' :=
  @MindFormal.KernelPoisson.freeRatio_difference X _inst κ κ' _inst_extra_3 _inst_extra_4 ν _inst_extra_6 ε hε positiveε m hm minor π π' _inst_extra_14 _inst_extra_15 invariant invariant' G G' w w' hG hG' hw hw' CG CG' Cw Cw' bG bG' bw bw' positive positive'


/-- 19.31; ORDER L36. P: X is a separable metric state with its Borel measurable structure, kappa
its Markov kernel and mu an initial probability. E: feller is continuity of the kernel action on
weak probability laws and tight is tightness of its computed Cesaro family. The source
constructs an invariant probability. No unique law, convergence of preparations or confined
native group is asserted. Named parameters and hypotheses: `X`, `_inst`, `κ`, `_inst_1`,
`_inst_2`, `_inst_3`, `_inst_extra_6`, `μ`, `feller`, `tight`. Existing source:
FellerInvariant.exists_invariant.
L36: the clause states this separable metric Borel Feller/tight-Cesaro criterion itself. These are its ordinary E premises, not an extra supplied native convergence step. -/
@[clause "19.31" 14]
theorem result_19_31_feller_existence
    {X : Type u_1} [_inst : MeasurableSpace X]
      (κ : ProbabilityTheory.Kernel X X) [_inst_1 : ProbabilityTheory.IsMarkovKernel κ] [_inst_2 : MetricSpace X]
      [_inst_3 : BorelSpace X] [_inst_extra_6 : TopologicalSpace.SeparableSpace X] (μ : MeasureTheory.ProbabilityMeasure X)
      (feller : Continuous (MindFormal.FellerInvariant.step κ))
      (tight :
        MeasureTheory.IsTightMeasureSet
          {ν : MeasureTheory.Measure X | ∃ (n : ℕ), ν = (MindFormal.FellerInvariant.average κ μ n).toMeasure}) :
    ∃ (π : MeasureTheory.ProbabilityMeasure X), π.toMeasure.bind (DFunLike.coe κ) = π.toMeasure :=
  @MindFormal.FellerInvariant.exists_invariant X _inst κ _inst_1 _inst_2 _inst_3 _inst_extra_6 μ feller tight


/-- 19.31; ORDER L36. P: kappa is any Markov kernel on a measurable state space, nu a probability
reference, epsilon its common mass and m the block length. E: hepsilon bounds epsilon by one,
hpos makes it positive and block is the uniform m-step minorization. An invariant probability
and the displayed original-iterate setwise TV bound are constructed for every initial
probability. No invariant witness is assumed; the positive-length convergence conclusion is
separately stated. Named parameters and hypotheses: `X`, `_inst`, `κ`, `_inst_extra_3`, `ν`,
`_inst_extra_5`, `ε`, `hε`, `m`, `hpos`, `block`. Existing source:
MinorizedInvariant.exists_invariant_blocks.
L36: clauses 15 and 20 separately state invariant existence and the setwise bound for any measurable-state Markov kernel under its declared block minorization. -/
@[clause "19.31" 15 20]
theorem result_19_31_minorized_existence
    {X : Type u_1} [_inst : MeasurableSpace X]
      (κ : ProbabilityTheory.Kernel X X) [_inst_extra_3 : ProbabilityTheory.IsMarkovKernel κ] (ν : MeasureTheory.Measure X)
      [_inst_extra_5 : MeasureTheory.IsProbabilityMeasure ν] (ε : ENNReal) (hε : ε ≤ OfNat.ofNat 1) (m : ℕ) (hpos : ε ≠ OfNat.ofNat 0)
      (block : ∀ (x : X), ε • ν ≤ DFunLike.coe (MindFormal.MinorizedInvariant.power κ m) x) :
    ∃ (π : MeasureTheory.Measure X),
        MeasureTheory.IsProbabilityMeasure π ∧
          π.bind (DFunLike.coe κ) = π ∧
            ∀ (μ : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure μ] (k : ℕ) (s : Set X),
              |(DFunLike.coe (MindFormal.MinorizedInvariant.iterate κ μ k) s).toReal - (DFunLike.coe π s).toReal| ≤
                (OfNat.ofNat 1 - ε).toReal ^ (k / m) :=
  @MindFormal.MinorizedInvariant.exists_invariant_blocks X _inst κ _inst_extra_3 ν _inst_extra_5 ε hε m hpos block


/-- 19.31; ORDER L36. P: an arbitrary measurable-state Markov kernel, probability reference nu,
block mass epsilon, block length m and probabilities pi,zeta. E: hepsilon,hpos,block are common
positive minorization and hpi,hzeta invariance. The two invariant laws are equal. No group or
arbitrary settling claim is inserted into these hypotheses. Named parameters and hypotheses:
`X`, `_inst`, `κ`, `_inst_extra_3`, `ν`, `_inst_extra_5`, `ε`, `hε`, `m`, `hpos`, `block`, `π`,
`ζ`, `_inst_extra_12`, `_inst_extra_13`, `hπ`, `hζ`. Existing source:
MinorizedInvariant.invariant_unique_blocks.
L36: this is the clause's arbitrary-kernel uniqueness under the declared minorization and invariant-law holds, with no group-world premise. -/
@[clause "19.31" 16]
theorem result_19_31_minorized_uniqueness
    {X : Type u_1} [_inst : MeasurableSpace X]
      (κ : ProbabilityTheory.Kernel X X) [_inst_extra_3 : ProbabilityTheory.IsMarkovKernel κ] (ν : MeasureTheory.Measure X)
      [_inst_extra_5 : MeasureTheory.IsProbabilityMeasure ν] (ε : ENNReal) (hε : ε ≤ OfNat.ofNat 1) (m : ℕ) (hpos : ε ≠ OfNat.ofNat 0)
      (block : ∀ (x : X), ε • ν ≤ DFunLike.coe (MindFormal.MinorizedInvariant.power κ m) x) (π ζ : MeasureTheory.Measure X)
      [_inst_extra_12 : MeasureTheory.IsProbabilityMeasure π] [_inst_extra_13 : MeasureTheory.IsProbabilityMeasure ζ] (hπ : π.bind (DFunLike.coe κ) = π)
      (hζ : ζ.bind (DFunLike.coe κ) = ζ) :
    π = ζ :=
  @MindFormal.MinorizedInvariant.invariant_unique_blocks X _inst κ _inst_extra_3 ν _inst_extra_5 ε hε m hpos block π ζ _inst_extra_12 _inst_extra_13 hπ hζ


/-- 19.31; ORDER L36. P: epsilon is the minorization mass and m the block length. E: hepsilon places
it at most one, hpos makes it positive and hm makes the block length positive. The displayed
geometric rate with exponent floor(k/m) tends to zero, including epsilon=1. It is an abstract
numerical consequence, not verification of minorization for a native world. Named parameters and
hypotheses: `ε`, `hε`, `hpos`, `m`, `hm`. Existing source: MinorizedInvariant.rate_tendsto.
L36: the clause is the numerical limit at positive block length and common mass. It does not assert a native minorization witness. -/
@[clause "19.31" 17]
theorem result_19_31_minorized_rate
    (ε : ENNReal) (hε : ε ≤ OfNat.ofNat 1) (hpos : ε ≠ OfNat.ofNat 0) {m : ℕ}
      (hm : OfNat.ofNat 0 < m) :
    Filter.Tendsto (fun (k : ℕ) => (OfNat.ofNat 1 - ε).toReal ^ (k / m)) Filter.atTop (nhds (OfNat.ofNat 0)) :=
  @MindFormal.MinorizedInvariant.rate_tendsto ε hε hpos m hm


/-- 19.32; ORDER L36. P: S is a finite StageFlow on one common act menu C, u its declared game on
profiles A -> C. The equivalence derives product play plus zero unilateral regret for this
common-menu stage test. The source permits separate finite menus A_i; no dependent-menu
statement or joint-law/payoff/deviation transport is supplied. This is an entry-only common-menu
test, with no native noise restriction or supplied regret conclusion.
Named parameters
and hypotheses: `R`, `A`, `C`, `D`, `_inst`, `_inst_1`, `_inst_2`, `_inst_3`, `_inst_4`,
`_inst_5`, `S`, `u`. Existing source: Games.stage_nash_iff.
L36: entry-only. The common-menu stage-flow test does not establish all contingent-policy projections, dependent menus, subgames or sequential assessments required by this entry. -/
theorem result_19_32_common_menu_nash_corner
    {R : Type u_1} {A : Type u_2} {C : Type u_3} {D : Type u_4} [_inst : Fintype R]
      [_inst_1 : Fintype A] [_inst_2 : Fintype C] [_inst_3 : Nonempty C] [_inst_4 : DecidableEq A] [_inst_5 : DecidableEq C]
      (S : MindFormal.StageFlow R A C D) (u : A → (A → C) → ℝ) :
    MindFormal.Games.StageNash S u ↔
        MindFormal.Games.ProductLaw S.joint S.marginal ∧
          ∀ (i : A),
            Finset.univ.sup' Finset.univ_nonempty (MindFormal.Games.gamePayoff S.marginal u i) -
                MindFormal.FiniteDecision.mean (S.marginal i) (MindFormal.Games.gamePayoff S.marginal u i) =
              OfNat.ofNat 0 :=
  @MindFormal.Games.stage_nash_iff R A C D _inst _inst_1 _inst_2 _inst_3 _inst_4 _inst_5 S u


/-- 21.11; ORDER L36. P: measurable source space Omega, standard Borel nonempty context X,
finite sender/receiver clock budgets N, content and trace sizes n,T,Lambda, horizon H and the
PhysicalGroupData family D. The supplied prescribedRecordMeasurable is the declared physical
corner's measurable native-record interface; mu is its probability law. E: enter,delivered and
he,hd are the measurable entering and delivered contexts, k the native timed mark index,
and f,hf,hi a strongly measurable integrable read of delivered context and the joint act slots.
The conditional expectation equals the encounter-kernel integral. This is an entry-only
additive-driver ordinary-floor corner, not MC1.1's full state-dependent causal pair transition,
receiver writes or acquired meaning. It retains absent marks and both clocks. Named hypotheses:
Omega,X,_inst,_inst_1,_inst_2,_inst_3,H,N,n,T,Lambda,_inst_4,_inst_5,D,
prescribedRecordMeasurable,mu,_inst_6,enter,delivered,he,hd,k,f,hf,hi. Existing source:
Messages.message_delivery_kernel_additive_floor_corner, read in full for L36. -/
@[clause "21.11"]
theorem result_21_11_message_kernel_corner
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] {H : ℝ} {N n : Bool → ℕ} {T Λ : Bool → Type*}
    [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)] (D : Ω → PhysicalGroupData Bool H N n T Λ)
    (prescribedRecordMeasurable : ∀ c, Measurable
      (fun p : Ω × FiniteClocks.Histories (Bool × Bool) (fun c ↦ N c.1) ↦
        nativeActionHistory ((D p.1).flow.schedule p.2 c)))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (enter delivered : Ω → X)
    (he : Measurable enter) (hd : Measurable delivered) (k : ℕ)
    (f : X × ((a : Bool) → ActionSlot (Fin (N a))) → ℝ) (hf : StronglyMeasurable f)
    (hi : Integrable (fun ω ↦ f (GroupEncounter.record D delivered k ω)) μ) :
    μ[fun ω ↦ f (GroupEncounter.record D delivered k ω) |
        MeasurableSpace.comap enter inferInstance] =ᵐ[μ]
      fun ω ↦ ∫ r, f r ∂encounterKernel μ enter
        (GroupEncounter.record D delivered k) (enter ω) :=
  Messages.message_delivery_kernel_additive_floor_corner D prescribedRecordMeasurable
    μ enter delivered he hd k f hf hi

/-- 21.11; ORDER L36. P: type set Theta, finite messages M and finite complete outcome records O;
S is the original type-indexed message mixture, G its same feasible implemented continuation,
and U the true type's outcome utility including all message cost and timing. E: hS and hG
are probability laws and messageOptimal is the original optimal-message comparison. The
private committed direct simulation F has probability outcome laws and no type benefits by
reporting another type. Named hypotheses: Theta,M,O,_inst,_inst_1,S,G,U,hS,hG,messageOptimal.
This is entry-only: MC1.13 also permits nonfinite complete outcome records, and the theorem
does not construct a device, new obedience, receiver acquisition, or truthful native acts.
Its original best-reply hold belongs to the entry's fixed strategic corner, not a supplied
step in a general native theorem. Existing source: Messages.finite_revelation_corner,
whose statement and full proof were read for L36. -/
@[clause "21.11"]
theorem result_21_11_finite_revelation_corner {Θ M O : Type*} [Fintype M] [Fintype O]
    (S : Θ → M → ℝ) (G : M → O → ℝ) (U : Θ → O → ℝ)
    (hS : ∀ θ, FiniteDecision.Probability (S θ))
    (hG : ∀ m, FiniteDecision.Probability (G m))
    (messageOptimal : ∀ θ, FiniteDecision.BestReply (S θ)
      (fun m ↦ FiniteDecision.mean (G m) (U θ))) :
    let F := fun θ o ↦ ∑ m, S θ m * G m o
    (∀ θ, FiniteDecision.Probability (F θ)) ∧
      ∀ θ report, FiniteDecision.mean (F report) (U θ) ≤ FiniteDecision.mean (F θ) (U θ) :=
  Messages.finite_revelation_corner S G U hS hG messageOptimal

end
end MindFormal

-- ORDER L52: complete clause candidates; no independent confirmations.
namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal BigOperators ENNReal Topology
universe u_1 u_2 u_3 u_4 u_5

local instance L52_groundProbability {Ω : Type u_1} [MeasurableSpace Ω] {N n : ℕ}
    {T : Type u_2} {Λ : Type u_3} {J : Type u_4} [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) : IsProbabilityMeasure E.ground.μ :=
  E.ground.probability

/-- 19.32; ORDER L52. The proof's admitted witness has nonconstant gain, positive distinct kind rates,
continuing writers and nonzero C2 rows, recurrent native focus and an always-qualified constant
action read above its bar. Every release on every path emits output zero; its slot law is the same
point mass at every release. Output one is never emitted and is a strictly profitable external
deviation under the declared payoff. This holds for every family E, hence every finite population
and bounded causal act-return coupling. Settled here concerns the action law, not an invariant
augmented-state distribution. P: population/index and ground spaces and existing experiments E. E:
hI identifies each mind with the fully proved admitted witness. No experiment is constructed and no
native move or chance is assumed. Named hypotheses: P A, Ω, _inst, _inst_1, E. E _hI. U none. -/
theorem result_19_32_constant_readout :
∀ {A : Type u_1} {Ω : Type u_2} [_inst : DecidableEq A] [_inst_1 : MeasurableSpace Ω]
  (E : A → MindFormal.StateExperiment Ω 2 2 Unit Unit Unit)
  (_hI : ∀ (a : A), (E a).mind = MindFormal.ConstantReadout.mind),
  MindFormal.InstanceAdmission MindFormal.ConstantReadout.mind ∧
    (MindFormal.ConstantReadout.mind.gain 0 < MindFormal.ConstantReadout.mind.gain fun _ _ ↦ 1) ∧
      (∀ (a : A) (ω : Ω) (H : ℝ≥0) (j : ℕ), (j : ℝ) ≤ (H : ℝ) → (E a).supportRecord H Bool.false j ω = (↑j, Sum.inl 0)) ∧
        (∀ (a : A) (ω : Ω) (H : ℝ≥0) (j : ℕ), (j : ℝ) ≤ (H : ℝ) → ∃ i, (E a).supportRecord H Bool.true j ω = (↑j, Sum.inl i)) ∧
          (∀ (a : A) (ω : Ω) (H : ℝ≥0) (j : ℕ) (t : ℝ), (E a).supportRecord H Bool.false j ω ≠ (t, Sum.inl 1)) ∧
            (∀ (a : A) (H : ℝ≥0) (j : ℕ),
                (j : ℝ) ≤ (H : ℝ) →
                  MeasureTheory.Measure.map (fun ω ↦ ((E a).supportRecord H Bool.false j ω).2) (E a).ground.μ =
                    MeasureTheory.Measure.dirac (Sum.inl 0)) ∧
              ¬MindFormal.FiniteDecision.BestReply MindFormal.ConstantReadout.played MindFormal.ConstantReadout.payoff ∧
                ∀ (a : A),
                  MindFormal.ConstantReadout.payoff (Function.update (fun _ : A ↦ (0 : Fin 2)) a 1 a) >
                    MindFormal.ConstantReadout.payoff ((fun _ : A ↦ (0 : Fin 2)) a) :=
  @MindFormal.constant_read_obstruction

/-- 19.32; ORDER L52. On an exact finite strategic projection, each dependent menu D i is the complete
contingent-policy menu, J i its declared payoff against the partners' retained response policies,
and played its policy law. Nash holds exactly when every full-policy unilateral regret is zero. P:
I, D, finite/nonempty menu data, played and J. E: hp gives probability laws. The projection,
information and counterfactual payoff specification are the entry's external comparison data; pooled
reached-node frequencies cannot stand in for them. No equilibrium of a native process is assumed or
asserted. Named hypotheses: P I, D, _inst, played, J. E _inst_1, _hp. U none. -/
theorem result_19_32_full_policy_nash :
∀ {I : Type u_1} {D : I → Type u_2} [_inst : (i : I) → Fintype (D i)] [_inst_1 : ∀ (i : I), Nonempty (D i)]
  (played J : (i : I) → D i → ℝ) (_hp : ∀ (i : I), MindFormal.FiniteDecision.Probability (played i)),
  MindFormal.PolicyTests.nash played J ↔
    ∀ (i : I), Finset.univ.sup' Finset.univ_nonempty (J i) - MindFormal.FiniteDecision.mean (played i) (J i) = 0 :=
  @MindFormal.PolicyTests.nash_iff_regret

/-- 19.32; ORDER L52. The external subgame-perfect test is whole-game Nash together with the same
inequalities in every genuine proper subgame, including unreached ones. P: G indexes exactly all
genuine proper subgames without cutting information sets; I, D, C are the dependent full-policy
menus and played, J, continuation, payoff are their exact projection laws/payoffs. All
type/finiteness data are P; there are no E hypotheses. The conclusion quantifies every probability
deviation at every indexed subgame, retaining contingent partner responses. This is a
definition/test, not a claim that learning passes it. Named hypotheses: P G, I, D, C, _inst,
_inst_1, played, J, continuation, payoff. E none. U none. -/
theorem result_19_32_genuine_subgames :
∀ {G : Type u_1} {I : Type u_2} {D : I → Type u_3} {C : G → I → Type u_4} [_inst : (i : I) → Fintype (D i)]
  [_inst_1 : (g : G) → (i : I) → Fintype (C g i)] (played J : (i : I) → D i → ℝ)
  (continuation payoff : (g : G) → (i : I) → C g i → ℝ),
  MindFormal.PolicyTests.subgamePerfect played J continuation payoff ↔
    (∀ (i : I) (q : D i → ℝ),
        MindFormal.FiniteDecision.Probability q →
          MindFormal.FiniteDecision.mean q (J i) ≤ MindFormal.FiniteDecision.mean (played i) (J i)) ∧
      ∀ (g : G) (i : I) (q : C g i → ℝ),
        MindFormal.FiniteDecision.Probability q →
          MindFormal.FiniteDecision.mean q (payoff g i) ≤ MindFormal.FiniteDecision.mean (continuation g i) (payoff g i) :=
  @MindFormal.PolicyTests.subgame_test

/-- 19.32; ORDER L52. In the fixed finite perfect-recall comparison, the sequential test consists of all
assessed continuation-policy gain inequalities and one simultaneous completely mixed consistency
sequence. P: X and Y with their metric structures, mixed the completely mixed profiles after
impossible chance branches are removed, bayes the complete simultaneous conditional-node map, gain
the full continuation gains, and b,m the assessment. E: none. Closure of the graph is proved
equivalent to a single sequence; independent off-path sequences are not substituted. This is an
external behavioral label; no assessment read is installed in the mind. Named hypotheses: P X, Y, D,
_inst, _inst_1, mixed, bayes, gain, b, m. E none. U none. -/
theorem result_19_32_sequential_test :
∀ {X : Type u_1} {Y : Type u_2} {D : Type u_3} [_inst : PseudoMetricSpace X] [_inst_1 : PseudoMetricSpace Y]
  (mixed : Set X) (bayes : X → Y) (gain : D → X × Y → ℝ) (b : X) (m : Y),
  MindFormal.PolicyTests.sequentialTest mixed bayes gain (b, m) ↔
    (∀ (d : D), gain d (b, m) ≤ 0) ∧
      ∃ sequence,
        (∀ (r : ℕ), sequence r ∈ mixed) ∧
          Filter.Tendsto sequence Filter.atTop (𝓝 b) ∧ Filter.Tendsto (bayes ∘ sequence) Filter.atTop (𝓝 m) :=
  @MindFormal.PolicyTests.sequential_test

/-- 19.32; ORDER L52. Actual full-policy regret is at most 2*epsilon+gamma. P: D is the complete finite
nonempty policy menu, J is actual continuation payoff, prediction the declared acquired prediction
read, played its native continuation law, and epsilon,gamma the requested tolerances. E: herr is
uniform error over every policy, hchoice the entry's predicted-choice-loss bound, and hp the played
probability law. Both errors of the two compared returns are charged. The conclusion is derived, not
an assumed optimizer, and it makes no claim that experience alone establishes either E condition.
Named hypotheses: P D, _inst, J, prediction, played, ε, γ. E _inst_1, _herr, _hchoice, _hp. U none. -/
theorem result_19_32_prediction_regret :
∀ {D : Type u_1} [_inst : Fintype D] [_inst_1 : Nonempty D] (J prediction played : D → ℝ) {ε γ : ℝ}
  (_herr : ∀ (d : D), |prediction d - J d| ≤ ε)
  (_hchoice : ∀ (d : D), prediction d - MindFormal.FiniteDecision.mean played prediction ≤ γ)
  (_hp : MindFormal.FiniteDecision.Probability played),
  Finset.univ.sup' Finset.univ_nonempty J - MindFormal.FiniteDecision.mean played J ≤ 2 * ε + γ :=
  @MindFormal.PolicyTests.prediction_regret

/-- 19.32; ORDER L52. Complete-record total-variation error bounds payoff error by U*epsilon for every
measurable payoff in [0,U]. P: arbitrary measurable record space R, measures mu,nu, payoff u and
U,epsilon. E: both probability instances, hu, hU, hb and htv (the entry's record-law calibration).
The proof integrates level sets and keeps the sharp one-sided-range constant U rather than 2U.
Applied uniformly to every contingent-policy record law, it supplies the entry's uniform payoff
error. The theorem has no finite-record restriction and assumes no native choice or payoff-error
conclusion. Named hypotheses: P R, _inst, μ, ν, u, U, ε. E _inst_1, _inst_2, _hu, _hU, _hb, _htv. U
none. -/
theorem result_19_32_record_payoff :
∀ {R : Type u_1} [_inst : MeasurableSpace R] (μ ν : MeasureTheory.Measure R) [_inst_1 : MeasureTheory.IsProbabilityMeasure μ]
  [_inst_2 : MeasureTheory.IsProbabilityMeasure ν] (u : R → ℝ) (_hu : Measurable u) {U ε : ℝ} (_hU : 0 ≤ U)
  (_hb : ∀ (r : R), u r ∈ Set.Icc 0 U) (_htv : ∀ (A : Set R), MeasurableSet A → |μ.real A - ν.real A| ≤ ε),
  |∫ (r : R), u r ∂μ - ∫ (r : R), u r ∂ν| ≤ U * ε :=
  @MindFormal.PolicyTests.record_payoff

/-- 19.32; ORDER L52. On every finite perfect-information comparison tree, complete local one-move
continuation-loss bounds telescope to the maximum path sum. P: tree includes every history and
relevant entering state, all native and deviating policies, chance/partner nodes, and nodewise
gamma/epsilon budgets. E: hl makes both policies probability laws and fixes chance/partner policies;
hm is exactly the entry's local loss premise at every controlled node, including nodes unreached by
native play. Native and counterfactual continuation payoffs and pathBudget are defined by backwards
evaluation; the whole-policy regret bound is proved. No native dynamics or second run interface is
introduced. Named hypotheses: P tree. E _hl, _hm. U none. -/
theorem result_19_32_policy_telescoping :
∀ (tree : MindFormal.PolicyTests.PolicyTree) (_hl : tree.legal) (_hm : tree.localMargins),
  tree.deviated - tree.native ≤ tree.pathBudget :=
  @MindFormal.PolicyTests.PolicyTree.telescoping

/-- 19.32; ORDER L52. A path's actual reach probability is at least the product of its successive
conditional edge lower bounds. P: original probability measure mu, arbitrary events edge, bounds p
and finite depth d; measurable-space data are P. E: the probability instance, hp and hedge are the
entry's declared conditional edge opportunities, including timing, chance and disclosure. The final
path reach is derived by the existing conditional-prefix product identity without independence. This
bound on given record laws needs no joint group construction and assumes no path-reach conclusion.
Named hypotheses: P Ω, _inst, μ, edge, p, d. E _inst_1, _hp, _hedge. U none. -/
theorem result_19_32_path_reach :
∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [_inst_1 : MeasureTheory.IsProbabilityMeasure μ]
  (edge : ℕ → Set Ω) (p : ℕ → ℝ) (d : ℕ) (_hp : ∀ k < d, 0 ≤ p k)
  (_hedge : ∀ k < d, p k ≤ MindFormal.conditionalSuccess μ edge k),
  ∏ k ∈ Finset.range d, p k ≤ μ.real (MindFormal.prefixEvent edge d) :=
  @MindFormal.PolicyTests.path_reach

/-- 19.32; ORDER L52. For any requested finite R blocks, the probability of no diagnostic-path visit is
at most (1-p)^R. P: mu, visit, p,R and measurable-space data. E: probability, hp in [0,1], hm for
the requested blocks and opportunity lower-bounds success conditional on the complete past of
failures whenever that event has positive mass. The failure recurrence and final no-visit
probability are derived; independence and a supplied coverage bound are absent. The statement
requires opportunities only before R, and is a bound in opportunity blocks, not a calendar-time
guarantee. Named hypotheses: P Ω, _inst, μ, visit, p, R. E _inst_1, _hp, _hm, _opportunity. U none. -/
theorem result_19_32_no_visit :
∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [_inst_1 : MeasureTheory.IsProbabilityMeasure μ]
  (visit : ℕ → Set Ω) {p : ℝ} (_hp : p ∈ Set.Icc 0 1) (R : ℕ) (_hm : ∀ k < R, MeasurableSet (visit k))
  (_opportunity :
    ∀ k < R,
      μ.real (MindFormal.prefixEvent (fun j ↦ (visit j)ᶜ) k) ≠ 0 →
        p ≤
          μ.real (MindFormal.prefixEvent (fun j ↦ (visit j)ᶜ) k ∩ visit k) /
            μ.real (MindFormal.prefixEvent (fun j ↦ (visit j)ᶜ) k)),
  μ.real (MindFormal.prefixEvent (fun j ↦ (visit j)ᶜ) R) ≤ (1 - p) ^ R :=
  @MindFormal.PolicyTests.no_visit_conditional

/-- 19.32; ORDER L52. For the fixed finite perfect-recall game, every convergent subsequence has
nonpositive assessed continuation gains and belongs to the closed simultaneous consistency set. P:
finite coordinates sigma and pure continuation policies D, gain their finite payoff polynomials,
graph the completely mixed simultaneous Bayes graph, a the acquired profile/assessment sequence. E:
hg says the graph is nonempty, hr is vanishing full continuation regret and hc is distance to its
closure tending to zero. Polynomial continuity and passage of every inequality/consistency test to
the limit are proved. Compactness of the finite game's simplices supplies accumulation points; the
theorem asserts the property of all such points and does not assert native convergence. Named
hypotheses: P σ, D, _inst, _inst_1, gain, graph, a, φ, limit. E _inst_2, _hg, _hr, _hc, _hφ, _hlim.
U none. -/
theorem result_19_32_sequential_accumulations :
∀ {σ : Type u_1} {D : Type u_2} [_inst : Fintype σ] [_inst_1 : Fintype D] [_inst_2 : Nonempty D]
  (gain : D → MvPolynomial σ ℝ) (graph : Set (σ → ℝ)) (_hg : graph.Nonempty) (a : ℕ → σ → ℝ)
  (_hr : Filter.Tendsto (fun r ↦ MindFormal.PolicyTests.fullRegret gain (a r)) Filter.atTop (𝓝 0))
  (_hc : Filter.Tendsto (fun r ↦ Metric.infDist (a r) (closure graph)) Filter.atTop (𝓝 0)) (φ : ℕ → ℕ),
  ∀ (_hφ : StrictMono φ) (limit : σ → ℝ)
    (_hlim : Filter.Tendsto (a ∘ φ) Filter.atTop (𝓝 limit)),
        (∀ (d : D), (MvPolynomial.eval limit) (gain d) ≤ 0) ∧ limit ∈ closure graph :=
  @MindFormal.PolicyTests.sequential_accumulations

/-- 19.19; ORDER L52. For the declared anonymous independently paired picking instrument, matching is
the diagonal mass sum p(a)^2. Moving a positive amount from other labels toward an already modal
label preserves the probability law and strictly raises this matching probability; the exact IG2.4
difference is included. P: arbitrary finite label menu A, distribution p, transfer d and modal label
ell. E: hp, hd, modal and positive are precisely the entry's legal-transfer/modal conditions.
Pairing here is the source's matched product instrument; a correlated joint partner law is not
silently replaced by a product. No group run or native picking law is assumed. Named hypotheses: P
A, _inst, _inst_1, p, d, ell. E _hp, _hd, _modal, _positive. U none. -/
@[clause "19.19" 2]
theorem result_19_19_anonymous_matching :
∀ {A : Type u_1} [_inst : Fintype A] [_inst_1 : DecidableEq A] (p d : A → ℝ) (ell : A)
  (_hp : MindFormal.FiniteDecision.Probability p) (_hd : ∀ (a : A), a ≠ ell → d a ∈ Set.Icc 0 (p a))
  (_modal : ∀ (a : A), p a ≤ p ell) (_positive : ∃ a, a ≠ ell ∧ 0 < d a),
  MindFormal.FiniteDecision.Probability (MindFormal.FocalMatching.transfer p d ell) ∧
    MindFormal.FocalMatching.anonymousMatch p <
        MindFormal.FocalMatching.anonymousMatch (MindFormal.FocalMatching.transfer p d ell) ∧
      MindFormal.FocalMatching.anonymousMatch (MindFormal.FocalMatching.transfer p d ell) -
          MindFormal.FocalMatching.anonymousMatch p =
        2 * ∑ a ∈ Finset.univ.erase ell, d a * (p ell - p a) + (∑ a ∈ Finset.univ.erase ell, d a) ^ 2 +
          ∑ a ∈ Finset.univ.erase ell, d a ^ 2 :=
  @MindFormal.FocalMatching.anonymous_matching_increases

set_option maxHeartbeats 3000000 in
-- Elaborating the complete dependent native-reference family needs this budget.
/-- 19.26; ORDER L52. For every existing StateExperiment and any family of preparations, the
independently calibrated acquired partner forecast selects a modal matching best reply at the
specified original native action slot, with its complete state-dependent-noise failure bill. P: the
existing experiments, full reference/driver data, comparison budgets, all prefix windows/winners,
forecast and partner read. E: the named full reference, bracket, corridor, mode, read and clock
margins, forecast_max, calibrated and hread. The full reference covers the history-certified
incoming and outgoing routes, complete pool/targets and continuing II/III; both stage residuals are
paid in hmode. The calibration is a separate partner-prediction test, not a current-partner answer.
All predecessor native releases, marks and probability bounds are derived by the existing full
comparison. This implements the conditional one-step modal best reply, not acquisition of a
hierarchy or an unconditional matching improvement. Named hypotheses: P Ω, _inst, N, n, T, Λ, J,
_inst_1, _inst_2, _inst_3, Cases, E, H, y, g, v, defect, f, clearance, b, Q, L, entering, mode,
comparison, epsilon, cap, K, guardMod, scoreMod, lo, hi, winner, forecast, partner, q. E _hH,
_hadapt, _hg, _hL, _he, _hm, _hc, _hQ, _hb, _hpos, _hcapm, _hcap, _budget, _href, _hrefdriver,
_hdefect, _hstart, _hmodes, _hmode, _hlip, _hclose, _hyphys, _hgm, _hsm, _guardLip, _scoreLip,
_htimes, _hreleases, _before, _qualifies, _dominates, _forecast_max, _calibrated, _hread. U none. -/
@[clause "19.26" 1 3 4]
theorem result_19_26_calibrated_native :
∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2} {Λ : Type u_3} {J : Type u_4}
  [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] (Cases : Type u_5)
  (E : (caseArg : Cases) → MindFormal.StateExperiment Ω N n T Λ J) {H : (caseArg : Cases) → ℝ≥0}
  (_hH : ∀ (caseArg : Cases), H caseArg ≤ (E caseArg).horizon)
  (y : (caseArg : Cases) → (a : Ω) → C(ℝ≥0, MindFormal.MindState (Fin N) n T Λ))
  (_hadapt : ∀ (caseArg : Cases), MeasureTheory.StronglyAdapted (E caseArg).ground.filtration fun t z ↦ (y caseArg z) t)
  (g : (caseArg : Cases) → (a : Ω) → (a : ℝ) → MindFormal.MindState (Fin N) n T Λ)
  (_hg : ∀ (caseArg : Cases) (z : Ω), IntervalIntegrable (g caseArg z) ℙ 0 ↑(H caseArg))
  (v defect :
    (caseArg : Cases) → (a : Ω) → C(↑(MindFormal.HorizonTime ↑(H caseArg)), MindFormal.MindState (Fin N) n T Λ))
  (f :
    (caseArg : Cases) →
      (a : MindFormal.CoordinateIndex (Fin N) n T Λ) →
        (a : J) →
          ↥(MeasureTheory.Lp ℝ 2
              (MindFormal.ItoFiltration.predMeasure (E caseArg).ground.filtration (E caseArg).ground.μ
                (E caseArg).horizon)))
  (clearance : (caseArg : Cases) → ℝ≥0) (b Q : (caseArg : Cases) → (a : MindFormal.CoordinateIndex (Fin N) n T Λ) → ℝ)
  {L entering mode comparison epsilon : (caseArg : Cases) → ℝ} (_hL : ∀ (caseArg : Cases), 0 ≤ L caseArg)
  (_he : ∀ (caseArg : Cases), 0 ≤ entering caseArg) (_hm : ∀ (caseArg : Cases), 0 ≤ mode caseArg)
  (_hc : ∀ (caseArg : Cases), 0 ≤ comparison caseArg)
  (_hQ : ∀ (caseArg : Cases) (c : MindFormal.CoordinateIndex (Fin N) n T Λ), 0 ≤ Q caseArg c)
  (_hb : ∀ (caseArg : Cases) (c : MindFormal.CoordinateIndex (Fin N) n T Λ), 0 ≤ b caseArg c)
  (_hpos : ∀ (caseArg : Cases) (c : MindFormal.CoordinateIndex (Fin N) n T Λ) (_a : Q caseArg c ≠ 0), 0 < b caseArg c)
  (cap : (caseArg : Cases) → Set Ω) (_hcapm : ∀ (caseArg : Cases), MeasurableSet (cap caseArg))
  (_hcap : ∀ (caseArg : Cases), 1 - epsilon caseArg ≤ (E caseArg).ground.μ.real (cap caseArg))
  (_budget :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (c : MindFormal.CoordinateIndex (Fin N) n T Λ),
      MindFormal.Transactions.comparisonBracket (E caseArg) (MindFormal.Transactions.coordinateRead c) (f caseArg c)
          (MindFormal.Transactions.comparisonExit (E caseArg) (y caseArg) (clearance caseArg)) (H caseArg) z ≤
        ENNReal.ofReal (Q caseArg c))
  (_href :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg),
      MindFormal.reflectedForcing (NNReal.coe_nonneg (H caseArg)) MindFormal.mindFloor (g caseArg z) (_hg caseArg z)
          ((y caseArg z) 0) (v caseArg z) =
        MindFormal.Transactions.referenceRestriction (H caseArg) (y caseArg z))
  (_hrefdriver :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(MindFormal.HorizonTime ↑(H caseArg)))
      (c : MindFormal.CoordinateIndex (Fin N) n T Λ),
      (v caseArg z) t c =
        MindFormal.ItoFiltration.itoVecCont (E caseArg).ground.brownian (E caseArg).horizon (f caseArg c)
            ⟨↑t, t.property.left⟩ z +
          (defect caseArg z) t c)
  (_hdefect :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(MindFormal.HorizonTime ↑(H caseArg))),
      ‖(defect caseArg z) t‖ ≤ comparison caseArg)
  (_hstart :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg),
      ‖↑((E caseArg).supportHistory z).start - (y caseArg z) 0‖ ≤ entering caseArg)
  (_hmodes :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg),
      IntervalIntegrable
        (fun s ↦
          ‖MindFormal.assembledDrift ((E caseArg).supportHistory z).data
                ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledInput s)
                ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledMode s)
                ((ContinuousMap.IccExtend (NNReal.coe_nonneg (H caseArg))
                    (MindFormal.Transactions.referenceRestriction (H caseArg) (y caseArg z)))
                  s) -
              g caseArg z s‖)
        ℙ 0 ↑(H caseArg))
  (_hmode :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(MindFormal.HorizonTime ↑(H caseArg))),
      ∫ (s : ℝ) in 0..↑t,
          ‖MindFormal.assembledDrift ((E caseArg).supportHistory z).data
                ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledInput s)
                ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledMode s)
                ((ContinuousMap.IccExtend (NNReal.coe_nonneg (H caseArg))
                    (MindFormal.Transactions.referenceRestriction (H caseArg) (y caseArg z)))
                  s) -
              g caseArg z s‖ ≤
        mode caseArg)
  (_hlip :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(MindFormal.HorizonTime ↑(H caseArg)))
      (x : MindFormal.MindState (Fin N) n T Λ) (_a : MindFormal.PhysicalMindState x)
      (_a : ‖x - (MindFormal.Transactions.referenceRestriction (H caseArg) (y caseArg z)) t‖ ≤ ↑(clearance caseArg)),
      ‖MindFormal.assembledDrift ((E caseArg).supportHistory z).data
              ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledInput ↑t)
              ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledMode ↑t) x -
            MindFormal.assembledDrift ((E caseArg).supportHistory z).data
              ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledInput ↑t)
              ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledMode ↑t)
              ((MindFormal.Transactions.referenceRestriction (H caseArg) (y caseArg z)) t)‖ ≤
        L caseArg * ‖x - (MindFormal.Transactions.referenceRestriction (H caseArg) (y caseArg z)) t‖)
  (_hclose :
    ∀ (caseArg : Cases),
      MindFormal.Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode caseArg)
          (comparison caseArg) <
        ↑(clearance caseArg))
  (_hyphys : ∀ (caseArg : Cases) (z : Ω) (t : ℝ≥0), MindFormal.PhysicalMindState ((y caseArg z) t))
  (K : (caseArg : Cases) → ℕ) (guardMod scoreMod : (caseArg : Cases) → (a : Fin N) → ℝ)
  (_hgm : ∀ (caseArg : Cases) (j : Fin N), 0 ≤ guardMod caseArg j)
  (_hsm : ∀ (caseArg : Cases) (j : Fin N), 0 ≤ scoreMod caseArg j)
  (_guardLip :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H caseArg))
      (x : MindFormal.PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j : Fin N),
      |(((E caseArg).supportHistory z).reads.guards Bool.false) x j -
            (((E caseArg).supportHistory z).reads.guards Bool.false)
              ⟨(y caseArg z) t.toNNReal, _hyphys caseArg z t.toNNReal⟩ j| ≤
        guardMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (_scoreLip :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H caseArg))
      (x : MindFormal.PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j : Fin N),
      |(((E caseArg).supportHistory z).reads.scores Bool.false) x j -
            (((E caseArg).supportHistory z).reads.scores Bool.false)
              ⟨(y caseArg z) t.toNNReal, _hyphys caseArg z t.toNNReal⟩ j| ≤
        scoreMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (lo hi : (caseArg : Cases) → (a : Ω) → (a : ℕ) → ℝ) (winner : (caseArg : Cases) → (a : Ω) → (a : ℕ) → Fin N)
  (_htimes :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      0 ≤ lo caseArg z k ∧ lo caseArg z k ≤ hi caseArg z k ∧ hi caseArg z k ≤ ↑(H caseArg))
  (_hreleases :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      MindFormal.Transactions.windowRelease (hi caseArg z) (((E caseArg).supportHistory z).pause Bool.false) k ≤
        hi caseArg z k)
  (_before :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg) (t : ℝ)
      (_a :
        t ∈
          Set.Ico
            (MindFormal.Transactions.windowRelease (lo caseArg z) (((E caseArg).supportHistory z).pause Bool.false) k)
            (lo caseArg z k))
      (j : Fin N),
      (((E caseArg).supportHistory z).reads.guards Bool.false) ⟨(y caseArg z) t.toNNReal, _hyphys caseArg z t.toNNReal⟩
            j +
          guardMod caseArg j *
            MindFormal.Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
              (mode caseArg) (comparison caseArg) <
        0)
  (_qualifies :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      guardMod caseArg (winner caseArg z k) *
          MindFormal.Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
            (mode caseArg) (comparison caseArg) ≤
        (((E caseArg).supportHistory z).reads.guards Bool.false)
          ⟨(y caseArg z) (hi caseArg z k).toNNReal, _hyphys caseArg z (hi caseArg z k).toNNReal⟩ (winner caseArg z k))
  (_dominates :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg) (t : ℝ)
      (_a : t ∈ Set.Icc (lo caseArg z k) (hi caseArg z k)) (j : Fin N) (_a : j ≠ winner caseArg z k),
      guardMod caseArg (winner caseArg z k) *
            MindFormal.Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
              (mode caseArg) (comparison caseArg) ≤
          (((E caseArg).supportHistory z).reads.guards Bool.false)
            ⟨(y caseArg z) t.toNNReal, _hyphys caseArg z t.toNNReal⟩ (winner caseArg z k) ∧
        (((E caseArg).supportHistory z).reads.scores Bool.false) ⟨(y caseArg z) t.toNNReal, _hyphys caseArg z t.toNNReal⟩
              j +
            scoreMod caseArg j *
              MindFormal.Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
                (mode caseArg) (comparison caseArg) <
          (((E caseArg).supportHistory z).reads.scores Bool.false)
              ⟨(y caseArg z) t.toNNReal, _hyphys caseArg z t.toNNReal⟩ (winner caseArg z k) -
            scoreMod caseArg (winner caseArg z k) *
              MindFormal.Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
                (mode caseArg) (comparison caseArg))
  (forecast partner : Cases → Ω → Fin N → ℝ)
  (_forecast_max : ∀ (q : Cases) (z : Ω) (a : Fin N), forecast q z a ≤ forecast q z (winner q z (K q)))
  (_calibrated :
    ∀ (q : Cases) (z : Ω) (a : Fin N),
      (∀ (j : Fin N), forecast q z j ≤ forecast q z a) → ∀ (j : Fin N), partner q z j ≤ partner q z a)
  (_hread : ∀ (q : Cases), Measurable fun z ↦ winner q z (K q)) (q : Cases),
  (∀ (z : Ω), MindFormal.FiniteDecision.BestReply (fun a ↦ if a = winner q z (K q) then 1 else 0) (partner q z)) ∧
    MeasurableSet {z | ((E q).supportRecord (H q) Bool.false (K q) z).2 = Sum.inl (winner q z (K q))} ∧
      1 - Min.min 1 (epsilon q + ∑ j, MindFormal.Transactions.bracketPrice (b q j) (Q q j)) ≤
        (E q).ground.μ.real {z | ((E q).supportRecord (H q) Bool.false (K q) z).2 = Sum.inl (winner q z (K q))} :=
  @MindFormal.ForecastNative.calibrated_route

/-- 19.26; ORDER L52. G14 is obtained by integrating the declared two-stage comparison with zero
forecast starts, zero response-difference start, constant forecast targets and a common integrable
response background. The exact advantage is chi*(hL-hR)*(1-(1+nu*H)*exp(-nu*H)); the bracket is
positive, has derivative nu^2*H*exp(-nu*H)>0, and gives positive advantage for chi>0 and hL>hR. P:
nu,H,chi,hL,hR and background. E: hnu,hH,hb. These are the entry's named target/reference holds, not
a replacement propagation rule for the native mind. Native use pays the complete continuing-writer,
target, clock and noise residuals in the separate native theorem. Named hypotheses: P ν, H, χ, hL,
hR, background. E _hν, _hH, _hb. U none. -/
@[clause "19.26" 2]
theorem result_19_26_two_stage :
∀ {ν H χ hL hR : ℝ} (_hν : 0 < ν) (_hH : 0 < H) (background : ℝ → ℝ) (_hb : IntervalIntegrable background ℙ 0 H),
  MindFormal.expConv ν 0 (fun t ↦ background t + χ * MindFormal.expConv ν 0 (fun _ ↦ hL) t) H -
        MindFormal.expConv ν 0 (fun t ↦ background t + χ * MindFormal.expConv ν 0 (fun _ ↦ hR) t) H =
      χ * (hL - hR) * (1 - (1 + ν * H) * Real.exp (-ν * H)) ∧
    0 < 1 - (1 + ν * H) * Real.exp (-ν * H) ∧
      HasDerivAt (fun t ↦ 1 - (1 + ν * t) * Real.exp (-ν * t)) (ν ^ 2 * H * Real.exp (-ν * H)) H ∧
        0 < ν ^ 2 * H * Real.exp (-ν * H) ∧
          (0 < χ → hR < hL → 0 < χ * (hL - hR) * (1 - (1 + ν * H) * Real.exp (-ν * H))) :=
  @MindFormal.ForecastNative.forecast_comparison

/-- 19.35; ORDER L52. SA1 and its difference between both complete continuations hold on every pair of
original StateExperiments and every path. P: the two experiments E, omega, common affine contrast
coefficient chi, signed kind/horizon weights ell, output indices i,j and horizon H. E: hH.
Replay.score is precisely the common affine read contrast; the common offset cancels. scoreExpansion
includes the actual targets, both entering activities, entering values, complete signed III credit,
original value innovations and activity innovation plus minimal reflection regulator. The
convolution is written in its ordinary integration-by-parts form, so no Brownian derivative is used.
Nothing holds gain, W, values, focus, traces or returns fixed, and no actual race conclusion is
asserted by the identity alone. Named hypotheses: P N, n, T, Λ, _inst, _inst_1, Ω, J, _inst_2,
_inst_3, E, ω, χ, ell, i, j, H. E _hH. U none. -/
theorem result_19_35_signed_score :
∀ {N n : ℕ} {T : Type u_1} {Λ : Type u_2} [_inst : Fintype T] [_inst_1 : Fintype Λ] {Ω : Type u_3} {J : Type u_4}
  [_inst_2 : MeasurableSpace Ω] [_inst_3 : Fintype J] (E : Bool → MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (χ : ℝ)
  (ell : T → Fin n → ℝ) (i j : Fin N) {H : ℝ} (_hH : 0 ≤ H),
  (∀ (b : Bool),
      MindFormal.Replay.score ((E b).supportHistory ω) χ ell i j H =
        MindFormal.Replay.scoreExpansion (E b) ω χ ell i j H) ∧
    MindFormal.Replay.score ((E Bool.true).supportHistory ω) χ ell i j H -
        MindFormal.Replay.score ((E Bool.false).supportHistory ω) χ ell i j H =
      MindFormal.Replay.scoreExpansion (E Bool.true) ω χ ell i j H -
        MindFormal.Replay.scoreExpansion (E Bool.false) ω χ ell i j H :=
  @MindFormal.Replay.paired_score_accounting

set_option maxHeartbeats 3000000 in
-- Elaborating the complete dependent native-reference family needs this budget.
/-- 19.35; ORDER L52. For every family of original StateExperiments, the source's complete reference
score/qualification, rival, clock and earlier-event margins derive the specified native next mark
and its complete good event and failure bound. P: experiments, full reference/driver data, budgets
and original prefix slots/windows/winners, including c to specify action slots. E: every named
full-reference, bracket, corridor, mode, read and window condition. All actual prefix releases and
marks are proved by the existing complete-comparison theorem, which is cited unchanged. In the
replay application c=false; the theorem also allows focus queries. Random reference winners are
retained before the failure bill is subtracted. No actual certificate, selected action, native
probability or release is assumed; no gain/value/attention/act is frozen. Named hypotheses: P Ω,
_inst, N, n, T, Λ, J, _inst_1, _inst_2, _inst_3, Cases, E, H, y, g, v, defect, f, clearance, b, Q,
L, entering, mode, comparison, epsilon, cap, c, K, guardMod, scoreMod, lo, hi, winner, caseArg. E
_hH, _hadapt, _hg, _hL, _he, _hm, _hc, _hQ, _hb, _hpos, _hcapm, _hcap, _budget, _href, _hrefdriver,
_hdefect, _hstart, _hmodes, _hmode, _hlip, _hclose, _hyphys, _hgm, _hsm, _guardLip, _scoreLip,
_htimes, _hreleases, _before, _qualifies, _dominates. U none. -/
theorem result_19_35_native_release :
∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2} {Λ : Type u_3} {J : Type u_4}
  [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] (Cases : Type u_5)
  (E : (caseArg : Cases) → MindFormal.StateExperiment Ω N n T Λ J) {H : (caseArg : Cases) → ℝ≥0}
  (_hH : ∀ (caseArg : Cases), H caseArg ≤ (E caseArg).horizon)
  (y : (caseArg : Cases) → (a : Ω) → C(ℝ≥0, MindFormal.MindState (Fin N) n T Λ))
  (_hadapt : ∀ (caseArg : Cases), MeasureTheory.StronglyAdapted (E caseArg).ground.filtration fun t z ↦ (y caseArg z) t)
  (g : (caseArg : Cases) → (a : Ω) → (a : ℝ) → MindFormal.MindState (Fin N) n T Λ)
  (_hg : ∀ (caseArg : Cases) (z : Ω), IntervalIntegrable (g caseArg z) ℙ 0 ↑(H caseArg))
  (v defect :
    (caseArg : Cases) → (a : Ω) → C(↑(MindFormal.HorizonTime ↑(H caseArg)), MindFormal.MindState (Fin N) n T Λ))
  (f :
    (caseArg : Cases) →
      (a : MindFormal.CoordinateIndex (Fin N) n T Λ) →
        (a : J) →
          ↥(MeasureTheory.Lp ℝ 2
              (MindFormal.ItoFiltration.predMeasure (E caseArg).ground.filtration (E caseArg).ground.μ
                (E caseArg).horizon)))
  (clearance : (caseArg : Cases) → ℝ≥0) (b Q : (caseArg : Cases) → (a : MindFormal.CoordinateIndex (Fin N) n T Λ) → ℝ)
  {L entering mode comparison epsilon : (caseArg : Cases) → ℝ} (_hL : ∀ (caseArg : Cases), 0 ≤ L caseArg)
  (_he : ∀ (caseArg : Cases), 0 ≤ entering caseArg) (_hm : ∀ (caseArg : Cases), 0 ≤ mode caseArg)
  (_hc : ∀ (caseArg : Cases), 0 ≤ comparison caseArg)
  (_hQ : ∀ (caseArg : Cases) (c : MindFormal.CoordinateIndex (Fin N) n T Λ), 0 ≤ Q caseArg c)
  (_hb : ∀ (caseArg : Cases) (c : MindFormal.CoordinateIndex (Fin N) n T Λ), 0 ≤ b caseArg c)
  (_hpos : ∀ (caseArg : Cases) (c : MindFormal.CoordinateIndex (Fin N) n T Λ) (_a : Q caseArg c ≠ 0), 0 < b caseArg c)
  (cap : (caseArg : Cases) → Set Ω) (_hcapm : ∀ (caseArg : Cases), MeasurableSet (cap caseArg))
  (_hcap : ∀ (caseArg : Cases), 1 - epsilon caseArg ≤ (E caseArg).ground.μ.real (cap caseArg))
  (_budget :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (c : MindFormal.CoordinateIndex (Fin N) n T Λ),
      MindFormal.Transactions.comparisonBracket (E caseArg) (MindFormal.Transactions.coordinateRead c) (f caseArg c)
          (MindFormal.Transactions.comparisonExit (E caseArg) (y caseArg) (clearance caseArg)) (H caseArg) z ≤
        ENNReal.ofReal (Q caseArg c))
  (_href :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg),
      MindFormal.reflectedForcing (NNReal.coe_nonneg (H caseArg)) MindFormal.mindFloor (g caseArg z) (_hg caseArg z)
          ((y caseArg z) 0) (v caseArg z) =
        MindFormal.Transactions.referenceRestriction (H caseArg) (y caseArg z))
  (_hrefdriver :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(MindFormal.HorizonTime ↑(H caseArg)))
      (c : MindFormal.CoordinateIndex (Fin N) n T Λ),
      (v caseArg z) t c =
        MindFormal.ItoFiltration.itoVecCont (E caseArg).ground.brownian (E caseArg).horizon (f caseArg c)
            ⟨↑t, t.property.left⟩ z +
          (defect caseArg z) t c)
  (_hdefect :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(MindFormal.HorizonTime ↑(H caseArg))),
      ‖(defect caseArg z) t‖ ≤ comparison caseArg)
  (_hstart :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg),
      ‖↑((E caseArg).supportHistory z).start - (y caseArg z) 0‖ ≤ entering caseArg)
  (_hmodes :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg),
      IntervalIntegrable
        (fun s ↦
          ‖MindFormal.assembledDrift ((E caseArg).supportHistory z).data
                ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledInput s)
                ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledMode s)
                ((ContinuousMap.IccExtend (NNReal.coe_nonneg (H caseArg))
                    (MindFormal.Transactions.referenceRestriction (H caseArg) (y caseArg z)))
                  s) -
              g caseArg z s‖)
        ℙ 0 ↑(H caseArg))
  (_hmode :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(MindFormal.HorizonTime ↑(H caseArg))),
      ∫ (s : ℝ) in 0..↑t,
          ‖MindFormal.assembledDrift ((E caseArg).supportHistory z).data
                ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledInput s)
                ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledMode s)
                ((ContinuousMap.IccExtend (NNReal.coe_nonneg (H caseArg))
                    (MindFormal.Transactions.referenceRestriction (H caseArg) (y caseArg z)))
                  s) -
              g caseArg z s‖ ≤
        mode caseArg)
  (_hlip :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(MindFormal.HorizonTime ↑(H caseArg)))
      (x : MindFormal.MindState (Fin N) n T Λ) (_a : MindFormal.PhysicalMindState x)
      (_a : ‖x - (MindFormal.Transactions.referenceRestriction (H caseArg) (y caseArg z)) t‖ ≤ ↑(clearance caseArg)),
      ‖MindFormal.assembledDrift ((E caseArg).supportHistory z).data
              ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledInput ↑t)
              ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledMode ↑t) x -
            MindFormal.assembledDrift ((E caseArg).supportHistory z).data
              ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledInput ↑t)
              ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledMode ↑t)
              ((MindFormal.Transactions.referenceRestriction (H caseArg) (y caseArg z)) t)‖ ≤
        L caseArg * ‖x - (MindFormal.Transactions.referenceRestriction (H caseArg) (y caseArg z)) t‖)
  (_hclose :
    ∀ (caseArg : Cases),
      MindFormal.Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode caseArg)
          (comparison caseArg) <
        ↑(clearance caseArg))
  (_hyphys : ∀ (caseArg : Cases) (z : Ω) (t : ℝ≥0), MindFormal.PhysicalMindState ((y caseArg z) t))
  (c : (caseArg : Cases) → Bool) (K : (caseArg : Cases) → ℕ) (guardMod scoreMod : (caseArg : Cases) → (a : Fin N) → ℝ)
  (_hgm : ∀ (caseArg : Cases) (j : Fin N), 0 ≤ guardMod caseArg j)
  (_hsm : ∀ (caseArg : Cases) (j : Fin N), 0 ≤ scoreMod caseArg j)
  (_guardLip :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H caseArg))
      (x : MindFormal.PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j : Fin N),
      |(((E caseArg).supportHistory z).reads.guards (c caseArg)) x j -
            (((E caseArg).supportHistory z).reads.guards (c caseArg))
              ⟨(y caseArg z) t.toNNReal, _hyphys caseArg z t.toNNReal⟩ j| ≤
        guardMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (_scoreLip :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H caseArg))
      (x : MindFormal.PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j : Fin N),
      |(((E caseArg).supportHistory z).reads.scores (c caseArg)) x j -
            (((E caseArg).supportHistory z).reads.scores (c caseArg))
              ⟨(y caseArg z) t.toNNReal, _hyphys caseArg z t.toNNReal⟩ j| ≤
        scoreMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (lo hi : (caseArg : Cases) → (a : Ω) → (a : ℕ) → ℝ) (winner : (caseArg : Cases) → (a : Ω) → (a : ℕ) → Fin N)
  (_htimes :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      0 ≤ lo caseArg z k ∧ lo caseArg z k ≤ hi caseArg z k ∧ hi caseArg z k ≤ ↑(H caseArg))
  (_hreleases :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      MindFormal.Transactions.windowRelease (hi caseArg z) (((E caseArg).supportHistory z).pause (c caseArg)) k ≤
        hi caseArg z k)
  (_before :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg) (t : ℝ)
      (_a :
        t ∈
          Set.Ico
            (MindFormal.Transactions.windowRelease (lo caseArg z) (((E caseArg).supportHistory z).pause (c caseArg)) k)
            (lo caseArg z k))
      (j : Fin N),
      (((E caseArg).supportHistory z).reads.guards (c caseArg)) ⟨(y caseArg z) t.toNNReal, _hyphys caseArg z t.toNNReal⟩
            j +
          guardMod caseArg j *
            MindFormal.Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
              (mode caseArg) (comparison caseArg) <
        0)
  (_qualifies :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      guardMod caseArg (winner caseArg z k) *
          MindFormal.Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
            (mode caseArg) (comparison caseArg) ≤
        (((E caseArg).supportHistory z).reads.guards (c caseArg))
          ⟨(y caseArg z) (hi caseArg z k).toNNReal, _hyphys caseArg z (hi caseArg z k).toNNReal⟩ (winner caseArg z k))
  (_dominates :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg) (t : ℝ)
      (_a : t ∈ Set.Icc (lo caseArg z k) (hi caseArg z k)) (j : Fin N) (_a : j ≠ winner caseArg z k),
      guardMod caseArg (winner caseArg z k) *
            MindFormal.Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
              (mode caseArg) (comparison caseArg) ≤
          (((E caseArg).supportHistory z).reads.guards (c caseArg))
            ⟨(y caseArg z) t.toNNReal, _hyphys caseArg z t.toNNReal⟩ (winner caseArg z k) ∧
        (((E caseArg).supportHistory z).reads.scores (c caseArg))
              ⟨(y caseArg z) t.toNNReal, _hyphys caseArg z t.toNNReal⟩ j +
            scoreMod caseArg j *
              MindFormal.Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
                (mode caseArg) (comparison caseArg) <
          (((E caseArg).supportHistory z).reads.scores (c caseArg))
              ⟨(y caseArg z) t.toNNReal, _hyphys caseArg z t.toNNReal⟩ (winner caseArg z k) -
            scoreMod caseArg (winner caseArg z k) *
              MindFormal.Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
                (mode caseArg) (comparison caseArg))
  (caseArg : Cases),
  ∃ good,
    MeasurableSet good ∧
      good ⊆ cap caseArg ∧
        1 - Min.min 1 (epsilon caseArg + ∑ j, MindFormal.Transactions.bracketPrice (b caseArg j) (Q caseArg j)) ≤
            (E caseArg).ground.μ.real good ∧
          ∀ (z : Ω) (_a : z ∈ good) (k : ℕ) (_a : k ≤ K caseArg),
            ∃ t ∈ Set.Icc (lo caseArg z k) (hi caseArg z k),
              (E caseArg).supportRecord (H caseArg) (c caseArg) k z = (t, Sum.inl (winner caseArg z k)) :=
  @MindFormal.Transactions.family_full_native_prefix

/-- 19.35; ORDER L52. SA2 is solved in its labelled held-support, positive-branch, fixed-numerator,
endpoint-value comparison with equal entering activities. The complete pool is P+L, the adverse
numerator gap is arbitrary d, and the opposed endpoint-value advantage is V>0. P:
V,chi,nu,H,P,L,z,d,g,x0. E: hnu,hV,hpool; the expConv constant-target expression itself states the
reference holds. The exact load formula and reversal boundary are derived, with strict increase for
positive chi,H,d and the exact sign reversal when both advantages exchange roles. This corner is the
ordered clause's own scope. It is not substituted for the moving native target or a universal
direction without matched support. Named hypotheses: P V, χ, ν, H, P, L, z, d, g, x0. E _hν, _hV,
_hpool. U none. -/
theorem result_19_35_load_boundary :
∀ {V χ ν H P L : ℝ} (_hν : 0 < ν) (_hV : 0 < V) (_hpool : 0 < P + L) (z d g x0 : ℝ),
  V +
        χ *
          (MindFormal.expConv ν x0 (fun _ ↦ z / (P + L) - g) H -
            MindFormal.expConv ν x0 (fun _ ↦ (z + d) / (P + L) - g) H) =
      MindFormal.Replay.loadGap V χ ν H d P L ∧
    (0 < MindFormal.Replay.loadGap V χ ν H d P L ↔ χ * (1 - Real.exp (-ν * H)) * d / V - P < L) ∧
      (∀ (L' : ℝ),
          L < L' →
            0 < χ →
              0 < H → 0 < d → MindFormal.Replay.loadGap V χ ν H d P L < MindFormal.Replay.loadGap V χ ν H d P L') ∧
        MindFormal.Replay.loadGap (-V) χ ν H (-d) P L = -MindFormal.Replay.loadGap V χ ν H d P L :=
  @MindFormal.Replay.load_comparison

/-- 19.35; ORDER L52. SA3's exact criterion for a score movement toward i is positivity of the complete
two-term credit integral plus every entering-value, activity and original innovation difference. P:
arbitrary complete physical histories G,F, common affine coefficient chi and signed weights ell,
i,j,H. E: hH. Both changed eligibility at the old surprise and changed surprise at the new
eligibility remain explicit, with every kind and horizon and arbitrary admitted response. The iff is
derived from the original value accounting, not supplied as a score certificate. A positive primary
payment or one positive cue term alone implies no act or causal direction; the next native act still
needs the separate complete race margins. Named hypotheses: P N, n, T, Λ, _inst, _inst_1, G, F, χ,
ell, i, j, H. E _hH. U none. -/
theorem result_19_35_receipt_comparison :
∀ {N n : ℕ} {T : Type u_1} {Λ : Type u_2} [_inst : Fintype T] [_inst_1 : Fintype Λ]
  (G F : MindFormal.PhysicalGlobalData N n T Λ) (χ : ℝ) (ell : T → Fin n → ℝ) (i j : Fin N) {H : ℝ} (_hH : 0 ≤ H),
  MindFormal.Replay.score F χ ell i j H < MindFormal.Replay.score G χ ell i j H ↔
    0 <
      (χ * (G.x H i - G.x H j - (F.x H i - F.x H j)) +
            (MindFormal.Replay.values G ell i j 0 - MindFormal.Replay.values F ell i j 0) +
          ∫ (t : ℝ) in 0..H,
            (MindFormal.Replay.eligibility G i j t - MindFormal.Replay.eligibility F i j t) *
                MindFormal.Replay.surprise F ell t +
              MindFormal.Replay.eligibility G i j t *
                (MindFormal.Replay.surprise G ell t - MindFormal.Replay.surprise F ell t)) +
        (MindFormal.Transactions.ownershipNoise G ell i j H - MindFormal.Transactions.ownershipNoise F ell i j H) :=
  @MindFormal.Replay.receipt_score_iff

/-- 19.35; ORDER L52. SA4 decomposes the actual signed value increment into this outcome cue's secondary
contribution, all remaining primary/other-prediction terms and its original innovation. P: original
StateExperiment E, omega, ell, i,j,o,H and all type/finiteness data. E: identity_response, hH,
hcue,hrest are the source's identity-response and finite/stopped-integral conditions. Every horizon
adds separately. If o is nonprimary, changing its sensory input leaves this same admitted mind's
primary reward map unchanged, proved from its original primary-channel restriction. No second
payment is introduced. This exact decomposition does not freeze cue learning, and it is not by
itself a positive paired-intervention or next-act result. Named hypotheses: P Ω, _inst, N, n, T, Λ,
J, _inst_1, _inst_2, _inst_3, E, ω, ell, i, j, o, H. E _identity_response, _hH, _hcue, _hrest. U
none. -/
theorem result_19_35_secondary_credit :
∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2} {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T]
  [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω)
  (_identity_response : ∀ (z : Fin n → ℝ), E.mind.response z = z) (ell : T → Fin n → ℝ) (i j o : Fin N) {H : ℝ}
  (_hH : 0 ≤ H) (_hcue : IntervalIntegrable (MindFormal.Replay.cueDensity (E.supportHistory ω) ell i j o) ℙ 0 H)
  (_hrest : IntervalIntegrable (MindFormal.Replay.restDensity (E.supportHistory ω) ell i j o) ℙ 0 H),
  MindFormal.Replay.values (E.supportHistory ω) ell i j H - MindFormal.Replay.values (E.supportHistory ω) ell i j 0 =
      ((∫ (t : ℝ) in 0..H, MindFormal.Replay.cueDensity (E.supportHistory ω) ell i j o t) +
          ∫ (t : ℝ) in 0..H, MindFormal.Replay.restDensity (E.supportHistory ω) ell i j o t) +
        MindFormal.Transactions.ownershipNoise (E.supportHistory ω) ell i j H ∧
    (o ∉ E.mind.primary →
      ∀ (u : (a : Fin N) → ℝ) (amount : ℝ), E.mind.drift.reward (Function.update u o amount) = E.mind.drift.reward u) :=
  @MindFormal.replay_secondary_credit

/-- 19.35; ORDER L52. The source's positive lower bounds on eligibility, cue rise-minus-decay and signed
acquired cue value for duration H imply secondary credit at least H*e*f*s. P: the three real factor
functions and H,e,f,s. E: all named nonnegative duration/factor, integrability and pointwise
lower-bound hypotheses. The theorem holds for arbitrary functions and hence for every actual factor
from SA4 on the specified interval. It gives the exact ordered lower-bound constant and assumes no
integral lower bound. All opposing rest, activity and noise contributions, and the native event
margins, remain separate obligations; growth of this one contribution is not a causal or action
conclusion. Named hypotheses: P E, F, S, H, e, f, s. E _hH, _he, _hf, _hs, _hlower, _hi. U none. -/
theorem result_19_35_cue_growth :
∀ {E F S : ℝ → ℝ} {H e f s : ℝ} (_hH : 0 ≤ H) (_he : 0 ≤ e) (_hf : 0 ≤ f) (_hs : 0 ≤ s)
  (_hlower : ∀ t ∈ Set.Icc 0 H, e ≤ E t ∧ f ≤ F t ∧ s ≤ S t) (_hi : IntervalIntegrable (fun t ↦ E t * F t * S t) ℙ 0 H),
  H * e * f * s ≤ ∫ (t : ℝ) in 0..H, E t * F t * S t :=
  @MindFormal.Replay.growth_bound

/-- 19.35; ORDER L52. For every fixed causal economic-record learner, both the latent updated measure
and next response law agree on two matched economic records. P: arbitrary economic records,
latent/output/display spaces, a common initial measure and fixed update/response kernels; the
existing kernel composition is used once per actual observation under the common timing convention.
E: matched equates the ordered economic projections, including observed moves, payments, disclosures
and times. Display material is an omitted input by the declared excluded class, not a new learner
interface. Randomized updates and arbitrary finite record lengths are allowed. A learner receiving
the sensory display, a treatment-specific start, or partners' changed economic records is outside
this matched-record null. Named hypotheses: P R, S, O, Display, _inst, _inst_1, initial, update,
response, records₀, records₁. E _matched. U none. -/
theorem result_19_35_record_learner_null :
∀ {R : Type u_1} {S : Type u_2} {O : Type u_3} {Display : Type u_4} [_inst : MeasurableSpace S]
  [_inst_1 : MeasurableSpace O] (initial : MeasureTheory.Measure S) (update : List R → ProbabilityTheory.Kernel S S)
  (response : List R → ProbabilityTheory.Kernel S O) (records₀ records₁ : List (R × Display))
  (_matched : List.map Prod.fst records₀ = List.map Prod.fst records₁),
  MindFormal.RecordLearners.economicUpdates initial update (List.map Prod.fst records₀) =
      MindFormal.RecordLearners.economicUpdates initial update (List.map Prod.fst records₁) ∧
    ⇑(response (List.map Prod.fst records₀)) ∘ₘ
        MindFormal.RecordLearners.economicUpdates initial update (List.map Prod.fst records₀) =
      ⇑(response (List.map Prod.fst records₁)) ∘ₘ
        MindFormal.RecordLearners.economicUpdates initial update (List.map Prod.fst records₁) :=
  @MindFormal.RecordLearners.fixed_record_laws

/-- 19.35; ORDER L52. On the source's positive eligibility and signed acquired cue-value factors, a
maintained positive actual cue has rise-minus-decay -C/tau<0 and a strictly negative
secondary-credit integral over any positive-duration interval. P: complete physical history G,
cue/output/horizon indices, signed read ell and H. E: hH, hτ, held, positive and hi (using the exact
statement names below). The pointwise decay identity and integral sign are derived. This is SA4's
maintained-cue contribution, not a sign for the complete score, native choice or paired
intervention. Identity response identifies it with the cue contribution in the separate SA4
decomposition; all other actual terms remain. Named hypotheses: P N, n, T, Λ, _inst, _inst_1, G, o,
i, j, a, ell, H. E _hH, _hτ, _held, _positive, _hi. U none. -/
theorem result_19_35_maintained_cue :
∀ {N n : ℕ} {T : Type u_1} {Λ : Type u_2} [_inst : Fintype T] [_inst_1 : Fintype Λ]
  (G : MindFormal.PhysicalGlobalData N n T Λ) (o i j : Fin N) (a : T) (ell : T → Fin n → ℝ) {H : ℝ} (_hH : 0 < H)
  (_hτ : 0 < G.data.τ a) (_held : ∀ t ∈ Set.Ioo 0 H, G.dp t o = 0)
  (_positive :
    ∀ t ∈ Set.Ioo 0 H,
      0 < MindFormal.Replay.eligibility G i j t ∧ 0 < G.p t o ∧ 0 < MindFormal.Replay.cueValue G ell o a t)
  (_hi :
    IntervalIntegrable
      (fun t ↦
        MindFormal.Replay.eligibility G i j t * MindFormal.Replay.cueRate G o a t *
          MindFormal.Replay.cueValue G ell o a t)
      ℙ 0 H),
  (∀ t ∈ Set.Ioo 0 H, MindFormal.Replay.cueRate G o a t = -G.p t o / G.data.τ a) ∧
    ∫ (t : ℝ) in 0..H,
        MindFormal.Replay.eligibility G i j t * MindFormal.Replay.cueRate G o a t *
          MindFormal.Replay.cueValue G ell o a t <
      0 :=
  @MindFormal.Replay.maintained_credit

/-- 19.35; ORDER L52. SA5's explicitly prescribed-presence, constant-cue-value, innovation-free
comparison with a completed nonzero nonnegative cue pulse has the exact displayed timing credit and
all three sign iff statements. P: prescribed C,dC,H,e,s,varpi,tau. E: positive H,e,s, continuity and
derivative/integrability, zero endpoint presence, nonnegativity and nonzero pulse. The equality and
signs are proved by integration by parts. This is exactly the clause's named corner; for a native
application SA5's changing-cue, endpoint and innovation terms must be paid, and a paired
intervention subtracts both arms plus rest/activity. No stationary or native sign claim is
substituted for this read-off. Named hypotheses: P C, dC, H, e, s, varpi, τ. E _hH, _hC, _hd, _hi,
_ends, _he, _hs, _nonnegative, _nonzero. U none. -/
theorem result_19_35_completed_pulse :
∀ (C dC : ℝ → ℝ) {H e s varpi τ : ℝ} (_hH : 0 < H) (_hC : ContinuousOn C (Set.Icc 0 H))
  (_hd : ∀ t ∈ Set.Ioo 0 H, HasDerivAt C (dC t) t) (_hi : IntervalIntegrable dC ℙ 0 H) (_ends : C 0 = 0 ∧ C H = 0)
  (_he : 0 < e) (_hs : 0 < s) (_nonnegative : ∀ t ∈ Set.Icc 0 H, 0 ≤ C t) (_nonzero : ∃ t ∈ Set.Icc 0 H, C t ≠ 0),
  have credit := ∫ (t : ℝ) in 0..H, e * Real.exp (-varpi * t) * (dC t - C t / τ) * s;
  credit = e * s * (varpi - 1 / τ) * ∫ (t : ℝ) in 0..H, Real.exp (-varpi * t) * C t ∧
    (0 < credit ↔ 1 / τ < varpi) ∧ (credit < 0 ↔ varpi < 1 / τ) ∧ (credit = 0 ↔ varpi = 1 / τ) :=
  @MindFormal.Replay.completed_pulse_full

end
end MindFormal


-- ORDER L53: appended below every earlier declaration.
namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal BigOperators
open ItoFiltration
universe l53_1 l53_2 l53_3 l53_4 l53_5 l53_6 l53_7 l53_8 l53_9 l53_10 l53_11 l53_12 l53_13 l53_14 l53_15 l53_16 l53_17 l53_18 l53_19 l53_20 l53_21 l53_22 l53_23 l53_24

-- type_of% preserves the exact complete proved signature, including every implicit binder.
/-- 19.33; ORDER L53. On any complete controlled received-record laws, every measurable binary classifier pays at least one
minus their total variation in its two errors. Equal laws force error sum at least one. P: arbitrary
measurable record space, both laws and decision event. E: probability laws and measurable event. This
mathematical bound needs no group construction and assumes no identification of a partner's native
record law; that substantive construction remains stopped in clause 1. Named binders by conjunct:
MindFormal.PartnerInformation.record_errors: P Y, instance MeasurableSpace Y, μ, ν, A. E instance
MeasureTheory.IsProbabilityMeasure μ, instance MeasureTheory.IsProbabilityMeasure ν, hA. U none. -/
@[clause "19.33" 3]
theorem result_19_33_record_errors :
type_of% (@MindFormal.PartnerInformation.record_errors) :=
  @MindFormal.PartnerInformation.record_errors

-- type_of% preserves the exact complete proved signature, including every implicit binder.
/-- 19.33; ORDER L53. The complete moving II contrast obeys its exact retention/forcing/noise kernel, acquires the signed
margin in either forcing direction with the full 2b innovation charge, and has the stated logarithmic
sufficient dose. The original stopped difference bracket gives the full exponential price, including
zero variation and correlations. I's complete target-gap probe gives the retained activity margin with
its exact 2b charge; full raw value, activity, clock, threshold and all-rival conditions derive the
original native probe record. P: original experiment and draw, all contents, training/probe times,
signed read, tolerances, forcing lower bounds and existing stopping time. E: source excitation, dose
feasibility, original noise envelopes/bracket cap, complete probe-coordinate/background bounds, actual
read calibration, released time, every earlier exclusion and absolute qualification. Every other part
continues; no acquired relation, score expansion, selected label or native success chance is assumed.
These are conditional certificates on the original experiment; constructing the universal interacting
partner preparation is clause 2's separate stop. Named binders by conjunct:
MindFormal.PartnerInformation.writer_native_probe: P N, n, T, Λ, instance Fintype T, instance Fintype Λ,
Ω, J, instance MeasurableSpace Ω, instance Fintype J, E, ω, H, k, R, χ, ell, i, p, m, cue, training,
star, trainingNoise, lower, absolute, d, bv, activityFloor, absoluteNoise. E training_nonnegative,
training_before, training_excitation, training_innovation, _domain, _released, _early, _affine, _output,
_hi, _ha, _excitation, _background, _noise, _margin, _floor, _absoluteExcitation, _absoluteInnovation,
_qualification. U none. MindFormal.PartnerInformation.writer_signed_bounds: P N, n, T, Λ, instance
Fintype T, instance Fintype Λ, Ω, J, instance MeasurableSpace Ω, instance Fintype J, E, ω, p, m, j, H,
star, allowance. E hH, noise. U none. MindFormal.PartnerInformation.sufficient_dose: P A, star, margin,
allowance. E hstar, feasible, dose. U none. MindFormal.PartnerInformation.writer_noise_price: P N, n, T,
Λ, instance Fintype T, instance Fintype Λ, Ω, J, instance MeasurableSpace Ω, instance Fintype J, E, p,
m, j, stop, H, b, Q. E hstop, hH, hQ, hb, hpos. U none. MindFormal.PartnerInformation.probe_activity: P
N, n, T, Λ, instance Fintype T, instance Fintype Λ, Ω, J, instance MeasurableSpace Ω, instance Fintype
J, E, ω, i, j, H, gap, allowance. E hH, target_gap, innovation. U none. -/
@[clause "19.33" 4]
theorem result_19_33_writer_certificate :
(type_of% (@MindFormal.PartnerInformation.writer_native_probe) ) ∧
(type_of% (@MindFormal.PartnerInformation.writer_signed_bounds) ) ∧
(type_of% (@MindFormal.PartnerInformation.sufficient_dose) ) ∧
(type_of% (@MindFormal.PartnerInformation.writer_noise_price) ) ∧
(type_of% (@MindFormal.PartnerInformation.probe_activity)) :=
  ⟨@MindFormal.PartnerInformation.writer_native_probe, @MindFormal.PartnerInformation.writer_signed_bounds, @MindFormal.PartnerInformation.sufficient_dose, @MindFormal.PartnerInformation.writer_noise_price, @MindFormal.PartnerInformation.probe_activity⟩

-- type_of% preserves the exact complete proved signature, including every implicit binder.
/-- 19.33; ORDER L53. For every declared continuation experiment, equality of the scalar and public context is sufficient
exactly when its full response kernel factors through that pair with the required measurable quotient
factor. The proof constructs the factor on the range from fiber equality and its measurable
representative read. P: arbitrary state, context, output and experiment spaces, scalar, context and
tested kernels. E: the measurable-factor condition is retained explicitly in the equivalence, as the
source requires; no extra hypothesis supplies the factor. Include next scalar/context distributions in
the tested family when an iterated scalar dynamics is requested. This neither infers sufficiency from
one trust probability nor asserts native acquisition of the scalar. Named binders by conjunct:
MindFormal.PartnerInformation.scalar_sufficiency: P S, C, O, D, instance MeasurableSpace S, instance
MeasurableSpace C, instance MeasurableSpace O, scalar, context, K. E none. U none. -/
@[clause "19.33" 5]
theorem result_19_33_scalar_factor :
type_of% (@MindFormal.PartnerInformation.scalar_sufficiency) :=
  @MindFormal.PartnerInformation.scalar_sufficiency

-- type_of% preserves the exact complete proved signature, including every implicit binder.
/-- 19.33; ORDER L53. In the finite-kind calibrated-probe corner, conditioning on kind derives the feature mixture. The
theorem derives the probability vector's simplex membership, constructs the orthogonally projected
inverse, proves its exact norm bound, constructs the nearest simplex estimate and proves error at most
epsilon divided by the positive least singular value. P: any finite kind set, actual conditional record
law, Euclidean kind coordinates, feature map, measurement operator and predeclared acquired
feature-prediction read. E: probability, measurable kind, integrability, per-kind mean calibration,
positive least singular value and feature-prediction error. Neither the mixture identity, inverse,
projection contraction nor posterior-error bound is supplied. This external recovery does not assert
that the mind computes the inverse or uses probabilities in choice. Named binders by conjunct:
MindFormal.PartnerInformation.calibrated_kind_recovery: P Ω, K, E, F, instance MeasurableSpace Ω,
instance Fintype K, instance MeasurableSpace K, instance MeasurableSingletonClass K, instance
NormedAddCommGroup E, instance InnerProductSpace ℝ E, instance FiniteDimensional ℝ E, instance
NormedAddCommGroup F, instance InnerProductSpace ℝ F, instance FiniteDimensional ℝ F, B, Q, s, μ, kind,
feature, yhat, ε. E hs, singular, instance MeasureTheory.IsProbabilityMeasure μ, measurable_kind,
integrable_feature, calibrated, prediction. U none. -/
@[clause "19.33" 6]
theorem result_19_33_kind_recovery :
type_of% (@MindFormal.PartnerInformation.calibrated_kind_recovery) :=
  @MindFormal.PartnerInformation.calibrated_kind_recovery

-- type_of% preserves the exact complete proved signature, including every implicit binder.
/-- 19.33; ORDER L53. A rank-deficient diagnostic matrix with a constant row gives two distinct strictly positive probability
vectors with exactly the same tested features, constructed by opposite small perturbations in its null
direction. Equal features nevertheless determine every continuation payoff in the row span. P: any
finite kind/feature families, matrix, row weights and probability vectors. E: constant-one row, rank
deficiency, and the source interior probability vector. The actual perturbation pair is proved; no
worked mind or unknown type law is constructed, and no complete-kind identification is asserted. Named
binders by conjunct: MindFormal.PartnerInformation.payoff_quotient: P K, R, instance Fintype K, instance
Fintype R, Q, constantRow, p. E constant, rank_deficient, positive, normalized. U none. -/
@[clause "19.33" 7]
theorem result_19_33_payoff_quotient :
type_of% (@MindFormal.PartnerInformation.payoff_quotient) :=
  @MindFormal.PartnerInformation.payoff_quotient

-- type_of% preserves the exact complete proved signature, including every implicit binder.
/-- 19.40; ORDER L53. Reward selects the response-minus-rival credit through their traced-presence difference. MM1.1 is exact
separately for every kind and horizon, with the complete actual residual and original value innovations;
its pointwise drift identity retains both continuing banks and all other parts. P: complete physical
history and response indices. E: nonnegative finite horizon. Every original own-noise StateExperiment
supplies this history; no payer-description variable changes the selector and no sign, acquisition or
native act is assumed. Named binders by conjunct: MindFormal.PayCredit.complete_credit: P N, n, T, Λ,
instance Fintype T, instance Fintype Λ, G, i, j, H. E hH. U none. -/
theorem result_19_40_trace_credit :
type_of% (@MindFormal.PayCredit.complete_credit) :=
  @MindFormal.PayCredit.complete_credit

-- type_of% preserves the exact complete proved signature, including every implicit binder.
/-- 19.40; ORDER L53. MM1.2 assembles the exact full affine-score contrast from reflected I and III, keeping entering
activity/value, complete concurrent targets, signed credit and the regulator-inclusive filtered activity
innovation plus projected value innovation. P: every original own-noise experiment, draw, signed read,
activity coefficient and competitors. E: nonnegative horizon. The complete target includes both II
writers, all values, attention and act returns; this equality imposes no coefficient hold or
independent/Gaussian-noise assumption. Named binders by conjunct: MindFormal.Replay.score_accounting: P
N, n, T, Λ, instance Fintype T, instance Fintype Λ, Ω, J, instance MeasurableSpace Ω, instance Fintype
J, E, ω, χ, ell, i, j, H. E hH. U none. -/
theorem result_19_40_activity_credit :
type_of% (@MindFormal.Replay.score_accounting) :=
  @MindFormal.Replay.score_accounting

-- type_of% preserves the exact complete proved signature, including every implicit binder.
/-- 19.40; ORDER L53. Either selected side of a payment contrast becomes the original native act when its complete signed
credit dominates its activity/entering-value opposition and projected innovation against every actual
output, with absolute qualification and all earlier exclusions paid. The full conclusion holds with at
least the raw enclosure event's probability, derived by event inclusion. P: every original own-noise
experiment, arbitrary finite output menu, selected side, signed read, probe time, raw
forcing/floor/error budgets and event. E: mass and the explicitly expanded raw conditions. No winner,
native event, final score certificate or conditional success chance is a premise. Scheduled release and
a later eligible crossing are both included; IV is part of the continuing history and any requested
focus race needs its own full conditions. Named binders by conjunct:
MindFormal.PayCredit.native_direction_event: P N, n, T, Λ, instance Fintype T, instance Fintype Λ, Ω, J,
instance MeasurableSpace Ω, instance Fintype J, E, H, k, R, χ, ell, i, lower, absolute, d, bv,
activityFloor, absoluteNoise, cap, ε. E mass, conditions. U none. -/
theorem result_19_40_native_directions :
type_of% (@MindFormal.PayCredit.native_direction_event) :=
  @MindFormal.PayCredit.native_direction_event

-- type_of% preserves the exact complete proved signature, including every implicit binder.
/-- 19.40; ORDER L53. Zero complete trace-weighted teaching contrast leaves only the difference innovation in each pair of
value banks. P: arbitrary complete physical history and two contents. E: nonnegative horizon and zero
component teaching product throughout it. No individual bank, other writer, attention process or act is
held fixed; zero drift is distinguished from zero noisy increment. Named binders by conjunct:
MindFormal.PayCredit.zero_credit: P N, n, T, Λ, instance Fintype T, instance Fintype Λ, G, i, j, H, a,
b. E hH, zero_contrast. U none. -/
theorem result_19_40_zero_contrast :
type_of% (@MindFormal.PayCredit.zero_credit) :=
  @MindFormal.PayCredit.zero_credit

-- type_of% preserves the exact complete proved signature, including every implicit binder.
/-- 19.40; ORDER L53. MM1.3's matched-state delivery improvement is exactly the product of traced-presence contrast and the
full signed cross-kind response increment. The concurrent activity drift increment is retained. MM1.4
subtracts both complete positive-branch pool shares and charges every changed transformed input in the
denominator. P: matched state, original drift primitives, old/new complete delivered inputs, focus and
signed read; pool/numerator changes in the second identity. E: both nonzero denominators for that
positive-branch identity. A clipped branch must use its actual positive part. No whole-history order is
inferred from a pointwise drift sign, and no monotone response to nominal money is imposed. Named
binders by conjunct: MindFormal.PayCredit.delivery_test: P N, n, T, Λ, instance Fintype T, instance
Fintype Λ, d, s, u₀, u₁, q, ell, i, j. E none. U none. MindFormal.PayCredit.full_pool_change: P P, dP,
Ja, Jd, dJa, dJd. E hP, hP'. U none. -/
theorem result_19_40_delivery_test :
(type_of% (@MindFormal.PayCredit.delivery_test) ) ∧
(type_of% (@MindFormal.PayCredit.full_pool_change)) :=
  ⟨@MindFormal.PayCredit.delivery_test, @MindFormal.PayCredit.full_pool_change⟩

-- type_of% preserves the exact complete proved signature, including every implicit binder.
/-- 19.24; ORDER L53. At the original computed qualified release, the next actual number lies in the full G7 interval around
G6's weighted shift, with score error chi times retained entering error plus complete-target convolution
plus 4b_x, and the signed endpoint bank error. A strict gap among actual outputs gives the unique
represented number; thin gaps retain the interval. The result has at least the specified complete raw
enclosure event's probability. P: every own-noise experiment, any finite numerical menu, acquired
calibration/profile, signed read, all error budgets and event. E: positive read/entering curvature,
nonnegative comparison curvature, complete target/entering/value/noise enclosures, integrability, actual
released domain and threshold clearance. Every part of the actual mind continues. The stronger algebraic
enclosure also covers all feasible nonnegative reference profiles; it does not construct a quadratic
sensory code, pool fit, Nagel scaling map or new reward rule. Named binders by conjunct:
MindFormal.NumericalCode.calibrated_response_event: P N, n, T, Λ, instance Fintype T, instance Fintype
Λ, Ω, J, instance MeasurableSpace Ω, instance Fintype J, E, H, k, number, nearest, ell, χ, a₀, b₀, old,
goal, common, dx, dv, bx, a, b, dT, cap, ε. E mass, conditions. U none. -/
theorem result_19_24_native_adjustment :
type_of% (@MindFormal.NumericalCode.calibrated_response_event) :=
  @MindFormal.NumericalCode.calibrated_response_event

-- type_of% preserves the exact complete proved signature, including every implicit binder.
/-- 19.24; ORDER L53. G6 in its declared quadratic-target/common endpoint-value comparison: integrate I, retain the complete
intercept, complete the square, derive the weight in [0,1), the weighted shift and contraction, positive
curvature and the exact nearest-coordinate score criterion. P: original rate/time and entering/target
calibration profiles, old/goal coordinates and common signed bank. E: positive rate, entering/read
curvatures, nonnegative time/target curvature and integrability. Comparison holds are confined to this
explicitly named corner; the actual moving mind uses the separate complete native enclosure theorem.
Named binders by conjunct: MindFormal.NumericalCode.quadratic_comparison: P ν, H, a₀, b₀, old, goal, χ,
common, a, b. E hν, hH, h₀, hχ, ha, hb, positive. U none. -/
theorem result_19_24_quadratic_shift :
type_of% (@MindFormal.NumericalCode.quadratic_comparison) :=
  @MindFormal.NumericalCode.quadratic_comparison

-- type_of% preserves the exact complete proved signature, including every implicit binder.
/-- 19.24; ORDER L53. G8 at a fixed opportunity and entering curvature with an equal-length rectangular display: the
convolution equals the stated retained curvature; delay differentiates the adjustment weight by nu gamma
(1-gamma)>0 and the center by that factor times goal-minus-old. Any later display has larger curvature
and weight. Disjoint G7 intervals give a strict finite contrast of actual selected coordinates, with
either target direction obtained by reversing the coordinate comparison. P: all timing/profile
parameters and two selected coordinates/bands. E: positive rate, duration, cue and entering curvature,
display inside the horizon and the exact named rectangular display. These holds belong to the timing
comparison; gain/value/returned-input changes must still meet the complete native enclosures. No
universal delay-learning sign or absolute-number claim is inferred for an uncalibrated relative-factor
code. Named binders by conjunct: MindFormal.NumericalCode.timing_comparison: P ν, H, h, cue, q₀, d, old,
goal, b. E hν, hh, hc, h₀, hd, hwindow, display. U none. -/
theorem result_19_24_feedback_timing :
type_of% (@MindFormal.NumericalCode.timing_comparison) :=
  @MindFormal.NumericalCode.timing_comparison

-- type_of% preserves the exact complete proved signature, including every implicit binder.
/-- 19.25; ORDER L53. The already represented nonprimary receipt cue acquires G10's exact component bank from the learner's
own primary delivery in the identity-response held-presence comparison, retaining every entering bank
and companion. From zero, a positive own delivered component and positive cue presence give a strictly
positive component. On every original own-noise experiment, the existing complete reflected native tube
encloses this preparation from its beginning, pays every mode/return/event-time discrepancy, initial and
comparison defect, and stopped coordinate difference bracket, and derives a positive signed native cue
bank with the full union-bound price. P: original experiment, complete comparison/reference primitives,
signed read, cue and error budgets. E: the source's full reference/corridor, adaptation, integrability,
bracket, held comparison, primary delivery, nonprimary cue and computed signed G10 margin conditions. No
acquired native bank or preparation certificate is supplied; the actual gain, banks, attention and acts
keep moving. This does not build a curriculum or promise that every preparation realizes the comparison.
Named binders by conjunct: MindFormal.ReceiptCue.acquired_receipt: P Ω, instance MeasurableSpace Ω, N,
n, T, Λ, J, instance Fintype T, instance Fintype Λ, instance Fintype J, E, H, y, g, v, defect, f,
clearance, b, Q, L, entering, mode, comparison, epsilon, cap, C, F, K, ell, o. E hH, hadapt, hg, hL, he,
hm, hc, hQ, hb, hpos, hcapm, hcap, budget, href, hrefdriver, hdefect, hstart, hmodes, hmode, hlip,
hclose, identity_response, nonprimary, held, held_rate, pattern, delivery, reference, margin. U none.
MindFormal.ReceiptCue.zero_bank_positive: P N, n, T, Λ, J, instance Fintype Λ, I, C, F, K, H, o, b, a. E
hH, hF, hK, hη, hτ, zero. U none. -/
@[clause "19.25" 1 3]
theorem result_19_25_acquired_receipt :
(type_of% (@MindFormal.ReceiptCue.acquired_receipt) ) ∧
(type_of% (@MindFormal.ReceiptCue.zero_bank_positive)) :=
  ⟨@MindFormal.ReceiptCue.acquired_receipt, @MindFormal.ReceiptCue.zero_bank_positive⟩

-- type_of% preserves the exact complete proved signature, including every implicit binder.
/-- 19.25; ORDER L53. G12 transfers the continuing learned receipt cue to the actual original native passing record. It
derives the h*c*f*s minus full background and projected-noise bound against every actual rival, with
arbitrary affine activity coefficient, absolute qualification, release or later crossing and every
earlier exclusion. All other horizons, outside-window credit, primary reward/cost, entering values and
actual activity remain in the background. Identity response splits G11, and a nonprimary cue adds no
primary delivery channel. Event inclusion derives pass probability at least one minus the specified full
raw-event allowance. P: original own-noise experiment, cue/action/horizon and signed read, windows,
forcing/read-error budgets and event. E: the expanded full source
growth/presence/value/background/noise, clock/race and qualification conditions and raw event mass.
Positive acquired cue value alone is not substituted for these conditions, and no native pass, score
certificate or conditional success probability is assumed. Named binders by conjunct:
MindFormal.ReceiptCue.native_passing_event: P N, n, T, Λ, instance Fintype T, instance Fintype Λ, Ω, J,
instance MeasurableSpace Ω, instance Fintype J, E, H, k, R, χ, ell, i, o, a, u, v, c, f, s, d, bv,
absolute, activityFloor, absoluteNoise, cap, ε. E mass, conditions. U none. -/
@[clause "19.25" 2 5]
theorem result_19_25_native_passing :
type_of% (@MindFormal.ReceiptCue.native_passing_event) :=
  @MindFormal.ReceiptCue.native_passing_event

-- type_of% preserves the exact complete proved signature, including every implicit binder.
/-- 19.25; ORDER L53. G11 is the exact signed secondary-credit identity on the complete original own-noise history, with every
horizon/kind, all noncue forecast terms, ordinary primary reward/cost and projected value innovation.
The receipt bank continues learning. Updating a nonprimary cue cannot create an extra primary reward
channel in the same original instance. P: experiment, draw, signed read and cue/action indices. E:
identity response, nonnegative horizon and finite/stopped integrability. This within-history
decomposition supplies no paired intervention effect without paying both rest, activity, innovation and
clock differences. Named binders by conjunct: MindFormal.replay_secondary_credit: P Ω, instance
MeasurableSpace Ω, N, n, T, Λ, J, instance Fintype T, instance Fintype Λ, instance Fintype J, E, ω, ell,
i, j, o, H. E identity_response, hH, hcue, hrest. U none. -/
@[clause "19.25" 4]
theorem result_19_25_secondary_credit :
type_of% (@MindFormal.replay_secondary_credit) :=
  @MindFormal.replay_secondary_credit

end
end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal BigOperators ENNReal
universe u_1 u_2 u_3 u_4 u_5

local instance l54GroundProbability {Ω : Type u_1} [MeasurableSpace Ω] {N n : ℕ}
    {T : Type u_2} {Λ : Type u_3} {J : Type u_4} [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) : IsProbabilityMeasure E.ground.μ := E.ground.probability

set_option maxHeartbeats 3000000 in
-- Elaboration includes the original complete dependent native prefix.
/-- 21.19, clause 1: Every calibrated credulous sender executes its shaded candidate after the full
support/return and original native prefix margins. The discrete loss difference and all competing
messages are retained.
P: Ω, _inst, N, n, T, Λ, J, _inst_1, _inst_2, _inst_3, Cases, E, H, y, g, v, defect, f, clearance,
b, Q, L, entering, mode, comparison, epsilon, cap, K, guardMod, scoreMod, lo, hi, winner, support,
utility, offset, chi, valueError, message, state, bias, exponent.
E: _hH, _hadapt, hg, _hL, _he, _hm, _hc, _hQ, _hb, _hpos, _hcapm, _hcap, _budget, _href,
_hrefdriver, _hdefect, _hstart, _hmodes, _hmode, _hlip, _hclose, hyphys, _hgm, _hsm, _guardLip,
_scoreLip, _htimes, _hreleases, _before, _qualifies, _windowGuard, _calibration, _advantage,
_credulous, _shade. U: none. -/
theorem result_21_19_shaded_reply :
∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2} {Λ : Type u_3} {J : Type u_4}
  [_inst_1 : Fintype T]
  [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] (Cases : Type u_5) (E : (caseArg : Cases) →
    StateExperiment Ω N n T Λ J)
  {H : (caseArg : Cases) → NNReal} (_hH : ∀ (caseArg : Cases), H caseArg ≤ (E caseArg).horizon)
  (y : (caseArg : Cases) → (a : Ω) → C(NNReal, MindState (Fin N) n T Λ))
  (_hadapt : ∀ (caseArg : Cases), MeasureTheory.StronglyAdapted (E caseArg).ground.filtration fun t
    z => (y caseArg z) t)
  (g : (caseArg : Cases) → (a : Ω) → (a : ℝ) → MindState (Fin N) n T Λ)
  (hg : ∀ (caseArg : Cases) (z : Ω), IntervalIntegrable (g caseArg z) MeasureTheory.volume 0 ↑(H
    caseArg))
  (v defect : (caseArg : Cases) → (a : Ω) → C(↑(HorizonTime ↑(H caseArg)), MindState (Fin N) n T Λ))
  (f :
    (caseArg : Cases) →
      (a : CoordinateIndex (Fin N) n T Λ) →
        (a : J) →
          ↥(MeasureTheory.Lp ℝ 2
              (ItoFiltration.predMeasure (E caseArg).ground.filtration (E caseArg).ground.μ (E
                caseArg).horizon)))
  (clearance : (caseArg : Cases) → NNReal) (b Q : (caseArg : Cases) → (a : CoordinateIndex (Fin N) n
    T Λ) → ℝ)
  {L entering mode comparison epsilon : (caseArg : Cases) → ℝ} (_hL : ∀ (caseArg : Cases), 0 ≤ L
    caseArg)
  (_he : ∀ (caseArg : Cases), 0 ≤ entering caseArg) (_hm : ∀ (caseArg : Cases), 0 ≤ mode caseArg)
  (_hc : ∀ (caseArg : Cases), 0 ≤ comparison caseArg)
  (_hQ : ∀ (caseArg : Cases) (c : CoordinateIndex (Fin N) n T Λ), 0 ≤ Q caseArg c)
  (_hb : ∀ (caseArg : Cases) (c : CoordinateIndex (Fin N) n T Λ), 0 ≤ b caseArg c)
  (_hpos : ∀ (caseArg : Cases) (c : CoordinateIndex (Fin N) n T Λ) (_a : Q caseArg c ≠ 0), 0 < b
    caseArg c)
  (cap : (caseArg : Cases) → Set Ω) (_hcapm : ∀ (caseArg : Cases), MeasurableSet (cap caseArg))
  (_hcap : ∀ (caseArg : Cases), 1 - epsilon caseArg ≤ (E caseArg).ground.μ.real (cap caseArg))
  (_budget :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (c : CoordinateIndex (Fin N) n T Λ),
      Transactions.comparisonBracket (E caseArg) (Transactions.coordinateRead c) (f caseArg c)
          (Transactions.comparisonExit (E caseArg) (y caseArg) (clearance caseArg)) (H caseArg) z ≤
        ENNReal.ofReal (Q caseArg c))
  (_href :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg),
      reflectedForcing (NNReal.coe_nonneg (H caseArg)) mindFloor (g caseArg z) (hg caseArg z) ((y
        caseArg z) 0)
          (v caseArg z) =
        Transactions.referenceRestriction (H caseArg) (y caseArg z))
  (_hrefdriver :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg)))
      (c : CoordinateIndex (Fin N) n T Λ),
      (v caseArg z) t c =
        ItoFiltration.itoVecCont (E caseArg).ground.brownian (E caseArg).horizon (f caseArg c) ⟨↑t,
          t.property.left⟩ z +
          (defect caseArg z) t c)
  (_hdefect :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg))),
      ‖(defect caseArg z) t‖ ≤ comparison caseArg)
  (_hstart :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg),
      ‖↑((E caseArg).supportHistory z).start - (y caseArg z) 0‖ ≤ entering caseArg)
  (_hmodes :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg),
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
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg))),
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
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg))) (x :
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
    ∀ (caseArg : Cases),
      Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode
        caseArg)
          (comparison caseArg) <
        ↑(clearance caseArg))
  (hyphys : ∀ (caseArg : Cases) (z : Ω) (t : NNReal), PhysicalMindState ((y caseArg z) t))
  (K : (caseArg : Cases) → ℕ) (guardMod scoreMod : (caseArg : Cases)
    → (a : Fin N) → ℝ)
  (_hgm : ∀ (caseArg : Cases) (j : Fin N), 0 ≤ guardMod caseArg j)
  (_hsm : ∀ (caseArg : Cases) (j : Fin N), 0 ≤ scoreMod caseArg j)
  (_guardLip :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin N),
      |(((E caseArg).supportHistory z).reads.guards false) x j -
            (((E caseArg).supportHistory z).reads.guards false)
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
        guardMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (_scoreLip :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin N),
      |(((E caseArg).supportHistory z).reads.scores false) x j -
            (((E caseArg).supportHistory z).reads.scores false)
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
        scoreMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (lo hi : (caseArg : Cases) → (a : Ω) → (a : ℕ) → ℝ) (winner : (caseArg : Cases) → (a : Ω) → (a :
    ℕ) → Fin N)
  (_htimes :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      0 ≤ lo caseArg z k ∧ lo caseArg z k ≤ hi caseArg z k ∧ hi caseArg z k ≤ ↑(H caseArg))
  (_hreleases :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      Transactions.windowRelease (hi caseArg z) (((E caseArg).supportHistory z).pause false) k
        ≤ hi caseArg z k)
  (_before :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg) (t : ℝ)
      (_a :
        t ∈
          Set.Ico (Transactions.windowRelease (lo caseArg z) (((E caseArg).supportHistory z).pause
            false) k)
            (lo caseArg z k))
      (j : Fin N),
      (((E caseArg).supportHistory z).reads.guards false) ⟨(y caseArg z) t.toNNReal, hyphys
        caseArg z t.toNNReal⟩
            j +
          guardMod caseArg j *
            Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
              (mode caseArg)
              (comparison caseArg) <
        0)
  (_qualifies :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      guardMod caseArg (winner caseArg z k) *
          Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
            (mode caseArg)
            (comparison caseArg) ≤
        (((E caseArg).supportHistory z).reads.guards false)
          ⟨(y caseArg z) (hi caseArg z k).toNNReal, hyphys caseArg z (hi caseArg z k).toNNReal⟩
            (winner caseArg z k))
  (_windowGuard :
    ∀ q z (_hz : z ∈ cap q) k (_hk : k ≤ K q) t
      (_ht : t ∈ Set.Icc (lo q z k) (hi q z k)),
      guardMod q (winner q z k) *
        Transactions.transactionError (H q) (L q) (entering q) ‖b q‖ (mode q) (comparison q) ≤
      (((E q).supportHistory z).reads.guards false)
        ⟨(y q z) t.toNNReal, hyphys q z t.toNNReal⟩ (winner q z k))
  (support : Cases → Ω → ℝ → Fin N → ℝ)
  (utility : Cases → Ω → ℕ → Fin N → ℝ)
  (offset : Cases → Ω → ℝ → ℝ) (chi valueError : Cases → ℝ)
  (_calibration : ∀ q z (_hz : z ∈ cap q) k (_hk : k ≤ K q) t
      (_ht : t ∈ Set.Icc (lo q z k) (hi q z k)) j,
      |(((E q).supportHistory z).reads.scores false)
        ⟨(y q z) t.toNNReal, hyphys q z t.toNNReal⟩ j -
        (support q z t j + chi q * utility q z k j + offset q z t)| ≤ valueError q)
  (_advantage : ∀ q z (_hz : z ∈ cap q) k (_hk : k ≤ K q) t
      (_ht : t ∈ Set.Icc (lo q z k) (hi q z k)) j (_hj : j ≠ winner q z k),
      support q z t j - support q z t (winner q z k) + 2*valueError q +
        (scoreMod q j + scoreMod q (winner q z k)) *
          Transactions.transactionError (H q) (L q) (entering q) ‖b q‖ (mode q) (comparison q) <
      chi q * (utility q z k (winner q z k) - utility q z k j))
  (message : Fin N → ℝ) (state bias exponent : Cases → Ω → ℕ → ℝ)
  (_credulous : ∀ q z k a, utility q z k a =
    - |message a - state q z k - bias q z k| ^ exponent q z k)
  (_shade : ∀ q z, message (winner q z (K q)) ≠ state q z (K q)),
  ∀ q,
    (∀ z k a, utility q z k (winner q z k) - utility q z k a =
      |message a - state q z k - bias q z k| ^ exponent q z k -
      |message (winner q z k) - state q z k - bias q z k| ^ exponent q z k) ∧
    1 - min 1 (epsilon q + ∑ j, Transactions.bracketPrice (b q j) (Q q j)) ≤
      (E q).ground.μ.real {z | ∃ a, ((E q).supportRecord (H q) false (K q) z).2 = Sum.inl a ∧
        message a ≠ state q z (K q)} :=
  @MindFormal.MessageApplications.shaded_reply

set_option maxHeartbeats 3000000 in
-- Elaboration includes the original complete dependent native prefix.
/-- 21.19, clause 2: Every finite sequence of represented reply scores has its computed pure best
replies executed under the complete conditional affine and native prefix margins. The arbitrary
case index includes state, represented preceding rule and depth; exact ties retain the specified
priority and require their own implementation margin.
P: Ω, _inst, N, n, T, Λ, J, _inst_1, _inst_2, _inst_3, Cases, E, H, y, g, v, defect, f, clearance,
b, Q, L, entering, mode, comparison, epsilon, cap, K, guardMod, scoreMod, lo, hi, utility,
support, offset, chi, valueError.
E: _hH, _hadapt, hg, _hL, _he, _hm, _hc, _hQ, _hb, _hpos, _hcapm, _hcap, _budget, _href,
_hrefdriver, _hdefect, _hstart, _hmodes, _hmode, _hlip, _hclose, hyphys, _hgm, _hsm, _guardLip,
_scoreLip, _nonempty, _htimes, _hreleases, _before, _qualifies, _windowGuard, _calibration,
_advantage. U: none. -/
theorem result_21_19_successive_replies :
∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2} {Λ : Type u_3} {J : Type u_4}
  [_inst_1 : Fintype T]
  [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] (Cases : Type u_5) (E : (caseArg : Cases) →
    StateExperiment Ω N n T Λ J)
  {H : (caseArg : Cases) → NNReal} (_hH : ∀ (caseArg : Cases), H caseArg ≤ (E caseArg).horizon)
  (y : (caseArg : Cases) → (a : Ω) → C(NNReal, MindState (Fin N) n T Λ))
  (_hadapt : ∀ (caseArg : Cases), MeasureTheory.StronglyAdapted (E caseArg).ground.filtration fun t
    z => (y caseArg z) t)
  (g : (caseArg : Cases) → (a : Ω) → (a : ℝ) → MindState (Fin N) n T Λ)
  (hg : ∀ (caseArg : Cases) (z : Ω), IntervalIntegrable (g caseArg z) MeasureTheory.volume 0 ↑(H
    caseArg))
  (v defect : (caseArg : Cases) → (a : Ω) → C(↑(HorizonTime ↑(H caseArg)), MindState (Fin N) n T Λ))
  (f :
    (caseArg : Cases) →
      (a : CoordinateIndex (Fin N) n T Λ) →
        (a : J) →
          ↥(MeasureTheory.Lp ℝ 2
              (ItoFiltration.predMeasure (E caseArg).ground.filtration (E caseArg).ground.μ (E
                caseArg).horizon)))
  (clearance : (caseArg : Cases) → NNReal) (b Q : (caseArg : Cases) → (a : CoordinateIndex (Fin N) n
    T Λ) → ℝ)
  {L entering mode comparison epsilon : (caseArg : Cases) → ℝ} (_hL : ∀ (caseArg : Cases), 0 ≤ L
    caseArg)
  (_he : ∀ (caseArg : Cases), 0 ≤ entering caseArg) (_hm : ∀ (caseArg : Cases), 0 ≤ mode caseArg)
  (_hc : ∀ (caseArg : Cases), 0 ≤ comparison caseArg)
  (_hQ : ∀ (caseArg : Cases) (c : CoordinateIndex (Fin N) n T Λ), 0 ≤ Q caseArg c)
  (_hb : ∀ (caseArg : Cases) (c : CoordinateIndex (Fin N) n T Λ), 0 ≤ b caseArg c)
  (_hpos : ∀ (caseArg : Cases) (c : CoordinateIndex (Fin N) n T Λ) (_a : Q caseArg c ≠ 0), 0 < b
    caseArg c)
  (cap : (caseArg : Cases) → Set Ω) (_hcapm : ∀ (caseArg : Cases), MeasurableSet (cap caseArg))
  (_hcap : ∀ (caseArg : Cases), 1 - epsilon caseArg ≤ (E caseArg).ground.μ.real (cap caseArg))
  (_budget :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (c : CoordinateIndex (Fin N) n T Λ),
      Transactions.comparisonBracket (E caseArg) (Transactions.coordinateRead c) (f caseArg c)
          (Transactions.comparisonExit (E caseArg) (y caseArg) (clearance caseArg)) (H caseArg) z ≤
        ENNReal.ofReal (Q caseArg c))
  (_href :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg),
      reflectedForcing (NNReal.coe_nonneg (H caseArg)) mindFloor (g caseArg z) (hg caseArg z) ((y
        caseArg z) 0)
          (v caseArg z) =
        Transactions.referenceRestriction (H caseArg) (y caseArg z))
  (_hrefdriver :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg)))
      (c : CoordinateIndex (Fin N) n T Λ),
      (v caseArg z) t c =
        ItoFiltration.itoVecCont (E caseArg).ground.brownian (E caseArg).horizon (f caseArg c) ⟨↑t,
          t.property.left⟩ z +
          (defect caseArg z) t c)
  (_hdefect :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg))),
      ‖(defect caseArg z) t‖ ≤ comparison caseArg)
  (_hstart :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg),
      ‖↑((E caseArg).supportHistory z).start - (y caseArg z) 0‖ ≤ entering caseArg)
  (_hmodes :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg),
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
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg))),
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
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg))) (x :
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
    ∀ (caseArg : Cases),
      Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode
        caseArg)
          (comparison caseArg) <
        ↑(clearance caseArg))
  (hyphys : ∀ (caseArg : Cases) (z : Ω) (t : NNReal), PhysicalMindState ((y caseArg z) t))
  (K : (caseArg : Cases) → ℕ) (guardMod scoreMod : (caseArg : Cases)
    → (a : Fin N) → ℝ)
  (_hgm : ∀ (caseArg : Cases) (j : Fin N), 0 ≤ guardMod caseArg j)
  (_hsm : ∀ (caseArg : Cases) (j : Fin N), 0 ≤ scoreMod caseArg j)
  (_guardLip :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin N),
      |(((E caseArg).supportHistory z).reads.guards false) x j -
            (((E caseArg).supportHistory z).reads.guards false)
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
        guardMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (_scoreLip :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin N),
      |(((E caseArg).supportHistory z).reads.scores false) x j -
            (((E caseArg).supportHistory z).reads.scores false)
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
        scoreMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (lo hi : (caseArg : Cases) → (a : Ω) → (a : ℕ) → ℝ) (utility : Cases → Ω → ℕ → Fin N → ℝ)
  [_nonempty : Nonempty (Fin N)]
  (_htimes :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      0 ≤ lo caseArg z k ∧ lo caseArg z k ≤ hi caseArg z k ∧ hi caseArg z k ≤ ↑(H caseArg))
  (_hreleases :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      Transactions.windowRelease (hi caseArg z) (((E caseArg).supportHistory z).pause false) k
        ≤ hi caseArg z k)
  (_before :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg) (t : ℝ)
      (_a :
        t ∈
          Set.Ico (Transactions.windowRelease (lo caseArg z) (((E caseArg).supportHistory z).pause
            false) k)
            (lo caseArg z k))
      (j : Fin N),
      (((E caseArg).supportHistory z).reads.guards false) ⟨(y caseArg z) t.toNNReal, hyphys
        caseArg z t.toNNReal⟩
            j +
          guardMod caseArg j *
            Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
              (mode caseArg)
              (comparison caseArg) <
        0)
  (_qualifies :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      guardMod caseArg ((fun q z k ↦ Quantal.winner (utility q z k)) caseArg z k) *
          Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
            (mode caseArg)
            (comparison caseArg) ≤
        (((E caseArg).supportHistory z).reads.guards false)
          ⟨(y caseArg z) (hi caseArg z k).toNNReal, hyphys caseArg z (hi caseArg z k).toNNReal⟩
            ((fun q z k ↦ Quantal.winner (utility q z k)) caseArg z k))
  (_windowGuard :
    ∀ q z (_hz : z ∈ cap q) k (_hk : k ≤ K q) t
      (_ht : t ∈ Set.Icc (lo q z k) (hi q z k)),
      guardMod q ((fun q z k ↦ Quantal.winner (utility q z k)) q z k) *
        Transactions.transactionError (H q) (L q) (entering q) ‖b q‖ (mode q) (comparison q) ≤
      (((E q).supportHistory z).reads.guards false)
        ⟨(y q z) t.toNNReal, hyphys q z t.toNNReal⟩ ((fun q z k ↦ Quantal.winner (utility q z k)) q z k))
  (support : Cases → Ω → ℝ → Fin N → ℝ)
  (offset : Cases → Ω → ℝ → ℝ) (chi valueError : Cases → ℝ)
  (_calibration : ∀ q z (_hz : z ∈ cap q) k (_hk : k ≤ K q) t
      (_ht : t ∈ Set.Icc (lo q z k) (hi q z k)) j,
      |(((E q).supportHistory z).reads.scores false)
        ⟨(y q z) t.toNNReal, hyphys q z t.toNNReal⟩ j -
        (support q z t j + chi q * utility q z k j + offset q z t)| ≤ valueError q)
  (_advantage : ∀ q z (_hz : z ∈ cap q) k (_hk : k ≤ K q) t
      (_ht : t ∈ Set.Icc (lo q z k) (hi q z k)) j (_hj : j ≠ (fun q z k ↦ Quantal.winner (utility q z k)) q z k),
      support q z t j - support q z t ((fun q z k ↦ Quantal.winner (utility q z k)) q z k) + 2*valueError q +
        (scoreMod q j + scoreMod q ((fun q z k ↦ Quantal.winner (utility q z k)) q z k)) *
          Transactions.transactionError (H q) (L q) (entering q) ‖b q‖ (mode q) (comparison q) <
      chi q * (utility q z k ((fun q z k ↦ Quantal.winner (utility q z k)) q z k) - utility q z k j))
,
  ∀ q, ∃ good, MeasurableSet good ∧ good ⊆ cap q ∧
    1 - min 1 (epsilon q + ∑ j, Transactions.bracketPrice (b q j) (Q q j)) ≤
      (E q).ground.μ.real good ∧
    ∀ z ∈ good, ∀ k, k ≤ K q →
      (∃ t ∈ Set.Icc (lo q z k) (hi q z k),
        (E q).supportRecord (H q) false k z = (t, Sum.inl ((fun q z k ↦ Quantal.winner (utility q z k)) q z k))) ∧
      FiniteDecision.BestReply (fun a ↦ if a = (fun q z k ↦ Quantal.winner (utility q z k)) q z k then 1 else 0) (utility q z k) :=
  @MindFormal.MessageApplications.finite_reply_tables

set_option maxHeartbeats 3000000 in
-- Elaboration includes the original complete dependent native prefix.
/-- 21.19, clause 3: The separately calibrated independent common-scale Gumbel score law gives finite
logit probabilities and the exact epsilon_run + J(J-1)/2 times epsilon_O/s native total variation
allowance, including silence and other records. Independence is used before any native good-event
conditioning.
P: Ω, _inst, N, n, T, Λ, J, _inst_1, _inst_2, _inst_3, Cases, E, H, y, g, v, defect, f, clearance,
b, Q, L, entering, mode, comparison, epsilon, cap, c, K, guardMod, scoreMod, lo, hi, baseScore,
errors, prior, scale, scoreError, prefixScore, offset, valueError.
E: _hH, _hadapt, hg, _hL, _he, _hm, _hc, _hQ, _hb, _hpos, _hcapm, _hcap, _budget, _href,
_hrefdriver, _hdefect, _hstart, _hmodes, _hmode, _hlip, _hclose, hyphys, _hgm, _hsm, _guardLip,
_scoreLip, _nonempty, _scale, _scoreError, _errorMeas, _errorLaw, _htimes, _hreleases, _before,
_qualifies, _windowGuard, _calibration, _prefixMargin, _scoreBudget. U: none. -/
theorem result_21_19_gumbel_native :
∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2} {Λ : Type u_3} {J : Type u_4}
  [_inst_1 : Fintype T]
  [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] (Cases : Type u_5) (E : (caseArg : Cases) →
    StateExperiment Ω N n T Λ J)
  {H : (caseArg : Cases) → NNReal} (_hH : ∀ (caseArg : Cases), H caseArg ≤ (E caseArg).horizon)
  (y : (caseArg : Cases) → (a : Ω) → C(NNReal, MindState (Fin N) n T Λ))
  (_hadapt : ∀ (caseArg : Cases), MeasureTheory.StronglyAdapted (E caseArg).ground.filtration fun t
    z => (y caseArg z) t)
  (g : (caseArg : Cases) → (a : Ω) → (a : ℝ) → MindState (Fin N) n T Λ)
  (hg : ∀ (caseArg : Cases) (z : Ω), IntervalIntegrable (g caseArg z) MeasureTheory.volume 0 ↑(H
    caseArg))
  (v defect : (caseArg : Cases) → (a : Ω) → C(↑(HorizonTime ↑(H caseArg)), MindState (Fin N) n T Λ))
  (f :
    (caseArg : Cases) →
      (a : CoordinateIndex (Fin N) n T Λ) →
        (a : J) →
          ↥(MeasureTheory.Lp ℝ 2
              (ItoFiltration.predMeasure (E caseArg).ground.filtration (E caseArg).ground.μ (E
                caseArg).horizon)))
  (clearance : (caseArg : Cases) → NNReal) (b Q : (caseArg : Cases) → (a : CoordinateIndex (Fin N) n
    T Λ) → ℝ)
  {L entering mode comparison epsilon : (caseArg : Cases) → ℝ} (_hL : ∀ (caseArg : Cases), 0 ≤ L
    caseArg)
  (_he : ∀ (caseArg : Cases), 0 ≤ entering caseArg) (_hm : ∀ (caseArg : Cases), 0 ≤ mode caseArg)
  (_hc : ∀ (caseArg : Cases), 0 ≤ comparison caseArg)
  (_hQ : ∀ (caseArg : Cases) (c : CoordinateIndex (Fin N) n T Λ), 0 ≤ Q caseArg c)
  (_hb : ∀ (caseArg : Cases) (c : CoordinateIndex (Fin N) n T Λ), 0 ≤ b caseArg c)
  (_hpos : ∀ (caseArg : Cases) (c : CoordinateIndex (Fin N) n T Λ) (_a : Q caseArg c ≠ 0), 0 < b
    caseArg c)
  (cap : (caseArg : Cases) → Set Ω) (_hcapm : ∀ (caseArg : Cases), MeasurableSet (cap caseArg))
  (_hcap : ∀ (caseArg : Cases), 1 - epsilon caseArg ≤ (E caseArg).ground.μ.real (cap caseArg))
  (_budget :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (c : CoordinateIndex (Fin N) n T Λ),
      Transactions.comparisonBracket (E caseArg) (Transactions.coordinateRead c) (f caseArg c)
          (Transactions.comparisonExit (E caseArg) (y caseArg) (clearance caseArg)) (H caseArg) z ≤
        ENNReal.ofReal (Q caseArg c))
  (_href :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg),
      reflectedForcing (NNReal.coe_nonneg (H caseArg)) mindFloor (g caseArg z) (hg caseArg z) ((y
        caseArg z) 0)
          (v caseArg z) =
        Transactions.referenceRestriction (H caseArg) (y caseArg z))
  (_hrefdriver :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg)))
      (c : CoordinateIndex (Fin N) n T Λ),
      (v caseArg z) t c =
        ItoFiltration.itoVecCont (E caseArg).ground.brownian (E caseArg).horizon (f caseArg c) ⟨↑t,
          t.property.left⟩ z +
          (defect caseArg z) t c)
  (_hdefect :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg))),
      ‖(defect caseArg z) t‖ ≤ comparison caseArg)
  (_hstart :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg),
      ‖↑((E caseArg).supportHistory z).start - (y caseArg z) 0‖ ≤ entering caseArg)
  (_hmodes :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg),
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
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg))),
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
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg))) (x :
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
    ∀ (caseArg : Cases),
      Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode
        caseArg)
          (comparison caseArg) <
        ↑(clearance caseArg))
  (hyphys : ∀ (caseArg : Cases) (z : Ω) (t : NNReal), PhysicalMindState ((y caseArg z) t))
  (c : (caseArg : Cases) → Bool) (K : (caseArg : Cases) → ℕ) (guardMod scoreMod : (caseArg : Cases)
    → (a : Fin N) → ℝ)
  (_hgm : ∀ (caseArg : Cases) (j : Fin N), 0 ≤ guardMod caseArg j)
  (_hsm : ∀ (caseArg : Cases) (j : Fin N), 0 ≤ scoreMod caseArg j)
  (_guardLip :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin N),
      |(((E caseArg).supportHistory z).reads.guards (c caseArg)) x j -
            (((E caseArg).supportHistory z).reads.guards (c caseArg))
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
        guardMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (_scoreLip :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin N),
      |(((E caseArg).supportHistory z).reads.scores (c caseArg)) x j -
            (((E caseArg).supportHistory z).reads.scores (c caseArg))
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
        scoreMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (lo hi : (caseArg : Cases) → (a : Ω) → (a : ℕ) → ℝ) (baseScore : Cases → Fin N → ℝ) (errors : Cases → Ω → Fin N → ℝ)
  (prior : Cases → Ω → ℕ → Fin N) [_nonempty : Nonempty (Fin N)]
  (scale scoreError : Cases → ℝ) (_scale : ∀ q, 0 < scale q)
  (_scoreError : ∀ q, 0 ≤ scoreError q)
  (_errorMeas : ∀ q, Measurable (errors q))
  (_errorLaw : ∀ q, (E q).ground.μ.map (errors q) =
    Measure.pi (fun _ : Fin N ↦ GumbelComparison.gumbel (scale q)))
  (_htimes :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      0 ≤ lo caseArg z k ∧ lo caseArg z k ≤ hi caseArg z k ∧ hi caseArg z k ≤ ↑(H caseArg))
  (_hreleases :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      Transactions.windowRelease (hi caseArg z) (((E caseArg).supportHistory z).pause (c caseArg)) k
        ≤ hi caseArg z k)
  (_before :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg) (t : ℝ)
      (_a :
        t ∈
          Set.Ico (Transactions.windowRelease (lo caseArg z) (((E caseArg).supportHistory z).pause
            (c caseArg)) k)
            (lo caseArg z k))
      (j : Fin N),
      (((E caseArg).supportHistory z).reads.guards (c caseArg)) ⟨(y caseArg z) t.toNNReal, hyphys
        caseArg z t.toNNReal⟩
            j +
          guardMod caseArg j *
            Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
              (mode caseArg)
              (comparison caseArg) <
        0)
  (_qualifies :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      guardMod caseArg ((fun q z k ↦ if k = K q then Quantal.winner (fun a ↦ baseScore q a+errors q z a) else prior q z k) caseArg z k) *
          Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
            (mode caseArg)
            (comparison caseArg) ≤
        (((E caseArg).supportHistory z).reads.guards (c caseArg))
          ⟨(y caseArg z) (hi caseArg z k).toNNReal, hyphys caseArg z (hi caseArg z k).toNNReal⟩
            ((fun q z k ↦ if k = K q then Quantal.winner (fun a ↦ baseScore q a+errors q z a) else prior q z k) caseArg z k))
  (_windowGuard :
    ∀ q z (_hz : z ∈ cap q) k (_hk : k ≤ K q) t
      (_ht : t ∈ Set.Icc (lo q z k) (hi q z k)),
      guardMod q ((fun q z k ↦ if k = K q then Quantal.winner (fun a ↦ baseScore q a+errors q z a) else prior q z k) q z k) *
        Transactions.transactionError (H q) (L q) (entering q) ‖b q‖ (mode q) (comparison q) ≤
      (((E q).supportHistory z).reads.guards (c q))
        ⟨(y q z) t.toNNReal, hyphys q z t.toNNReal⟩ ((fun q z k ↦ if k = K q then Quantal.winner (fun a ↦ baseScore q a+errors q z a) else prior q z k) q z k))
  (prefixScore : Cases → Ω → ℕ → Fin N → ℝ)
  (offset : Cases → Ω → ℝ → ℝ) (valueError : Cases → ℝ)
  (_calibration : ∀ q z (_hz : z ∈ cap q) k (_hk : k ≤ K q) t
      (_ht : t ∈ Set.Icc (lo q z k) (hi q z k)) j,
      |(((E q).supportHistory z).reads.scores (c q))
        ⟨(y q z) t.toNNReal, hyphys q z t.toNNReal⟩ j -
        ((if k = K q then baseScore q j+errors q z j else prefixScore q z k j) +
          offset q z t)| ≤ valueError q)
  (_prefixMargin : ∀ q z (_hz : z ∈ cap q) k (_hk : k ≤ K q) (_prior : k ≠ K q) t
      (_ht : t ∈ Set.Icc (lo q z k) (hi q z k)) j (_hj : j ≠ prior q z k),
      2*valueError q + (scoreMod q j + scoreMod q (prior q z k)) *
        Transactions.transactionError (H q) (L q) (entering q) ‖b q‖ (mode q) (comparison q) <
      prefixScore q z k (prior q z k)-prefixScore q z k j)
  (_scoreBudget : ∀ q j l,
      2*valueError q + (scoreMod q j+scoreMod q l)*
        Transactions.transactionError (H q) (L q) (entering q) ‖b q‖ (mode q) (comparison q) ≤
      2*scoreError q),
  ∀ q,
    (∀ i, (E q).ground.μ.real {z | Quantal.winner (fun a ↦ baseScore q a+errors q z a) = i} =
      Real.exp (baseScore q i/scale q)/(∑ j, Real.exp (baseScore q j/scale q))) ∧
    sSup {r : ℝ | ∃ A : Set (Fin N ⊕ Unit), MeasurableSet A ∧ r =
      |((E q).ground.μ.map (fun z ↦ ((E q).supportRecord (H q) (c q) (K q) z).2)).real A -
        ((E q).ground.μ.map (fun z ↦ Sum.inl (Quantal.winner (fun a ↦ baseScore q a+errors q z a)) :
          Ω → Fin N ⊕ Unit)).real A|} ≤
      epsilon q + ∑ j, Transactions.bracketPrice (b q j) (Q q j) +
        ((N : ℝ)*((N : ℝ)-1)/2)*(scoreError q/scale q) :=
  @MindFormal.GumbelNative.logit_native

set_option maxHeartbeats 3000000 in
-- Elaboration includes the original complete dependent native prefix.
/-- 21.13, clause 3: The expressly held target/value diagnostic has one common release and
uninterrupted comparison clock. Its two earliest crossings and exact positive logarithmic delay
are derived. This is the entry's named comparison corner.
P: ν, hidden, ordinary, initial, requirement, release, xh, xo.
E: _hν, _hstart, _hhidden, _htarget, _held_hidden, _held_ordinary, _initial_hidden,
_initial_ordinary. U: none. -/
@[clause "21.13" 3]
theorem result_21_13_held_diagnostic :
∀ {ν hidden ordinary initial requirement release : ℝ}
    (_hν : 0 < ν) (_hstart : initial < requirement)
    (_hhidden : requirement < hidden) (_htarget : hidden < ordinary)
    (xh xo : ℝ → ℝ) (_held_hidden : ReferenceEquation ν hidden xh)
    (_held_ordinary : ReferenceEquation ν ordinary xo)
    (_initial_hidden : xh 0 = initial) (_initial_ordinary : xo 0 = initial),
    let th := release + Logic.arrival ν hidden initial requirement
    let tc := release + Logic.arrival ν ordinary initial requirement
    xh (th-release) = requirement ∧ xo (tc-release) = requirement ∧
    (∀ t, t < th → xh (t-release) < requirement) ∧
    (∀ t, t < tc → xo (t-release) < requirement) ∧
    th-tc = Real.log (((hidden-initial)*(ordinary-requirement))/
      ((hidden-requirement)*(ordinary-initial)))/ν ∧ 0 < th-tc :=
  @MindFormal.DirectorDiagnostic.held_delay

set_option maxHeartbeats 3000000 in
-- Elaboration includes the original complete dependent native prefix.
/-- 19.51, clause 1: Every matched native offer comparison with the acquired acceptance/allocation
calibration has a lower mean without a veto. The rejection penalty, reference winner order and
positive crossing contribution to the mean are derived from the primitive profile tests; both
complete native error bills are paid.
P: Ω, _inst, N, n, T, Λ, J, _inst_1, _inst_2, _inst_3, E, H, y, g, v, defect, f, clearance, b, Q,
L, entering, mode, comparison, epsilon, cap, K, guardMod, scoreMod, lo, hi, share, Gamma,
acceptance, scale, prior, prefixScore, offset, valueError, profiles, delta.
E: _hH, _hadapt, hg, _hL, _he, _hm, _hc, _hQ, _hb, _hpos, _hcapm, _hcap, _budget, _href,
_hrefdriver, _hdefect, _hstart, _hmodes, _hmode, _hlip, _hclose, hyphys, _hgm, _hsm, _guardLip,
_scoreLip, _nonempty, _htimes, _hreleases, _before, _qualifies, _windowGuard, _calibration,
_advantage, _range, _injective, _matched, _hread, _scale, _acceptance, _ordered, _unique,
_hprofiles, _menuGap, _cross, _mass. U: none. -/
@[clause "19.51" 1]
theorem result_19_51_veto_mean :
∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2} {Λ : Type u_3} {J : Type u_4}
  [_inst_1 : Fintype T]
  [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] (E : (caseArg : Bool) →
    StateExperiment Ω N n T Λ J)
  {H : (caseArg : Bool) → NNReal} (_hH : ∀ (caseArg : Bool), H caseArg ≤ (E caseArg).horizon)
  (y : (caseArg : Bool) → (a : Ω) → C(NNReal, MindState (Fin N) n T Λ))
  (_hadapt : ∀ (caseArg : Bool), MeasureTheory.StronglyAdapted (E caseArg).ground.filtration fun t
    z => (y caseArg z) t)
  (g : (caseArg : Bool) → (a : Ω) → (a : ℝ) → MindState (Fin N) n T Λ)
  (hg : ∀ (caseArg : Bool) (z : Ω), IntervalIntegrable (g caseArg z) MeasureTheory.volume 0 ↑(H
    caseArg))
  (v defect : (caseArg : Bool) → (a : Ω) → C(↑(HorizonTime ↑(H caseArg)), MindState (Fin N) n T Λ))
  (f :
    (caseArg : Bool) →
      (a : CoordinateIndex (Fin N) n T Λ) →
        (a : J) →
          ↥(MeasureTheory.Lp ℝ 2
              (ItoFiltration.predMeasure (E caseArg).ground.filtration (E caseArg).ground.μ (E
                caseArg).horizon)))
  (clearance : (caseArg : Bool) → NNReal) (b Q : (caseArg : Bool) → (a : CoordinateIndex (Fin N) n
    T Λ) → ℝ)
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
      reflectedForcing (NNReal.coe_nonneg (H caseArg)) mindFloor (g caseArg z) (hg caseArg z) ((y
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
  (hyphys : ∀ (caseArg : Bool) (z : Ω) (t : NNReal), PhysicalMindState ((y caseArg z) t))
  (K : (caseArg : Bool) → ℕ) (guardMod scoreMod : (caseArg : Bool)
    → (a : Fin N) → ℝ)
  (_hgm : ∀ (caseArg : Bool) (j : Fin N), 0 ≤ guardMod caseArg j)
  (_hsm : ∀ (caseArg : Bool) (j : Fin N), 0 ≤ scoreMod caseArg j)
  (_guardLip :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin N),
      |(((E caseArg).supportHistory z).reads.guards false) x j -
            (((E caseArg).supportHistory z).reads.guards false)
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
        guardMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (_scoreLip :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin N),
      |(((E caseArg).supportHistory z).reads.scores false) x j -
            (((E caseArg).supportHistory z).reads.scores false)
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
        scoreMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (lo hi : (caseArg : Bool) → (a : Ω) → (a : ℕ) → ℝ) (share : Fin N → ℝ) (Gamma acceptance : Ω → Fin N → ℝ) (scale : ℝ)
  (prior : Bool → Ω → ℕ → Fin N) [_nonempty : Nonempty (Fin N)]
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
      (((E caseArg).supportHistory z).reads.guards false) ⟨(y caseArg z) t.toNNReal, hyphys
        caseArg z t.toNNReal⟩
            j +
          guardMod caseArg j *
            Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
              (mode caseArg)
              (comparison caseArg) <
        0)
  (_qualifies :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      guardMod caseArg ((fun (q : Bool) z k ↦ if k = K q then Quantal.winner (fun a ↦ scale*(1-share a)*(if q then acceptance z a else 1)+Gamma z a) else prior q z k) caseArg z k) *
          Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
            (mode caseArg)
            (comparison caseArg) ≤
        (((E caseArg).supportHistory z).reads.guards false)
          ⟨(y caseArg z) (hi caseArg z k).toNNReal, hyphys caseArg z (hi caseArg z k).toNNReal⟩
            ((fun (q : Bool) z k ↦ if k = K q then Quantal.winner (fun a ↦ scale*(1-share a)*(if q then acceptance z a else 1)+Gamma z a) else prior q z k) caseArg z k))
  (_windowGuard :
    ∀ q z (_hz : z ∈ cap q) k (_hk : k ≤ K q) t
      (_ht : t ∈ Set.Icc (lo q z k) (hi q z k)),
      guardMod q ((fun (q : Bool) z k ↦ if k = K q then Quantal.winner (fun a ↦ scale*(1-share a)*(if q then acceptance z a else 1)+Gamma z a) else prior q z k) q z k) *
        Transactions.transactionError (H q) (L q) (entering q) ‖b q‖ (mode q) (comparison q) ≤
      (((E q).supportHistory z).reads.guards false)
        ⟨(y q z) t.toNNReal, hyphys q z t.toNNReal⟩ ((fun (q : Bool) z k ↦ if k = K q then Quantal.winner (fun a ↦ scale*(1-share a)*(if q then acceptance z a else 1)+Gamma z a) else prior q z k) q z k))
  (prefixScore : Bool → Ω → ℕ → Fin N → ℝ)
  (offset : Bool → Ω → ℝ → ℝ) (valueError : Bool → ℝ)
  (_calibration : ∀ q z (_hz : z ∈ cap q) k (_hk : k ≤ K q) t
      (_ht : t ∈ Set.Icc (lo q z k) (hi q z k)) j,
      |(((E q).supportHistory z).reads.scores false)
        ⟨(y q z) t.toNNReal, hyphys q z t.toNNReal⟩ j -
        ((fun (_ : Bool) (_ : Ω) (_ : ℝ) (_ : Fin N) ↦ (0 : ℝ)) q z t j + (fun (_ : Bool) ↦ (1 : ℝ)) q * (fun (q : Bool) z k a ↦ if k = K q then scale*(1-share a)*(if q then acceptance z a else 1)+Gamma z a else prefixScore q z k a) q z k j + offset q z t)| ≤ valueError q)
  (_advantage : ∀ q z (_hz : z ∈ cap q) k (_hk : k ≤ K q) t
      (_ht : t ∈ Set.Icc (lo q z k) (hi q z k)) j (_hj : j ≠ (fun (q : Bool) z k ↦ if k = K q then Quantal.winner (fun a ↦ scale*(1-share a)*(if q then acceptance z a else 1)+Gamma z a) else prior q z k) q z k),
      (fun (_ : Bool) (_ : Ω) (_ : ℝ) (_ : Fin N) ↦ (0 : ℝ)) q z t j - (fun (_ : Bool) (_ : Ω) (_ : ℝ) (_ : Fin N) ↦ (0 : ℝ)) q z t ((fun (q : Bool) z k ↦ if k = K q then Quantal.winner (fun a ↦ scale*(1-share a)*(if q then acceptance z a else 1)+Gamma z a) else prior q z k) q z k) + 2*valueError q +
        (scoreMod q j + scoreMod q ((fun (q : Bool) z k ↦ if k = K q then Quantal.winner (fun a ↦ scale*(1-share a)*(if q then acceptance z a else 1)+Gamma z a) else prior q z k) q z k)) *
          Transactions.transactionError (H q) (L q) (entering q) ‖b q‖ (mode q) (comparison q) <
      (fun (_ : Bool) ↦ (1 : ℝ)) q * ((fun (q : Bool) z k a ↦ if k = K q then scale*(1-share a)*(if q then acceptance z a else 1)+Gamma z a else prefixScore q z k a) q z k ((fun (q : Bool) z k ↦ if k = K q then Quantal.winner (fun a ↦ scale*(1-share a)*(if q then acceptance z a else 1)+Gamma z a) else prior q z k) q z k) - (fun (q : Bool) z k a ↦ if k = K q then scale*(1-share a)*(if q then acceptance z a else 1)+Gamma z a else prefixScore q z k a) q z k j))
  (_range : ∀ a, share a ∈ Set.Icc 0 1)
  (_injective : Function.Injective share)
  (_matched : (E true).ground.μ = (E false).ground.μ)
  (_hread : ∀ q : Bool, Measurable (fun z ↦ Quantal.winner (fun a ↦ scale*(1-share a)*(if q then acceptance z a else 1)+Gamma z a)))
  (_scale : 0 < scale)
  (_acceptance : ∀ z a, acceptance z a ∈ Set.Icc 0 1)
  (_ordered : ∀ z a b, share a < share b → acceptance z a ≤ acceptance z b)
  (_unique : ∀ z a, a ≠ Quantal.winner (fun b ↦ scale*(1-share b)+Gamma z b) →
    scale*(1-share a)+Gamma z a <
      scale*(1-share (Quantal.winner (fun b ↦ scale*(1-share b)+Gamma z b))) +
        Gamma z (Quantal.winner (fun b ↦ scale*(1-share b)+Gamma z b)))
  (profiles : Set Ω) (_hprofiles : MeasurableSet profiles) (delta : ℝ)
  (_menuGap : ∀ a b, share a < share b → delta ≤ share b-share a)
  (_cross : ∀ z ∈ profiles, ∃ a,
    scale*(1-share (Quantal.winner (fun b ↦ scale*(1-share b)+Gamma z b)))*
        (1-acceptance z (Quantal.winner (fun b ↦ scale*(1-share b)+Gamma z b))) -
      scale*(1-share a)*(1-acceptance z a) >
    (scale*(1-share (Quantal.winner (fun b ↦ scale*(1-share b)+Gamma z b)))+
      Gamma z (Quantal.winner (fun b ↦ scale*(1-share b)+Gamma z b))) -
      (scale*(1-share a)+Gamma z a))
  (_mass : 1 * ((fun q ↦ min 1 (epsilon q + ∑ j, Transactions.bracketPrice (b q j) (Q q j))) false + (fun q ↦ min 1 (epsilon q + ∑ j, Transactions.bracketPrice (b q j) (Q q j))) true) < delta*(E false).ground.μ.real profiles),
  (∀ z, (fun (q : Bool) z ↦ share (Quantal.winner (fun a ↦ scale*(1-share a)*(if q then acceptance z a else 1)+Gamma z a))) false z ≤ (fun (q : Bool) z ↦ share (Quantal.winner (fun a ↦ scale*(1-share a)*(if q then acceptance z a else 1)+Gamma z a))) true z) ∧
  (∫ z, (Sum.elim share (fun _ ↦ 0)) (((E false).supportRecord (H false) false (K false) z).2)
      ∂(E false).ground.μ) <
    (∫ z, (Sum.elim share (fun _ ↦ 0)) (((E true).supportRecord (H true) false (K true) z).2)
      ∂(E true).ground.μ) :=
  @MindFormal.AllocationComparisons.veto_mean

set_option maxHeartbeats 3000000 in
-- Elaboration includes the original complete dependent native prefix.
/-- 19.51, clause 2: Giving support exceeding the foregone monetary read on enough profiles gives
strictly positive native giving probability without a veto. Zero loses by a score subtraction;
neither native giving nor its chance is assumed.
P: Ω, _inst, N, n, T, Λ, J, _inst_1, _inst_2, _inst_3, Cases, E, H, y, g, v, defect, f, clearance,
b, Q, L, entering, mode, comparison, epsilon, cap, K, guardMod, scoreMod, lo, hi, winner, support,
utility, offset, chi, valueError, share, zero, profiles.
E: _hH, _hadapt, hg, _hL, _he, _hm, _hc, _hQ, _hb, _hpos, _hcapm, _hcap, _budget, _href,
_hrefdriver, _hdefect, _hstart, _hmodes, _hmode, _hlip, _hclose, hyphys, _hgm, _hsm, _guardLip,
_scoreLip, _htimes, _hreleases, _before, _qualifies, _windowGuard, _calibration, _advantage,
_nonnegative, _zero, _onlyZero, _cost, _giving, _mass. U: none. -/
@[clause "19.51" 2]
theorem result_19_51_positive_gifts :
∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2} {Λ : Type u_3} {J : Type u_4}
  [_inst_1 : Fintype T]
  [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] (Cases : Type u_5) (E : (caseArg : Cases) →
    StateExperiment Ω N n T Λ J)
  {H : (caseArg : Cases) → NNReal} (_hH : ∀ (caseArg : Cases), H caseArg ≤ (E caseArg).horizon)
  (y : (caseArg : Cases) → (a : Ω) → C(NNReal, MindState (Fin N) n T Λ))
  (_hadapt : ∀ (caseArg : Cases), MeasureTheory.StronglyAdapted (E caseArg).ground.filtration fun t
    z => (y caseArg z) t)
  (g : (caseArg : Cases) → (a : Ω) → (a : ℝ) → MindState (Fin N) n T Λ)
  (hg : ∀ (caseArg : Cases) (z : Ω), IntervalIntegrable (g caseArg z) MeasureTheory.volume 0 ↑(H
    caseArg))
  (v defect : (caseArg : Cases) → (a : Ω) → C(↑(HorizonTime ↑(H caseArg)), MindState (Fin N) n T Λ))
  (f :
    (caseArg : Cases) →
      (a : CoordinateIndex (Fin N) n T Λ) →
        (a : J) →
          ↥(MeasureTheory.Lp ℝ 2
              (ItoFiltration.predMeasure (E caseArg).ground.filtration (E caseArg).ground.μ (E
                caseArg).horizon)))
  (clearance : (caseArg : Cases) → NNReal) (b Q : (caseArg : Cases) → (a : CoordinateIndex (Fin N) n
    T Λ) → ℝ)
  {L entering mode comparison epsilon : (caseArg : Cases) → ℝ} (_hL : ∀ (caseArg : Cases), 0 ≤ L
    caseArg)
  (_he : ∀ (caseArg : Cases), 0 ≤ entering caseArg) (_hm : ∀ (caseArg : Cases), 0 ≤ mode caseArg)
  (_hc : ∀ (caseArg : Cases), 0 ≤ comparison caseArg)
  (_hQ : ∀ (caseArg : Cases) (c : CoordinateIndex (Fin N) n T Λ), 0 ≤ Q caseArg c)
  (_hb : ∀ (caseArg : Cases) (c : CoordinateIndex (Fin N) n T Λ), 0 ≤ b caseArg c)
  (_hpos : ∀ (caseArg : Cases) (c : CoordinateIndex (Fin N) n T Λ) (_a : Q caseArg c ≠ 0), 0 < b
    caseArg c)
  (cap : (caseArg : Cases) → Set Ω) (_hcapm : ∀ (caseArg : Cases), MeasurableSet (cap caseArg))
  (_hcap : ∀ (caseArg : Cases), 1 - epsilon caseArg ≤ (E caseArg).ground.μ.real (cap caseArg))
  (_budget :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (c : CoordinateIndex (Fin N) n T Λ),
      Transactions.comparisonBracket (E caseArg) (Transactions.coordinateRead c) (f caseArg c)
          (Transactions.comparisonExit (E caseArg) (y caseArg) (clearance caseArg)) (H caseArg) z ≤
        ENNReal.ofReal (Q caseArg c))
  (_href :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg),
      reflectedForcing (NNReal.coe_nonneg (H caseArg)) mindFloor (g caseArg z) (hg caseArg z) ((y
        caseArg z) 0)
          (v caseArg z) =
        Transactions.referenceRestriction (H caseArg) (y caseArg z))
  (_hrefdriver :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg)))
      (c : CoordinateIndex (Fin N) n T Λ),
      (v caseArg z) t c =
        ItoFiltration.itoVecCont (E caseArg).ground.brownian (E caseArg).horizon (f caseArg c) ⟨↑t,
          t.property.left⟩ z +
          (defect caseArg z) t c)
  (_hdefect :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg))),
      ‖(defect caseArg z) t‖ ≤ comparison caseArg)
  (_hstart :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg),
      ‖↑((E caseArg).supportHistory z).start - (y caseArg z) 0‖ ≤ entering caseArg)
  (_hmodes :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg),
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
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg))),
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
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg))) (x :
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
    ∀ (caseArg : Cases),
      Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode
        caseArg)
          (comparison caseArg) <
        ↑(clearance caseArg))
  (hyphys : ∀ (caseArg : Cases) (z : Ω) (t : NNReal), PhysicalMindState ((y caseArg z) t))
  (K : (caseArg : Cases) → ℕ) (guardMod scoreMod : (caseArg : Cases)
    → (a : Fin N) → ℝ)
  (_hgm : ∀ (caseArg : Cases) (j : Fin N), 0 ≤ guardMod caseArg j)
  (_hsm : ∀ (caseArg : Cases) (j : Fin N), 0 ≤ scoreMod caseArg j)
  (_guardLip :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin N),
      |(((E caseArg).supportHistory z).reads.guards false) x j -
            (((E caseArg).supportHistory z).reads.guards false)
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
        guardMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (_scoreLip :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin N),
      |(((E caseArg).supportHistory z).reads.scores false) x j -
            (((E caseArg).supportHistory z).reads.scores false)
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
        scoreMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (lo hi : (caseArg : Cases) → (a : Ω) → (a : ℕ) → ℝ) (winner : (caseArg : Cases) → (a : Ω) → (a :
    ℕ) → Fin N)
  (_htimes :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      0 ≤ lo caseArg z k ∧ lo caseArg z k ≤ hi caseArg z k ∧ hi caseArg z k ≤ ↑(H caseArg))
  (_hreleases :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      Transactions.windowRelease (hi caseArg z) (((E caseArg).supportHistory z).pause false) k
        ≤ hi caseArg z k)
  (_before :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg) (t : ℝ)
      (_a :
        t ∈
          Set.Ico (Transactions.windowRelease (lo caseArg z) (((E caseArg).supportHistory z).pause
            false) k)
            (lo caseArg z k))
      (j : Fin N),
      (((E caseArg).supportHistory z).reads.guards false) ⟨(y caseArg z) t.toNNReal, hyphys
        caseArg z t.toNNReal⟩
            j +
          guardMod caseArg j *
            Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
              (mode caseArg)
              (comparison caseArg) <
        0)
  (_qualifies :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      guardMod caseArg (winner caseArg z k) *
          Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
            (mode caseArg)
            (comparison caseArg) ≤
        (((E caseArg).supportHistory z).reads.guards false)
          ⟨(y caseArg z) (hi caseArg z k).toNNReal, hyphys caseArg z (hi caseArg z k).toNNReal⟩
            (winner caseArg z k))
  (_windowGuard :
    ∀ q z (_hz : z ∈ cap q) k (_hk : k ≤ K q) t
      (_ht : t ∈ Set.Icc (lo q z k) (hi q z k)),
      guardMod q (winner q z k) *
        Transactions.transactionError (H q) (L q) (entering q) ‖b q‖ (mode q) (comparison q) ≤
      (((E q).supportHistory z).reads.guards false)
        ⟨(y q z) t.toNNReal, hyphys q z t.toNNReal⟩ (winner q z k))
  (support : Cases → Ω → ℝ → Fin N → ℝ)
  (utility : Cases → Ω → ℕ → Fin N → ℝ)
  (offset : Cases → Ω → ℝ → ℝ) (chi valueError : Cases → ℝ)
  (_calibration : ∀ q z (_hz : z ∈ cap q) k (_hk : k ≤ K q) t
      (_ht : t ∈ Set.Icc (lo q z k) (hi q z k)) j,
      |(((E q).supportHistory z).reads.scores false)
        ⟨(y q z) t.toNNReal, hyphys q z t.toNNReal⟩ j -
        (support q z t j + chi q * utility q z k j + offset q z t)| ≤ valueError q)
  (_advantage : ∀ q z (_hz : z ∈ cap q) k (_hk : k ≤ K q) t
      (_ht : t ∈ Set.Icc (lo q z k) (hi q z k)) j (_hj : j ≠ winner q z k),
      support q z t j - support q z t (winner q z k) + 2*valueError q +
        (scoreMod q j + scoreMod q (winner q z k)) *
          Transactions.transactionError (H q) (L q) (entering q) ‖b q‖ (mode q) (comparison q) <
      chi q * (utility q z k (winner q z k) - utility q z k j))
  (share : Fin N → ℝ) (zero : Fin N)
  (_nonnegative : ∀ a, 0 ≤ share a) (_zero : share zero = 0)
  (_onlyZero : ∀ a, share a = 0 → a = zero)
  (_cost : ∀ q z k a, utility q z k a = -share a)
  (profiles : Cases → Set Ω)
  (_giving : ∀ q z (_hz : z ∈ cap q) (_hp : z ∈ profiles q), ∃ a,
    chi q * share a < support q z (hi q z (K q)) a - support q z (hi q z (K q)) zero)
  (_mass : ∀ q, min 1 (epsilon q + ∑ j, Transactions.bracketPrice (b q j) (Q q j)) <
    (E q).ground.μ.real (profiles q)),
  ∀ q,
    (E q).ground.μ.real (profiles q) -
      min 1 (epsilon q + ∑ j, Transactions.bracketPrice (b q j) (Q q j)) ≤
    (E q).ground.μ.real {z | ∃ a, ((E q).supportRecord (H q) false (K q) z).2 = Sum.inl a ∧
      0 < share a} ∧
    0 < (E q).ground.μ.real {z | ∃ a,
      ((E q).supportRecord (H q) false (K q) z).2 = Sum.inl a ∧ 0 < share a} :=
  @MindFormal.MessageApplications.positive_allocation

set_option maxHeartbeats 3000000 in
-- Elaboration includes the original complete dependent native prefix.
/-- 19.51, clause 3: The acquired flat-above acceptance and allocation-support profile has its
complete-menu winner at the represented near-half share. Native near-half mass is at least the
profile mass minus the derived complete failure bill.
P: Ω, _inst, N, n, T, Λ, J, _inst_1, _inst_2, _inst_3, Cases, E, H, y, g, v, defect, f, clearance,
b, Q, L, entering, mode, comparison, epsilon, cap, K, guardMod, scoreMod, lo, hi, winner, support,
utility, offset, chi, valueError, share, acceptance, center, radius, profiles.
E: _hH, _hadapt, hg, _hL, _he, _hm, _hc, _hQ, _hb, _hpos, _hcapm, _hcap, _budget, _href,
_hrefdriver, _hdefect, _hstart, _hmodes, _hmode, _hlip, _hclose, hyphys, _hgm, _hsm, _guardLip,
_scoreLip, _htimes, _hreleases, _before, _qualifies, _windowGuard, _calibration, _advantage,
_injective, _money, _near, _scale, _flat, _positive, _above, _below. U: none. -/
@[clause "19.51" 3]
theorem result_19_51_near_half :
∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2} {Λ : Type u_3} {J : Type u_4}
  [_inst_1 : Fintype T]
  [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] (Cases : Type u_5) (E : (caseArg : Cases) →
    StateExperiment Ω N n T Λ J)
  {H : (caseArg : Cases) → NNReal} (_hH : ∀ (caseArg : Cases), H caseArg ≤ (E caseArg).horizon)
  (y : (caseArg : Cases) → (a : Ω) → C(NNReal, MindState (Fin N) n T Λ))
  (_hadapt : ∀ (caseArg : Cases), MeasureTheory.StronglyAdapted (E caseArg).ground.filtration fun t
    z => (y caseArg z) t)
  (g : (caseArg : Cases) → (a : Ω) → (a : ℝ) → MindState (Fin N) n T Λ)
  (hg : ∀ (caseArg : Cases) (z : Ω), IntervalIntegrable (g caseArg z) MeasureTheory.volume 0 ↑(H
    caseArg))
  (v defect : (caseArg : Cases) → (a : Ω) → C(↑(HorizonTime ↑(H caseArg)), MindState (Fin N) n T Λ))
  (f :
    (caseArg : Cases) →
      (a : CoordinateIndex (Fin N) n T Λ) →
        (a : J) →
          ↥(MeasureTheory.Lp ℝ 2
              (ItoFiltration.predMeasure (E caseArg).ground.filtration (E caseArg).ground.μ (E
                caseArg).horizon)))
  (clearance : (caseArg : Cases) → NNReal) (b Q : (caseArg : Cases) → (a : CoordinateIndex (Fin N) n
    T Λ) → ℝ)
  {L entering mode comparison epsilon : (caseArg : Cases) → ℝ} (_hL : ∀ (caseArg : Cases), 0 ≤ L
    caseArg)
  (_he : ∀ (caseArg : Cases), 0 ≤ entering caseArg) (_hm : ∀ (caseArg : Cases), 0 ≤ mode caseArg)
  (_hc : ∀ (caseArg : Cases), 0 ≤ comparison caseArg)
  (_hQ : ∀ (caseArg : Cases) (c : CoordinateIndex (Fin N) n T Λ), 0 ≤ Q caseArg c)
  (_hb : ∀ (caseArg : Cases) (c : CoordinateIndex (Fin N) n T Λ), 0 ≤ b caseArg c)
  (_hpos : ∀ (caseArg : Cases) (c : CoordinateIndex (Fin N) n T Λ) (_a : Q caseArg c ≠ 0), 0 < b
    caseArg c)
  (cap : (caseArg : Cases) → Set Ω) (_hcapm : ∀ (caseArg : Cases), MeasurableSet (cap caseArg))
  (_hcap : ∀ (caseArg : Cases), 1 - epsilon caseArg ≤ (E caseArg).ground.μ.real (cap caseArg))
  (_budget :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (c : CoordinateIndex (Fin N) n T Λ),
      Transactions.comparisonBracket (E caseArg) (Transactions.coordinateRead c) (f caseArg c)
          (Transactions.comparisonExit (E caseArg) (y caseArg) (clearance caseArg)) (H caseArg) z ≤
        ENNReal.ofReal (Q caseArg c))
  (_href :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg),
      reflectedForcing (NNReal.coe_nonneg (H caseArg)) mindFloor (g caseArg z) (hg caseArg z) ((y
        caseArg z) 0)
          (v caseArg z) =
        Transactions.referenceRestriction (H caseArg) (y caseArg z))
  (_hrefdriver :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg)))
      (c : CoordinateIndex (Fin N) n T Λ),
      (v caseArg z) t c =
        ItoFiltration.itoVecCont (E caseArg).ground.brownian (E caseArg).horizon (f caseArg c) ⟨↑t,
          t.property.left⟩ z +
          (defect caseArg z) t c)
  (_hdefect :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg))),
      ‖(defect caseArg z) t‖ ≤ comparison caseArg)
  (_hstart :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg),
      ‖↑((E caseArg).supportHistory z).start - (y caseArg z) 0‖ ≤ entering caseArg)
  (_hmodes :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg),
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
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg))),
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
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg))) (x :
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
    ∀ (caseArg : Cases),
      Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode
        caseArg)
          (comparison caseArg) <
        ↑(clearance caseArg))
  (hyphys : ∀ (caseArg : Cases) (z : Ω) (t : NNReal), PhysicalMindState ((y caseArg z) t))
  (K : (caseArg : Cases) → ℕ) (guardMod scoreMod : (caseArg : Cases)
    → (a : Fin N) → ℝ)
  (_hgm : ∀ (caseArg : Cases) (j : Fin N), 0 ≤ guardMod caseArg j)
  (_hsm : ∀ (caseArg : Cases) (j : Fin N), 0 ≤ scoreMod caseArg j)
  (_guardLip :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin N),
      |(((E caseArg).supportHistory z).reads.guards false) x j -
            (((E caseArg).supportHistory z).reads.guards false)
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
        guardMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (_scoreLip :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin N),
      |(((E caseArg).supportHistory z).reads.scores false) x j -
            (((E caseArg).supportHistory z).reads.scores false)
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
        scoreMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (lo hi : (caseArg : Cases) → (a : Ω) → (a : ℕ) → ℝ) (winner : (caseArg : Cases) → (a : Ω) → (a :
    ℕ) → Fin N)
  (_htimes :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      0 ≤ lo caseArg z k ∧ lo caseArg z k ≤ hi caseArg z k ∧ hi caseArg z k ≤ ↑(H caseArg))
  (_hreleases :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      Transactions.windowRelease (hi caseArg z) (((E caseArg).supportHistory z).pause false) k
        ≤ hi caseArg z k)
  (_before :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg) (t : ℝ)
      (_a :
        t ∈
          Set.Ico (Transactions.windowRelease (lo caseArg z) (((E caseArg).supportHistory z).pause
            false) k)
            (lo caseArg z k))
      (j : Fin N),
      (((E caseArg).supportHistory z).reads.guards false) ⟨(y caseArg z) t.toNNReal, hyphys
        caseArg z t.toNNReal⟩
            j +
          guardMod caseArg j *
            Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
              (mode caseArg)
              (comparison caseArg) <
        0)
  (_qualifies :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      guardMod caseArg (winner caseArg z k) *
          Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
            (mode caseArg)
            (comparison caseArg) ≤
        (((E caseArg).supportHistory z).reads.guards false)
          ⟨(y caseArg z) (hi caseArg z k).toNNReal, hyphys caseArg z (hi caseArg z k).toNNReal⟩
            (winner caseArg z k))
  (_windowGuard :
    ∀ q z (_hz : z ∈ cap q) k (_hk : k ≤ K q) t
      (_ht : t ∈ Set.Icc (lo q z k) (hi q z k)),
      guardMod q (winner q z k) *
        Transactions.transactionError (H q) (L q) (entering q) ‖b q‖ (mode q) (comparison q) ≤
      (((E q).supportHistory z).reads.guards false)
        ⟨(y q z) t.toNNReal, hyphys q z t.toNNReal⟩ (winner q z k))
  (support : Cases → Ω → ℝ → Fin N → ℝ)
  (utility : Cases → Ω → ℕ → Fin N → ℝ)
  (offset : Cases → Ω → ℝ → ℝ) (chi valueError : Cases → ℝ)
  (_calibration : ∀ q z (_hz : z ∈ cap q) k (_hk : k ≤ K q) t
      (_ht : t ∈ Set.Icc (lo q z k) (hi q z k)) j,
      |(((E q).supportHistory z).reads.scores false)
        ⟨(y q z) t.toNNReal, hyphys q z t.toNNReal⟩ j -
        (support q z t j + chi q * utility q z k j + offset q z t)| ≤ valueError q)
  (_advantage : ∀ q z (_hz : z ∈ cap q) k (_hk : k ≤ K q) t
      (_ht : t ∈ Set.Icc (lo q z k) (hi q z k)) j (_hj : j ≠ winner q z k),
      support q z t j - support q z t (winner q z k) + 2*valueError q +
        (scoreMod q j + scoreMod q (winner q z k)) *
          Transactions.transactionError (H q) (L q) (entering q) ‖b q‖ (mode q) (comparison q) <
      chi q * (utility q z k (winner q z k) - utility q z k j))
  (share : Fin N → ℝ) (_injective : Function.Injective share)
  (acceptance : Cases → Ω → Fin N → ℝ)
  (_money : ∀ q z k a, utility q z k a = (1-share a)*acceptance q z a)
  (center : Cases → Fin N) (radius : ℝ) (_near : ∀ q, |share (center q)-(1/2 : ℝ)| ≤ radius)
  (profiles : Cases → Set Ω)
  (_scale : ∀ q, 0 < chi q)
  (_flat : ∀ q, ∀ z ∈ profiles q, ∀ a, share (center q) < share a →
    acceptance q z a = acceptance q z (center q))
  (_positive : ∀ q, ∀ z ∈ profiles q, 0 < acceptance q z (center q))
  (_above : ∀ q, ∀ z ∈ profiles q, ∀ a, share (center q) < share a →
    support q z (hi q z (K q)) a ≤ support q z (hi q z (K q)) (center q))
  (_below : ∀ q, ∀ z ∈ profiles q, ∀ a, share a < share (center q) →
    support q z (hi q z (K q)) a - support q z (hi q z (K q)) (center q) <
      chi q * ((1-share (center q))*acceptance q z (center q) - (1-share a)*acceptance q z a)),
  ∀ q, (E q).ground.μ.real (profiles q) -
      min 1 (epsilon q + ∑ j, Transactions.bracketPrice (b q j) (Q q j)) ≤
    (E q).ground.μ.real {z | ∃ a, ((E q).supportRecord (H q) false (K q) z).2 = Sum.inl a ∧
      |share a-(1/2 : ℝ)| ≤ radius} :=
  @MindFormal.AllocationLocation.near_half

set_option maxHeartbeats 3000000 in
-- Elaboration includes the original complete dependent native prefix.
/-- 19.52, clause 1: The initial acquired support exceeding the private monetary slope on enough
profiles gives strictly positive native contribution probability. The support and monetary scale
are independently calibrated, and every subsequent native writer and event remains in the complete
comparison.
P: Ω, _inst, N, n, T, Λ, J, _inst_1, _inst_2, _inst_3, Cases, E, H, y, g, v, defect, f, clearance,
b, Q, L, entering, mode, comparison, epsilon, cap, K, guardMod, scoreMod, lo, hi, winner, support,
utility, offset, chi, valueError, share, zero, profiles.
E: _hH, _hadapt, hg, _hL, _he, _hm, _hc, _hQ, _hb, _hpos, _hcapm, _hcap, _budget, _href,
_hrefdriver, _hdefect, _hstart, _hmodes, _hmode, _hlip, _hclose, hyphys, _hgm, _hsm, _guardLip,
_scoreLip, _htimes, _hreleases, _before, _qualifies, _windowGuard, _calibration, _advantage,
_nonnegative, _zero, _onlyZero, _cost, _giving, _mass. U: none. -/
theorem result_19_52_positive_start :
∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2} {Λ : Type u_3} {J : Type u_4}
  [_inst_1 : Fintype T]
  [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] (Cases : Type u_5) (E : (caseArg : Cases) →
    StateExperiment Ω N n T Λ J)
  {H : (caseArg : Cases) → NNReal} (_hH : ∀ (caseArg : Cases), H caseArg ≤ (E caseArg).horizon)
  (y : (caseArg : Cases) → (a : Ω) → C(NNReal, MindState (Fin N) n T Λ))
  (_hadapt : ∀ (caseArg : Cases), MeasureTheory.StronglyAdapted (E caseArg).ground.filtration fun t
    z => (y caseArg z) t)
  (g : (caseArg : Cases) → (a : Ω) → (a : ℝ) → MindState (Fin N) n T Λ)
  (hg : ∀ (caseArg : Cases) (z : Ω), IntervalIntegrable (g caseArg z) MeasureTheory.volume 0 ↑(H
    caseArg))
  (v defect : (caseArg : Cases) → (a : Ω) → C(↑(HorizonTime ↑(H caseArg)), MindState (Fin N) n T Λ))
  (f :
    (caseArg : Cases) →
      (a : CoordinateIndex (Fin N) n T Λ) →
        (a : J) →
          ↥(MeasureTheory.Lp ℝ 2
              (ItoFiltration.predMeasure (E caseArg).ground.filtration (E caseArg).ground.μ (E
                caseArg).horizon)))
  (clearance : (caseArg : Cases) → NNReal) (b Q : (caseArg : Cases) → (a : CoordinateIndex (Fin N) n
    T Λ) → ℝ)
  {L entering mode comparison epsilon : (caseArg : Cases) → ℝ} (_hL : ∀ (caseArg : Cases), 0 ≤ L
    caseArg)
  (_he : ∀ (caseArg : Cases), 0 ≤ entering caseArg) (_hm : ∀ (caseArg : Cases), 0 ≤ mode caseArg)
  (_hc : ∀ (caseArg : Cases), 0 ≤ comparison caseArg)
  (_hQ : ∀ (caseArg : Cases) (c : CoordinateIndex (Fin N) n T Λ), 0 ≤ Q caseArg c)
  (_hb : ∀ (caseArg : Cases) (c : CoordinateIndex (Fin N) n T Λ), 0 ≤ b caseArg c)
  (_hpos : ∀ (caseArg : Cases) (c : CoordinateIndex (Fin N) n T Λ) (_a : Q caseArg c ≠ 0), 0 < b
    caseArg c)
  (cap : (caseArg : Cases) → Set Ω) (_hcapm : ∀ (caseArg : Cases), MeasurableSet (cap caseArg))
  (_hcap : ∀ (caseArg : Cases), 1 - epsilon caseArg ≤ (E caseArg).ground.μ.real (cap caseArg))
  (_budget :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (c : CoordinateIndex (Fin N) n T Λ),
      Transactions.comparisonBracket (E caseArg) (Transactions.coordinateRead c) (f caseArg c)
          (Transactions.comparisonExit (E caseArg) (y caseArg) (clearance caseArg)) (H caseArg) z ≤
        ENNReal.ofReal (Q caseArg c))
  (_href :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg),
      reflectedForcing (NNReal.coe_nonneg (H caseArg)) mindFloor (g caseArg z) (hg caseArg z) ((y
        caseArg z) 0)
          (v caseArg z) =
        Transactions.referenceRestriction (H caseArg) (y caseArg z))
  (_hrefdriver :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg)))
      (c : CoordinateIndex (Fin N) n T Λ),
      (v caseArg z) t c =
        ItoFiltration.itoVecCont (E caseArg).ground.brownian (E caseArg).horizon (f caseArg c) ⟨↑t,
          t.property.left⟩ z +
          (defect caseArg z) t c)
  (_hdefect :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg))),
      ‖(defect caseArg z) t‖ ≤ comparison caseArg)
  (_hstart :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg),
      ‖↑((E caseArg).supportHistory z).start - (y caseArg z) 0‖ ≤ entering caseArg)
  (_hmodes :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg),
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
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg))),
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
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg))) (x :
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
    ∀ (caseArg : Cases),
      Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode
        caseArg)
          (comparison caseArg) <
        ↑(clearance caseArg))
  (hyphys : ∀ (caseArg : Cases) (z : Ω) (t : NNReal), PhysicalMindState ((y caseArg z) t))
  (K : (caseArg : Cases) → ℕ) (guardMod scoreMod : (caseArg : Cases)
    → (a : Fin N) → ℝ)
  (_hgm : ∀ (caseArg : Cases) (j : Fin N), 0 ≤ guardMod caseArg j)
  (_hsm : ∀ (caseArg : Cases) (j : Fin N), 0 ≤ scoreMod caseArg j)
  (_guardLip :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin N),
      |(((E caseArg).supportHistory z).reads.guards false) x j -
            (((E caseArg).supportHistory z).reads.guards false)
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
        guardMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (_scoreLip :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin N),
      |(((E caseArg).supportHistory z).reads.scores false) x j -
            (((E caseArg).supportHistory z).reads.scores false)
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
        scoreMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (lo hi : (caseArg : Cases) → (a : Ω) → (a : ℕ) → ℝ) (winner : (caseArg : Cases) → (a : Ω) → (a :
    ℕ) → Fin N)
  (_htimes :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      0 ≤ lo caseArg z k ∧ lo caseArg z k ≤ hi caseArg z k ∧ hi caseArg z k ≤ ↑(H caseArg))
  (_hreleases :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      Transactions.windowRelease (hi caseArg z) (((E caseArg).supportHistory z).pause false) k
        ≤ hi caseArg z k)
  (_before :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg) (t : ℝ)
      (_a :
        t ∈
          Set.Ico (Transactions.windowRelease (lo caseArg z) (((E caseArg).supportHistory z).pause
            false) k)
            (lo caseArg z k))
      (j : Fin N),
      (((E caseArg).supportHistory z).reads.guards false) ⟨(y caseArg z) t.toNNReal, hyphys
        caseArg z t.toNNReal⟩
            j +
          guardMod caseArg j *
            Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
              (mode caseArg)
              (comparison caseArg) <
        0)
  (_qualifies :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      guardMod caseArg (winner caseArg z k) *
          Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
            (mode caseArg)
            (comparison caseArg) ≤
        (((E caseArg).supportHistory z).reads.guards false)
          ⟨(y caseArg z) (hi caseArg z k).toNNReal, hyphys caseArg z (hi caseArg z k).toNNReal⟩
            (winner caseArg z k))
  (_windowGuard :
    ∀ q z (_hz : z ∈ cap q) k (_hk : k ≤ K q) t
      (_ht : t ∈ Set.Icc (lo q z k) (hi q z k)),
      guardMod q (winner q z k) *
        Transactions.transactionError (H q) (L q) (entering q) ‖b q‖ (mode q) (comparison q) ≤
      (((E q).supportHistory z).reads.guards false)
        ⟨(y q z) t.toNNReal, hyphys q z t.toNNReal⟩ (winner q z k))
  (support : Cases → Ω → ℝ → Fin N → ℝ)
  (utility : Cases → Ω → ℕ → Fin N → ℝ)
  (offset : Cases → Ω → ℝ → ℝ) (chi valueError : Cases → ℝ)
  (_calibration : ∀ q z (_hz : z ∈ cap q) k (_hk : k ≤ K q) t
      (_ht : t ∈ Set.Icc (lo q z k) (hi q z k)) j,
      |(((E q).supportHistory z).reads.scores false)
        ⟨(y q z) t.toNNReal, hyphys q z t.toNNReal⟩ j -
        (support q z t j + chi q * utility q z k j + offset q z t)| ≤ valueError q)
  (_advantage : ∀ q z (_hz : z ∈ cap q) k (_hk : k ≤ K q) t
      (_ht : t ∈ Set.Icc (lo q z k) (hi q z k)) j (_hj : j ≠ winner q z k),
      support q z t j - support q z t (winner q z k) + 2*valueError q +
        (scoreMod q j + scoreMod q (winner q z k)) *
          Transactions.transactionError (H q) (L q) (entering q) ‖b q‖ (mode q) (comparison q) <
      chi q * (utility q z k (winner q z k) - utility q z k j))
  (share : Fin N → ℝ) (zero : Fin N)
  (_nonnegative : ∀ a, 0 ≤ share a) (_zero : share zero = 0)
  (_onlyZero : ∀ a, share a = 0 → a = zero)
  (_cost : ∀ q z k a, utility q z k a = -share a)
  (profiles : Cases → Set Ω)
  (_giving : ∀ q z (_hz : z ∈ cap q) (_hp : z ∈ profiles q), ∃ a,
    chi q * share a < support q z (hi q z (K q)) a - support q z (hi q z (K q)) zero)
  (_mass : ∀ q, min 1 (epsilon q + ∑ j, Transactions.bracketPrice (b q j) (Q q j)) <
    (E q).ground.μ.real (profiles q)),
  ∀ q,
    (E q).ground.μ.real (profiles q) -
      min 1 (epsilon q + ∑ j, Transactions.bracketPrice (b q j) (Q q j)) ≤
    (E q).ground.μ.real {z | ∃ a, ((E q).supportRecord (H q) false (K q) z).2 = Sum.inl a ∧
      0 < share a} ∧
    0 < (E q).ground.μ.real {z | ∃ a,
      ((E q).supportRecord (H q) false (K q) z).2 = Sum.inl a ∧ 0 < share a} :=
  @MindFormal.MessageApplications.positive_allocation

set_option maxHeartbeats 3000000 in
-- Elaboration includes the original complete dependent native prefix.
/-- 19.52, clause 2: The fixed-exposure monetary comparison with the taught private-cost slope has
decreasing reference contributions. Primitive crossing profiles derive a strictly lower later
native mean after both complete error bills; the comparison holds are paid in the drift defect.
P: Ω, _inst, N, n, T, Λ, J, _inst_1, _inst_2, _inst_3, E, H, y, g, v, defect, f, clearance, b, Q,
L, entering, mode, comparison, epsilon, cap, K, guardMod, scoreMod, lo, hi, share, Gamma, scale,
initial, retention, trial, prior, prefixScore, offset, valueError, profiles, delta.
E: _hH, _hadapt, hg, _hL, _he, _hm, _hc, _hQ, _hb, _hpos, _hcapm, _hcap, _budget, _href,
_hrefdriver, _hdefect, _hstart, _hmodes, _hmode, _hlip, _hclose, hyphys, _hgm, _hsm, _guardLip,
_scoreLip, _nonempty, _htimes, _hreleases, _before, _qualifies, _windowGuard, _calibration,
_advantage, _range, _injective, _matched, _hread, _initial, _retention0, _retention1, _hprofiles,
_menuGap, _cross, _mass. U: none. -/
theorem result_19_52_private_cost :
∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2} {Λ : Type u_3} {J : Type u_4}
  [_inst_1 : Fintype T]
  [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] (E : (caseArg : Bool) →
    StateExperiment Ω N n T Λ J)
  {H : (caseArg : Bool) → NNReal} (_hH : ∀ (caseArg : Bool), H caseArg ≤ (E caseArg).horizon)
  (y : (caseArg : Bool) → (a : Ω) → C(NNReal, MindState (Fin N) n T Λ))
  (_hadapt : ∀ (caseArg : Bool), MeasureTheory.StronglyAdapted (E caseArg).ground.filtration fun t
    z => (y caseArg z) t)
  (g : (caseArg : Bool) → (a : Ω) → (a : ℝ) → MindState (Fin N) n T Λ)
  (hg : ∀ (caseArg : Bool) (z : Ω), IntervalIntegrable (g caseArg z) MeasureTheory.volume 0 ↑(H
    caseArg))
  (v defect : (caseArg : Bool) → (a : Ω) → C(↑(HorizonTime ↑(H caseArg)), MindState (Fin N) n T Λ))
  (f :
    (caseArg : Bool) →
      (a : CoordinateIndex (Fin N) n T Λ) →
        (a : J) →
          ↥(MeasureTheory.Lp ℝ 2
              (ItoFiltration.predMeasure (E caseArg).ground.filtration (E caseArg).ground.μ (E
                caseArg).horizon)))
  (clearance : (caseArg : Bool) → NNReal) (b Q : (caseArg : Bool) → (a : CoordinateIndex (Fin N) n
    T Λ) → ℝ)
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
      reflectedForcing (NNReal.coe_nonneg (H caseArg)) mindFloor (g caseArg z) (hg caseArg z) ((y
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
  (hyphys : ∀ (caseArg : Bool) (z : Ω) (t : NNReal), PhysicalMindState ((y caseArg z) t))
  (K : (caseArg : Bool) → ℕ) (guardMod scoreMod : (caseArg : Bool)
    → (a : Fin N) → ℝ)
  (_hgm : ∀ (caseArg : Bool) (j : Fin N), 0 ≤ guardMod caseArg j)
  (_hsm : ∀ (caseArg : Bool) (j : Fin N), 0 ≤ scoreMod caseArg j)
  (_guardLip :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin N),
      |(((E caseArg).supportHistory z).reads.guards false) x j -
            (((E caseArg).supportHistory z).reads.guards false)
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
        guardMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (_scoreLip :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin N),
      |(((E caseArg).supportHistory z).reads.scores false) x j -
            (((E caseArg).supportHistory z).reads.scores false)
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
        scoreMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (lo hi : (caseArg : Bool) → (a : Ω) → (a : ℕ) → ℝ) (share : Fin N → ℝ) (Gamma : Ω → Fin N → ℝ) (scale initial retention : ℝ) (trial : ℕ)
  (prior : Bool → Ω → ℕ → Fin N) [_nonempty : Nonempty (Fin N)]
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
      (((E caseArg).supportHistory z).reads.guards false) ⟨(y caseArg z) t.toNNReal, hyphys
        caseArg z t.toNNReal⟩
            j +
          guardMod caseArg j *
            Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
              (mode caseArg)
              (comparison caseArg) <
        0)
  (_qualifies :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      guardMod caseArg ((fun (q : Bool) z k ↦ if k = K q then Quantal.winner (fun a ↦ Gamma z a - ((3/5 : ℝ)*scale - ((3/5 : ℝ)*scale-initial)*retention^(if q then trial+1 else trial))*share a) else prior q z k) caseArg z k) *
          Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
            (mode caseArg)
            (comparison caseArg) ≤
        (((E caseArg).supportHistory z).reads.guards false)
          ⟨(y caseArg z) (hi caseArg z k).toNNReal, hyphys caseArg z (hi caseArg z k).toNNReal⟩
            ((fun (q : Bool) z k ↦ if k = K q then Quantal.winner (fun a ↦ Gamma z a - ((3/5 : ℝ)*scale - ((3/5 : ℝ)*scale-initial)*retention^(if q then trial+1 else trial))*share a) else prior q z k) caseArg z k))
  (_windowGuard :
    ∀ q z (_hz : z ∈ cap q) k (_hk : k ≤ K q) t
      (_ht : t ∈ Set.Icc (lo q z k) (hi q z k)),
      guardMod q ((fun (q : Bool) z k ↦ if k = K q then Quantal.winner (fun a ↦ Gamma z a - ((3/5 : ℝ)*scale - ((3/5 : ℝ)*scale-initial)*retention^(if q then trial+1 else trial))*share a) else prior q z k) q z k) *
        Transactions.transactionError (H q) (L q) (entering q) ‖b q‖ (mode q) (comparison q) ≤
      (((E q).supportHistory z).reads.guards false)
        ⟨(y q z) t.toNNReal, hyphys q z t.toNNReal⟩ ((fun (q : Bool) z k ↦ if k = K q then Quantal.winner (fun a ↦ Gamma z a - ((3/5 : ℝ)*scale - ((3/5 : ℝ)*scale-initial)*retention^(if q then trial+1 else trial))*share a) else prior q z k) q z k))
  (prefixScore : Bool → Ω → ℕ → Fin N → ℝ)
  (offset : Bool → Ω → ℝ → ℝ) (valueError : Bool → ℝ)
  (_calibration : ∀ q z (_hz : z ∈ cap q) k (_hk : k ≤ K q) t
      (_ht : t ∈ Set.Icc (lo q z k) (hi q z k)) j,
      |(((E q).supportHistory z).reads.scores false)
        ⟨(y q z) t.toNNReal, hyphys q z t.toNNReal⟩ j -
        ((fun (_ : Bool) (_ : Ω) (_ : ℝ) (_ : Fin N) ↦ (0 : ℝ)) q z t j + (fun (_ : Bool) ↦ (1 : ℝ)) q * (fun (q : Bool) z k a ↦ if k = K q then Gamma z a - ((3/5 : ℝ)*scale - ((3/5 : ℝ)*scale-initial)*retention^(if q then trial+1 else trial))*share a else prefixScore q z k a) q z k j + offset q z t)| ≤ valueError q)
  (_advantage : ∀ q z (_hz : z ∈ cap q) k (_hk : k ≤ K q) t
      (_ht : t ∈ Set.Icc (lo q z k) (hi q z k)) j (_hj : j ≠ (fun (q : Bool) z k ↦ if k = K q then Quantal.winner (fun a ↦ Gamma z a - ((3/5 : ℝ)*scale - ((3/5 : ℝ)*scale-initial)*retention^(if q then trial+1 else trial))*share a) else prior q z k) q z k),
      (fun (_ : Bool) (_ : Ω) (_ : ℝ) (_ : Fin N) ↦ (0 : ℝ)) q z t j - (fun (_ : Bool) (_ : Ω) (_ : ℝ) (_ : Fin N) ↦ (0 : ℝ)) q z t ((fun (q : Bool) z k ↦ if k = K q then Quantal.winner (fun a ↦ Gamma z a - ((3/5 : ℝ)*scale - ((3/5 : ℝ)*scale-initial)*retention^(if q then trial+1 else trial))*share a) else prior q z k) q z k) + 2*valueError q +
        (scoreMod q j + scoreMod q ((fun (q : Bool) z k ↦ if k = K q then Quantal.winner (fun a ↦ Gamma z a - ((3/5 : ℝ)*scale - ((3/5 : ℝ)*scale-initial)*retention^(if q then trial+1 else trial))*share a) else prior q z k) q z k)) *
          Transactions.transactionError (H q) (L q) (entering q) ‖b q‖ (mode q) (comparison q) <
      (fun (_ : Bool) ↦ (1 : ℝ)) q * ((fun (q : Bool) z k a ↦ if k = K q then Gamma z a - ((3/5 : ℝ)*scale - ((3/5 : ℝ)*scale-initial)*retention^(if q then trial+1 else trial))*share a else prefixScore q z k a) q z k ((fun (q : Bool) z k ↦ if k = K q then Quantal.winner (fun a ↦ Gamma z a - ((3/5 : ℝ)*scale - ((3/5 : ℝ)*scale-initial)*retention^(if q then trial+1 else trial))*share a) else prior q z k) q z k) - (fun (q : Bool) z k a ↦ if k = K q then Gamma z a - ((3/5 : ℝ)*scale - ((3/5 : ℝ)*scale-initial)*retention^(if q then trial+1 else trial))*share a else prefixScore q z k a) q z k j))
  (_range : ∀ a, share a ∈ Set.Icc 0 20)
  (_injective : Function.Injective share)
  (_matched : (E true).ground.μ = (E false).ground.μ)
  (_hread : ∀ q : Bool, Measurable (fun z ↦ Quantal.winner (fun a ↦ Gamma z a - ((3/5 : ℝ)*scale - ((3/5 : ℝ)*scale-initial)*retention^(if q then trial+1 else trial))*share a)))
  (_initial : initial < (3/5 : ℝ)*scale) (_retention0 : 0 < retention) (_retention1 : retention < 1)
  (profiles : Set Ω) (_hprofiles : MeasurableSet profiles) (delta : ℝ)
  (_menuGap : ∀ a b, share a < share b → delta ≤ share b-share a)
  (_cross : ∀ z ∈ profiles, ∃ a,
    Gamma z (Quantal.winner (fun b ↦ Gamma z b -
      ((3/5 : ℝ)*scale-((3/5 : ℝ)*scale-initial)*retention^trial)*share b)) -
      ((3/5 : ℝ)*scale-((3/5 : ℝ)*scale-initial)*retention^(trial+1))*
        share (Quantal.winner (fun b ↦ Gamma z b -
          ((3/5 : ℝ)*scale-((3/5 : ℝ)*scale-initial)*retention^trial)*share b)) <
    Gamma z a-((3/5 : ℝ)*scale-((3/5 : ℝ)*scale-initial)*retention^(trial+1))*share a)
  (_mass : 20 * ((fun q ↦ min 1 (epsilon q + ∑ j, Transactions.bracketPrice (b q j) (Q q j))) false + (fun q ↦ min 1 (epsilon q + ∑ j, Transactions.bracketPrice (b q j) (Q q j))) true) < delta*(E false).ground.μ.real profiles),
  (∀ z, (fun (q : Bool) z ↦ share (Quantal.winner (fun a ↦ Gamma z a - ((3/5 : ℝ)*scale - ((3/5 : ℝ)*scale-initial)*retention^(if q then trial+1 else trial))*share a))) true z ≤ (fun (q : Bool) z ↦ share (Quantal.winner (fun a ↦ Gamma z a - ((3/5 : ℝ)*scale - ((3/5 : ℝ)*scale-initial)*retention^(if q then trial+1 else trial))*share a))) false z) ∧
  (∫ z, (Sum.elim share (fun _ ↦ 0)) (((E true).supportRecord (H true) false (K true) z).2)
      ∂(E true).ground.μ) <
    (∫ z, (Sum.elim share (fun _ ↦ 0)) (((E false).supportRecord (H false) false (K false) z).2)
      ∂(E false).ground.μ) :=
  @MindFormal.AllocationComparisons.private_cost_decline

set_option maxHeartbeats 3000000 in
-- Elaboration includes the original complete dependent native prefix.
/-- 19.52, clause 3: The retained-bank sanction comparison recovers native mean contributions when
total avoided punishment losses, including own punishment expenditure, exceed the private marginal
cost. Primitive crossing profiles and both complete native error bills give the strict mean
direction; no bank is reset.
P: Ω, _inst, N, n, T, Λ, J, _inst_1, _inst_2, _inst_3, E, H, y, g, v, defect, f, clearance, b, Q,
L, entering, mode, comparison, epsilon, cap, K, guardMod, scoreMod, lo, hi, share, Gamma, loss,
ownCost, scale, bank, retention, others, trial, prior, prefixScore, offset, valueError, profiles,
delta.
E: _hH, _hadapt, hg, _hL, _he, _hm, _hc, _hQ, _hb, _hpos, _hcapm, _hcap, _budget, _href,
_hrefdriver, _hdefect, _hstart, _hmodes, _hmode, _hlip, _hclose, hyphys, _hgm, _hsm, _guardLip,
_scoreLip, _nonempty, _htimes, _hreleases, _before, _qualifies, _windowGuard, _calibration,
_advantage, _range, _injective, _matched, _hread, _scale, _bank, _retention0, _retention1,
_sanction, _hprofiles, _menuGap, _cross, _mass. U: none. -/
theorem result_19_52_sanction_recovery :
∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2} {Λ : Type u_3} {J : Type u_4}
  [_inst_1 : Fintype T]
  [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] (E : (caseArg : Bool) →
    StateExperiment Ω N n T Λ J)
  {H : (caseArg : Bool) → NNReal} (_hH : ∀ (caseArg : Bool), H caseArg ≤ (E caseArg).horizon)
  (y : (caseArg : Bool) → (a : Ω) → C(NNReal, MindState (Fin N) n T Λ))
  (_hadapt : ∀ (caseArg : Bool), MeasureTheory.StronglyAdapted (E caseArg).ground.filtration fun t
    z => (y caseArg z) t)
  (g : (caseArg : Bool) → (a : Ω) → (a : ℝ) → MindState (Fin N) n T Λ)
  (hg : ∀ (caseArg : Bool) (z : Ω), IntervalIntegrable (g caseArg z) MeasureTheory.volume 0 ↑(H
    caseArg))
  (v defect : (caseArg : Bool) → (a : Ω) → C(↑(HorizonTime ↑(H caseArg)), MindState (Fin N) n T Λ))
  (f :
    (caseArg : Bool) →
      (a : CoordinateIndex (Fin N) n T Λ) →
        (a : J) →
          ↥(MeasureTheory.Lp ℝ 2
              (ItoFiltration.predMeasure (E caseArg).ground.filtration (E caseArg).ground.μ (E
                caseArg).horizon)))
  (clearance : (caseArg : Bool) → NNReal) (b Q : (caseArg : Bool) → (a : CoordinateIndex (Fin N) n
    T Λ) → ℝ)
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
      reflectedForcing (NNReal.coe_nonneg (H caseArg)) mindFloor (g caseArg z) (hg caseArg z) ((y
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
  (hyphys : ∀ (caseArg : Bool) (z : Ω) (t : NNReal), PhysicalMindState ((y caseArg z) t))
  (K : (caseArg : Bool) → ℕ) (guardMod scoreMod : (caseArg : Bool)
    → (a : Fin N) → ℝ)
  (_hgm : ∀ (caseArg : Bool) (j : Fin N), 0 ≤ guardMod caseArg j)
  (_hsm : ∀ (caseArg : Bool) (j : Fin N), 0 ≤ scoreMod caseArg j)
  (_guardLip :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin N),
      |(((E caseArg).supportHistory z).reads.guards false) x j -
            (((E caseArg).supportHistory z).reads.guards false)
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
        guardMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (_scoreLip :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin N),
      |(((E caseArg).supportHistory z).reads.scores false) x j -
            (((E caseArg).supportHistory z).reads.scores false)
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
        scoreMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (lo hi : (caseArg : Bool) → (a : Ω) → (a : ℕ) → ℝ) (share : Fin N → ℝ) (Gamma loss ownCost : Ω → Fin N → ℝ)
  (scale bank retention : ℝ) (others : Ω → ℝ) (trial : ℕ)
  (prior : Bool → Ω → ℕ → Fin N) [_nonempty : Nonempty (Fin N)]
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
      (((E caseArg).supportHistory z).reads.guards false) ⟨(y caseArg z) t.toNNReal, hyphys
        caseArg z t.toNNReal⟩
            j +
          guardMod caseArg j *
            Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
              (mode caseArg)
              (comparison caseArg) <
        0)
  (_qualifies :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      guardMod caseArg ((fun (q : Bool) z k ↦ if k = K q then Quantal.winner (fun a ↦ (Gamma z a-bank*share a)+(1-retention^(if q then trial+1 else trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a)) else prior q z k) caseArg z k) *
          Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
            (mode caseArg)
            (comparison caseArg) ≤
        (((E caseArg).supportHistory z).reads.guards false)
          ⟨(y caseArg z) (hi caseArg z k).toNNReal, hyphys caseArg z (hi caseArg z k).toNNReal⟩
            ((fun (q : Bool) z k ↦ if k = K q then Quantal.winner (fun a ↦ (Gamma z a-bank*share a)+(1-retention^(if q then trial+1 else trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a)) else prior q z k) caseArg z k))
  (_windowGuard :
    ∀ q z (_hz : z ∈ cap q) k (_hk : k ≤ K q) t
      (_ht : t ∈ Set.Icc (lo q z k) (hi q z k)),
      guardMod q ((fun (q : Bool) z k ↦ if k = K q then Quantal.winner (fun a ↦ (Gamma z a-bank*share a)+(1-retention^(if q then trial+1 else trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a)) else prior q z k) q z k) *
        Transactions.transactionError (H q) (L q) (entering q) ‖b q‖ (mode q) (comparison q) ≤
      (((E q).supportHistory z).reads.guards false)
        ⟨(y q z) t.toNNReal, hyphys q z t.toNNReal⟩ ((fun (q : Bool) z k ↦ if k = K q then Quantal.winner (fun a ↦ (Gamma z a-bank*share a)+(1-retention^(if q then trial+1 else trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a)) else prior q z k) q z k))
  (prefixScore : Bool → Ω → ℕ → Fin N → ℝ)
  (offset : Bool → Ω → ℝ → ℝ) (valueError : Bool → ℝ)
  (_calibration : ∀ q z (_hz : z ∈ cap q) k (_hk : k ≤ K q) t
      (_ht : t ∈ Set.Icc (lo q z k) (hi q z k)) j,
      |(((E q).supportHistory z).reads.scores false)
        ⟨(y q z) t.toNNReal, hyphys q z t.toNNReal⟩ j -
        ((fun (_ : Bool) (_ : Ω) (_ : ℝ) (_ : Fin N) ↦ (0 : ℝ)) q z t j + (fun (_ : Bool) ↦ (1 : ℝ)) q * (fun (q : Bool) z k a ↦ if k = K q then (Gamma z a-bank*share a)+(1-retention^(if q then trial+1 else trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a) else prefixScore q z k a) q z k j + offset q z t)| ≤ valueError q)
  (_advantage : ∀ q z (_hz : z ∈ cap q) k (_hk : k ≤ K q) t
      (_ht : t ∈ Set.Icc (lo q z k) (hi q z k)) j (_hj : j ≠ (fun (q : Bool) z k ↦ if k = K q then Quantal.winner (fun a ↦ (Gamma z a-bank*share a)+(1-retention^(if q then trial+1 else trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a)) else prior q z k) q z k),
      (fun (_ : Bool) (_ : Ω) (_ : ℝ) (_ : Fin N) ↦ (0 : ℝ)) q z t j - (fun (_ : Bool) (_ : Ω) (_ : ℝ) (_ : Fin N) ↦ (0 : ℝ)) q z t ((fun (q : Bool) z k ↦ if k = K q then Quantal.winner (fun a ↦ (Gamma z a-bank*share a)+(1-retention^(if q then trial+1 else trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a)) else prior q z k) q z k) + 2*valueError q +
        (scoreMod q j + scoreMod q ((fun (q : Bool) z k ↦ if k = K q then Quantal.winner (fun a ↦ (Gamma z a-bank*share a)+(1-retention^(if q then trial+1 else trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a)) else prior q z k) q z k)) *
          Transactions.transactionError (H q) (L q) (entering q) ‖b q‖ (mode q) (comparison q) <
      (fun (_ : Bool) ↦ (1 : ℝ)) q * ((fun (q : Bool) z k a ↦ if k = K q then (Gamma z a-bank*share a)+(1-retention^(if q then trial+1 else trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a) else prefixScore q z k a) q z k ((fun (q : Bool) z k ↦ if k = K q then Quantal.winner (fun a ↦ (Gamma z a-bank*share a)+(1-retention^(if q then trial+1 else trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a)) else prior q z k) q z k) - (fun (q : Bool) z k a ↦ if k = K q then (Gamma z a-bank*share a)+(1-retention^(if q then trial+1 else trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a) else prefixScore q z k a) q z k j))
  (_range : ∀ a, share a ∈ Set.Icc 0 20)
  (_injective : Function.Injective share)
  (_matched : (E true).ground.μ = (E false).ground.μ)
  (_hread : ∀ q : Bool, Measurable (fun z ↦ Quantal.winner (fun a ↦ (Gamma z a-bank*share a)+(1-retention^(if q then trial+1 else trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a))))
  (_scale : 0 < scale) (_bank : 0 ≤ bank) (_retention0 : 0 < retention) (_retention1 : retention < 1)
  (_sanction : ∀ z a b, share a < share b →
    (3/5 : ℝ)*(share b-share a) < (loss z a+ownCost z a)-(loss z b+ownCost z b))
  (profiles : Set Ω) (_hprofiles : MeasurableSet profiles) (delta : ℝ)
  (_menuGap : ∀ a b, share a < share b → delta ≤ share b-share a)
  (_cross : ∀ z ∈ profiles, ∃ a, (Gamma z (Quantal.winner (fun a ↦ (Gamma z a-bank*share a)+(1-retention^(trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a)))-bank*share (Quantal.winner (fun a ↦ (Gamma z a-bank*share a)+(1-retention^(trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a))))+(1-retention^(trial+1))*(scale*(20-(3/5 : ℝ)*share (Quantal.winner (fun a ↦ (Gamma z a-bank*share a)+(1-retention^(trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a)))+(2/5 : ℝ)*others z-(loss z (Quantal.winner (fun a ↦ (Gamma z a-bank*share a)+(1-retention^(trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a)))+ownCost z (Quantal.winner (fun a ↦ (Gamma z a-bank*share a)+(1-retention^(trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a)))))+bank*share (Quantal.winner (fun a ↦ (Gamma z a-bank*share a)+(1-retention^(trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a)))) < (Gamma z a-bank*share a)+(1-retention^(trial+1))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a))
  (_mass : 20 * ((fun q ↦ min 1 (epsilon q + ∑ j, Transactions.bracketPrice (b q j) (Q q j))) false + (fun q ↦ min 1 (epsilon q + ∑ j, Transactions.bracketPrice (b q j) (Q q j))) true) < delta*(E false).ground.μ.real profiles),
  (∀ z, (fun (q : Bool) z ↦ share (Quantal.winner (fun a ↦ (Gamma z a-bank*share a)+(1-retention^(if q then trial+1 else trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a)))) false z ≤ (fun (q : Bool) z ↦ share (Quantal.winner (fun a ↦ (Gamma z a-bank*share a)+(1-retention^(if q then trial+1 else trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a)))) true z) ∧
  (∫ z, (Sum.elim share (fun _ ↦ 0)) (((E false).supportRecord (H false) false (K false) z).2)
      ∂(E false).ground.μ) <
    (∫ z, (Sum.elim share (fun _ ↦ 0)) (((E true).supportRecord (H true) false (K true) z).2)
      ∂(E true).ground.μ) :=
  @MindFormal.AllocationComparisons.sanction_recovery

end
end MindFormal


namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators
open Security Filter Topology
open scoped ENNReal
attribute [local instance] Classical.propDecidable Classical.decEq

/-- 19.39 SD26-SD27; L64. Given the source acquisition/execution and actual conditional choice certificate, every opponent column is protected. Product conditional expectation equals actual joint payment under the named independence equation. The accompanying information test quantifies over all measurable opponent responses with the same focal randomization. No reasoning-depth variable is needed. See L64.md for every P/E/U classification and source span. -/
theorem result_19_39_executed_L64 :
    (∀ {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (pay : A → B → ℝ) (p : A → ℝ)
    (q : B → ℝ) (_hq : FiniteDecision.Probability q) (joint : A → B → ℝ)
    (_independent : ∀ a b, joint a b = p a * q b)
    (_columns : ∀ b, value pay ≤ column pay p b),
    value pay ≤ ∑ a, ∑ b, joint a b * pay a b) ∧
    (∀ {Ω A B : Type*} [MeasurableSpace Ω] [Fintype A] [Fintype B] [Nonempty B] [Nonempty A]
    (μ : Measure Ω) (pay : A → B → ℝ)
    (p : Ω → {p : A → ℝ // FiniteDecision.Probability p})
    (_hp : ∀ a, Measurable (fun ω ↦ (p ω).val a)) (ε : ℝ),
    (∀ q : Ω → {q : B → ℝ // FiniteDecision.Probability q},
      (∀ b, Measurable (fun ω ↦ (q ω).val b)) →
      ∀ joint : Ω → A → B → ℝ,
        (∀ᵐ ω ∂μ, ∀ a b, joint ω a b = (p ω).val a * (q ω).val b) →
        ∀ᵐ ω ∂μ, value pay - ε ≤ ∑ a, ∑ b, joint ω a b * pay a b) ↔
      ∀ᵐ ω ∂μ, value pay - ε ≤ worst pay (p ω).val) :=
  ⟨@Security.executed_security,@Security.actual_information_test⟩

/-- 19.39 SD26 and SD31; L64. Compactness and finite-minimum continuity give an optimizer. Its column criterion is exact for every mixture. At an invariant complete encounter or invariant quotient law, the actual same mark kernel and positive free mass give the normalized focal marginal and its exact security criterion. Existence of that invariant law is a source hold, never a conclusion. See L64.md for every P/E/U classification and source span. -/
theorem result_19_39_finite_and_settled_L64 :
    (∀ {A B : Type*} [Fintype A] [Fintype B] [Nonempty B] [Nonempty A] (pay : A → B → ℝ),
    ∃ p : A → ℝ, FiniteDecision.Probability p ∧
      ∀ q, FiniteDecision.Probability q → worst pay q ≤ worst pay p) ∧
    (∀ {A B : Type*} [Fintype A] [Fintype B] [Nonempty B] [Nonempty A] (pay : A → B → ℝ) (p : A → ℝ)
    (_hp : FiniteDecision.Probability p),
    worst pay p = value pay ↔ ∀ b, value pay ≤ column pay p b) ∧
    (∀ {Z R A B : Type*} [MeasurableSpace Z]
    [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (π : Measure Z) [IsProbabilityMeasure π] (P : Kernel Z Z) [IsMarkovKernel P]
    (_invariant : P ∘ₘ π = π) (K : Kernel Z R) [IsMarkovKernel K]
    (free : R → Bool) (act : R → A) (pay : A → B → ℝ)
    (_positive : 0 < (MarkedMass.ofLaw (K ∘ₘ π) id measurable_id).accepted free),
    let M := MarkedMass.ofLaw (K ∘ₘ π) id measurable_id
    let Mnext := MarkedMass.ofLaw (K ∘ₘ (P ∘ₘ π)) id measurable_id
    Mnext = M ∧ FiniteDecision.Probability (M.price free act) ∧
      ((∀ q, FiniteDecision.Probability q → value pay ≤ payment pay (M.price free act) q) ↔
        worst pay (M.price free act) = value pay) ∧
      (worst pay (M.price free act) = value pay ↔
        ∀ b, value pay ≤ column pay (M.price free act) b)) :=
  ⟨@Security.maximin_exists,@Security.maximizer_iff,@Security.settled_free_test⟩

/-- 19.39 SD28; L64. The entire table, optimization, actual conditional-mixture TV and processing bill bounds actual joint expected payment for every opponent mixture under conditional independence. All column and value errors are derived; the output certificate assumptions are the source named holds. See L64.md for every P/E/U classification and source span. -/
theorem result_19_39_robust_L64 :
    ∀ {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (pay estimate : A → B → ℝ) (candidate actual : A → ℝ)
    (_hc : FiniteDecision.Probability candidate) (_ha : FiniteDecision.Probability actual)
    (εpay δalg R εact Cproc cost : ℝ)
    (_tableError : ∀ a b, |estimate a b - pay a b| ≤ εpay)
    (_algorithm : value estimate - δalg ≤ worst estimate candidate)
    (_range : ∀ b a c, |pay a b - pay c b| ≤ R)
    (_readError : tv actual candidate ≤ εact) (_hR : 0 ≤ R) (_processing : cost ≤ Cproc)
    (q : B → ℝ) (_hq : FiniteDecision.Probability q) (joint : A → B → ℝ)
    (_independent : ∀ a b, joint a b = actual a * q b),
    value pay - 2*εpay - δalg - R*εact - Cproc ≤
      (∑ a, ∑ b, joint a b * pay a b) - cost :=
  @Security.robust_payment

/-- 19.39 boundary, 19.13 settling requirements and 19.6 drifting-world example; L64. Exact SD30 static security is compatible with the printed successor world, which has neither an invariant probability nor a probability-law limit, and hence no stable or attracting invariant law under any further test. The printed always-first-column comparison gives strictly higher upside. S298 makes this an M boundary, not a native controller construction. See L64.md for every P/E/U classification and source span. -/
theorem result_19_39_limits_L64 :
    worst quarterTable (rowMixture (1/4)) = value quarterTable ∧
    (¬ ∃ μ : Measure ℕ, IsProbabilityMeasure μ ∧
      Kernel.deterministic Nat.succ (measurable_of_countable _) ∘ₘ μ = μ) ∧
    (¬ ∃ μ : Measure ℕ, IsProbabilityMeasure μ ∧ ∀ k : ℕ,
      Filter.Tendsto (fun n : ℕ ↦ if n = k then (1 : ℝ≥0∞) else 0)
        Filter.atTop (nhds (μ {k}))) ∧
    (∀ stable : Measure ℕ → Prop, ¬ ∃ μ : Measure ℕ,
      IsProbabilityMeasure μ ∧
      Kernel.deterministic Nat.succ (measurable_of_countable _) ∘ₘ μ = μ ∧ stable μ) ∧
    payment quarterTable (rowMixture (1/4)) (rowMixture 1) <
      payment quarterTable (rowMixture 1) (rowMixture 1) :=
  @Security.security_limits

/-- 19.39 SD27; L64. Protection of value minus epsilon against every measurable simultaneous joint opponent response is equivalent to the actual conditional worst-column inequality almost everywhere. The focal mixture stays fixed. Private-choice conditional independence identifies the product payment with the actual payment, as proved separately. Measurable minimization, including ties, is derived. See L64.md for every P/E/U classification and source span. -/
theorem result_19_39_information_L64 :
    ∀ {Ω A B : Type*} [MeasurableSpace Ω] [Fintype A] [Fintype B] [Nonempty B] [Nonempty A]
    (μ : Measure Ω) (pay : A → B → ℝ)
    (p : Ω → {p : A → ℝ // FiniteDecision.Probability p})
    (_hp : ∀ a, Measurable (fun ω ↦ (p ω).val a)) (ε : ℝ),
    (∀ q : Ω → {q : B → ℝ // FiniteDecision.Probability q},
      (∀ b, Measurable (fun ω ↦ (q ω).val b)) →
      ∀ joint : Ω → A → B → ℝ,
        (∀ᵐ ω ∂μ, ∀ a b, joint ω a b = (p ω).val a * (q ω).val b) →
        ∀ᵐ ω ∂μ, value pay - ε ≤ ∑ a, ∑ b, joint ω a b * pay a b) ↔
      ∀ᵐ ω ∂μ, value pay - ε ≤ worst pay (p ω).val :=
  @Security.actual_information_test

/-- 19.39 SD29; L64. With m+1 actions, the exact candidate count is choose(Q+m,m), rounding TV is at most m/Q and enumeration loses at most R*m/Q. This includes the one-action case m=0. The normalized enumerated winner dominates every candidate. Tools.SecurityGrid exports these results to L81 without a Chapters import or a native-controller claim. See L64.md for every P/E/U classification and source span. -/
theorem result_19_39_grid_L64 :
    ∀ {m Q : ℕ} {B : Type*} [Fintype B] [Nonempty B]
    (pay : Fin (m + 1) → B → ℝ) (_hQ : 1 ≤ Q) (R : ℝ) (_hR : 0 ≤ R)
    (_oscillation : ∀ b a c, |pay a b - pay c b| ≤ R),
    Fintype.card (Grid m Q) = (Q+m).choose m ∧
      (∀ (p : Fin (m + 1) → ℝ) (_hp : FiniteDecision.Probability p),
        FiniteDecision.Probability (gridMixture (roundedGrid Q p _hp)) ∧
        tv (gridMixture (roundedGrid Q p _hp)) p ≤ (m : ℝ)/(Q : ℝ)) ∧
      FiniteDecision.Probability (gridMixture (enumerated (Q := Q) pay)) ∧
      (∀ g : Grid m Q, worst pay (gridMixture g) ≤
        worst pay (gridMixture (enumerated (Q := Q) pay))) ∧
      value pay - R*((m : ℝ)/(Q : ℝ)) ≤
        worst pay (gridMixture (enumerated (Q := Q) pay)) :=
  @Security.grid_security

/-- 19.39 SD30; L64. The supplied rational two-by-two table has value three quarters and its unique maximizing row distribution assigns one quarter to the first action. Every probability distribution is covered, not just a chosen parameterized optimizer. See L64.md for every P/E/U classification and source span. -/
theorem result_19_39_quarter_L64 :
    value quarterTable = (3/4 : ℝ) ∧
    ∀ p, FiniteDecision.Probability p →
      (worst quarterTable p = value quarterTable ↔ p = rowMixture (1/4)) :=
  @Security.quarter_solution

end
end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators Topology
open ContractPresentation ContractSupport ContractPerformance
universe u_1 u_2 u_3 u_4 u_5
local instance l73GroundProbability {Ω : Type u_1} [MeasurableSpace Ω] {N n : ℕ}
    {T : Type u_2} {Λ : Type u_3} {J : Type u_4} [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) : IsProbabilityMeasure E.ground.μ := E.ground.probability

/-- 19.42.1; L73. P: arbitrary original heterogeneous finite-role experiments, joint conditional ground, reference data, time windows and calibrated intended/other labels. E: the complete coupled coefficient, bracket, initial, defect, mode and read bounds, strict closure, reference first-event margins, unchanged material return functions and opposed reference labels. All prefixes and qualified actual performance responses are derived jointly with the finite failure bill. No actual tube or native winner is supplied. The retained loading may depend on state. See Chapters/L73.md for every binder and source span. U: none. -/
theorem result_19_42_1_L73 :
∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] (Role : Type u_5) [Fintype Role]
  (N n : Role → ℕ) (T : Role → Type u_2) (Λ : Role → Type u_3) (J : Role → Type u_4)
  [_inst_1 : ∀ r, Fintype (T r)] [_inst_2 : ∀ r, Fintype (Λ r)]
  [_inst_3 : ∀ r, Fintype (J r)]
  (E : (caseArg : Bool × Role) → StateExperiment Ω (N caseArg.2) (n caseArg.2)
    (T caseArg.2) (Λ caseArg.2) (J caseArg.2))
  {H : (caseArg : (Bool × Role)) → NNReal} (_hH : ∀ (caseArg : (Bool × Role)), H caseArg ≤ (E caseArg).horizon)
  (y : (caseArg : (Bool × Role)) → (a : Ω) → C(NNReal, MindState (Fin (N caseArg.2)) (n caseArg.2) (T caseArg.2) (Λ caseArg.2)))
  (_hadapt : ∀ (caseArg : (Bool × Role)), MeasureTheory.StronglyAdapted (E caseArg).ground.filtration fun t
    z => (y caseArg z) t)
  (g : (caseArg : (Bool × Role)) → (a : Ω) → (a : ℝ) → MindState (Fin (N caseArg.2)) (n caseArg.2) (T caseArg.2) (Λ caseArg.2))
  (hg : ∀ (caseArg : (Bool × Role)) (z : Ω), IntervalIntegrable (g caseArg z) MeasureTheory.volume 0 ↑(H
    caseArg))
  (v defect : (caseArg : (Bool × Role)) → (a : Ω) → C(↑(HorizonTime ↑(H caseArg)), MindState (Fin (N caseArg.2)) (n caseArg.2) (T caseArg.2) (Λ caseArg.2)))
  (f :
    (caseArg : (Bool × Role)) →
      (a : CoordinateIndex (Fin (N caseArg.2)) (n caseArg.2) (T caseArg.2) (Λ caseArg.2)) →
        (a : (J caseArg.2)) →
          ↥(MeasureTheory.Lp ℝ 2
              (ItoFiltration.predMeasure (E caseArg).ground.filtration (E caseArg).ground.μ (E
                caseArg).horizon)))
  (clearance : (caseArg : (Bool × Role)) → NNReal) (b Q : (caseArg : (Bool × Role)) → (a : CoordinateIndex (Fin (N caseArg.2)) (n caseArg.2)
    (T caseArg.2) (Λ caseArg.2)) → ℝ)
  {L entering mode comparison epsilon : (caseArg : (Bool × Role)) → ℝ} (_hL : ∀ (caseArg : (Bool × Role)), 0 ≤ L
    caseArg)
  (_he : ∀ (caseArg : (Bool × Role)), 0 ≤ entering caseArg) (_hm : ∀ (caseArg : (Bool × Role)), 0 ≤ mode caseArg)
  (_hc : ∀ (caseArg : (Bool × Role)), 0 ≤ comparison caseArg)
  (_hQ : ∀ (caseArg : (Bool × Role)) (c : CoordinateIndex (Fin (N caseArg.2)) (n caseArg.2) (T caseArg.2) (Λ caseArg.2)), 0 ≤ Q caseArg c)
  (_hb : ∀ (caseArg : (Bool × Role)) (c : CoordinateIndex (Fin (N caseArg.2)) (n caseArg.2) (T caseArg.2) (Λ caseArg.2)), 0 ≤ b caseArg c)
  (_hpos : ∀ (caseArg : (Bool × Role)) (c : CoordinateIndex (Fin (N caseArg.2)) (n caseArg.2) (T caseArg.2) (Λ caseArg.2)) (_a : Q caseArg c ≠ 0), 0 < b
    caseArg c)
  (cap : (caseArg : (Bool × Role)) → Set Ω) (_hcapm : ∀ (caseArg : (Bool × Role)), MeasurableSet (cap caseArg))
  (_hcap : ∀ (caseArg : (Bool × Role)), 1 - epsilon caseArg ≤ (E caseArg).ground.μ.real (cap caseArg))
  (_budget :
    ∀ (caseArg : (Bool × Role)) (z : Ω) (_a : z ∈ cap caseArg) (c : CoordinateIndex (Fin (N caseArg.2)) (n caseArg.2) (T caseArg.2) (Λ caseArg.2)),
      Transactions.comparisonBracket (E caseArg) (Transactions.coordinateRead c) (f caseArg c)
          (Transactions.comparisonExit (E caseArg) (y caseArg) (clearance caseArg)) (H caseArg) z ≤
        ENNReal.ofReal (Q caseArg c))
  (_href :
    ∀ (caseArg : (Bool × Role)) (z : Ω) (_a : z ∈ cap caseArg),
      reflectedForcing (NNReal.coe_nonneg (H caseArg)) mindFloor (g caseArg z) (hg caseArg z) ((y
        caseArg z) 0)
          (v caseArg z) =
        Transactions.referenceRestriction (H caseArg) (y caseArg z))
  (_hrefdriver :
    ∀ (caseArg : (Bool × Role)) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg)))
      (c : CoordinateIndex (Fin (N caseArg.2)) (n caseArg.2) (T caseArg.2) (Λ caseArg.2)),
      (v caseArg z) t c =
        ItoFiltration.itoVecCont (E caseArg).ground.brownian (E caseArg).horizon (f caseArg c) ⟨↑t,
          t.property.left⟩ z +
          (defect caseArg z) t c)
  (_hdefect :
    ∀ (caseArg : (Bool × Role)) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg))),
      ‖(defect caseArg z) t‖ ≤ comparison caseArg)
  (_hstart :
    ∀ (caseArg : (Bool × Role)) (z : Ω) (_a : z ∈ cap caseArg),
      ‖↑((E caseArg).supportHistory z).start - (y caseArg z) 0‖ ≤ entering caseArg)
  (_hmodes :
    ∀ (caseArg : (Bool × Role)) (z : Ω) (_a : z ∈ cap caseArg),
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
    ∀ (caseArg : (Bool × Role)) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg))),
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
    ∀ (caseArg : (Bool × Role)) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg))) (x :
      MindState (Fin (N caseArg.2)) (n caseArg.2) (T caseArg.2) (Λ caseArg.2))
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
    ∀ (caseArg : (Bool × Role)),
      Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode
        caseArg)
          (comparison caseArg) <
        ↑(clearance caseArg))
  (hyphys : ∀ (caseArg : (Bool × Role)) (z : Ω) (t : NNReal), PhysicalMindState ((y caseArg z) t))
  (K : (caseArg : (Bool × Role)) → ℕ) (guardMod scoreMod : (caseArg : (Bool × Role))
    → (a : Fin (N caseArg.2)) → ℝ)
  (_hgm : ∀ (caseArg : (Bool × Role)) (j : Fin (N caseArg.2)), 0 ≤ guardMod caseArg j)
  (_hsm : ∀ (caseArg : (Bool × Role)) (j : Fin (N caseArg.2)), 0 ≤ scoreMod caseArg j)
  (_guardLip :
    ∀ (caseArg : (Bool × Role)) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState (N caseArg.2) (n caseArg.2) (T caseArg.2) (Λ caseArg.2)) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin (N caseArg.2)),
      |(((E caseArg).supportHistory z).reads.guards false) x j -
            (((E caseArg).supportHistory z).reads.guards false)
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
        guardMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (_scoreLip :
    ∀ (caseArg : (Bool × Role)) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState (N caseArg.2) (n caseArg.2) (T caseArg.2) (Λ caseArg.2)) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin (N caseArg.2)),
      |(((E caseArg).supportHistory z).reads.scores false) x j -
            (((E caseArg).supportHistory z).reads.scores false)
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
        scoreMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (lo hi : (caseArg : (Bool × Role)) → (a : Ω) → (a : ℕ) → ℝ) (winner : (caseArg : (Bool × Role)) → (a : Ω) → (a :
    ℕ) → Fin (N caseArg.2))
  (_htimes :
    ∀ (caseArg : (Bool × Role)) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      0 ≤ lo caseArg z k ∧ lo caseArg z k ≤ hi caseArg z k ∧ hi caseArg z k ≤ ↑(H caseArg))
  (_hreleases :
    ∀ (caseArg : (Bool × Role)) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      Transactions.windowRelease (hi caseArg z) (((E caseArg).supportHistory z).pause false) k
        ≤ hi caseArg z k)
  (_before :
    ∀ (caseArg : (Bool × Role)) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg) (t : ℝ)
      (_a :
        t ∈
          Set.Ico (Transactions.windowRelease (lo caseArg z) (((E caseArg).supportHistory z).pause
            false) k)
            (lo caseArg z k))
      (j : Fin (N caseArg.2)),
      (((E caseArg).supportHistory z).reads.guards false) ⟨(y caseArg z) t.toNNReal, hyphys
        caseArg z t.toNNReal⟩
            j +
          guardMod caseArg j *
            Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
              (mode caseArg)
              (comparison caseArg) <
        0)
  (_qualifies :
    ∀ (caseArg : (Bool × Role)) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      guardMod caseArg (winner caseArg z k) *
          Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
            (mode caseArg)
            (comparison caseArg) ≤
        (((E caseArg).supportHistory z).reads.guards false)
          ⟨(y caseArg z) (hi caseArg z k).toNNReal, hyphys caseArg z (hi caseArg z k).toNNReal⟩
            (winner caseArg z k))
  (_dominates :
    ∀ (caseArg : (Bool × Role)) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg) (t : ℝ)
      (_a : t ∈ Set.Icc (lo caseArg z k) (hi caseArg z k)) (j : Fin (N caseArg.2)) (_a : j ≠ winner caseArg z
        k)
      (_eligible : 0 ≤ (((E caseArg).supportHistory z).reads.guards false)
          ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j +
        guardMod caseArg j * Transactions.transactionError (H caseArg) (L caseArg)
          (entering caseArg) ‖b caseArg‖ (mode caseArg) (comparison caseArg)),
      guardMod caseArg (winner caseArg z k) *
            Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
              (mode caseArg)
              (comparison caseArg) ≤
          (((E caseArg).supportHistory z).reads.guards false)
            ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ (winner caseArg z k) ∧
        (((E caseArg).supportHistory z).reads.scores false)
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j +
            scoreMod caseArg j *
              Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b
                caseArg‖ (mode caseArg)
                (comparison caseArg) <
          (((E caseArg).supportHistory z).reads.scores false)
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ (winner caseArg z k) -
            scoreMod caseArg (winner caseArg z k) *
              Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b
                caseArg‖ (mode caseArg)
                (comparison caseArg))
  (μ : Measure Ω) [IsProbabilityMeasure μ]
  (_hμ : ∀ q, (E q).ground.μ = μ)
  (_material : ∀ r t hist ω,
    (E (false,r)).mind.drift.reward ((E (false,r)).world.world t hist ω) =
      (E (true,r)).mind.drift.reward ((E (true,r)).world.world t hist ω))
  (intended other : (r : Role) → Fin (N r)) (_distinct : ∀ r, intended r ≠ other r)
  (_labels : ∀ arm r z, z ∈ cap (arm,r) → winner (arm,r) z (K (arm,r)) =
    if arm=true then intended r else other r),
  (∀ r t hist ω,
    (E (false,r)).mind.drift.reward ((E (false,r)).world.world t hist ω) =
      (E (true,r)).mind.drift.reward ((E (true,r)).world.world t hist ω)) ∧
  ∃ good : Set Ω, MeasurableSet good ∧
    1-(∑ q, min 1 (epsilon q+∑ j, Transactions.bracketPrice (b q j) (Q q j))) ≤ μ.real good ∧
    (∀ z ∈ good, ∀ q k, k ≤ K q →
      ∃ t ∈ Icc (lo q z k) (hi q z k),
        (E q).supportRecord (H q) false k z = (t,Sum.inl (winner q z k)) ∧
        0 ≤ ((E q).supportHistory z).reads.guards false
          (((E q).supportHistory z).realPath t) (winner q z k)) ∧
    (∀ z ∈ good, ∀ r,
      ((E (true,r)).supportRecord (H (true,r)) false (K (true,r)) z).2=Sum.inl (intended r) ∧
      ((E (!true,r)).supportRecord (H (!true,r)) false (K (!true,r)) z).2=Sum.inl (other r) ∧
      ((E (!true,r)).supportRecord (H (!true,r)) false (K (!true,r)) z).2≠Sum.inl (intended r)) := by
  intro Ω _ Role _ N n T Λ J _ _ _ E H hH y hadapt g hg v defect f clearance b Q L entering mode
    comparison epsilon hL he hm hc hQ hb hpos cap hcapm hcap budget href hrefdriver hdefect hstart
    hmodes hmode hlip hclose hyphys K guardMod scoreMod hgm hsm guardLip scoreLip lo hi winner
    htimes hreleases before qualifies dominates μ _ hμ material intended other distinct labels
  exact @ContractPerformance.presentation_comparison Ω _ Role _ N n T Λ J _ _ _ E H hH y hadapt g hg v defect f clearance b Q L entering mode
    comparison epsilon hL he hm hc hQ hb hpos cap hcapm hcap budget href hrefdriver hdefect hstart
    hmodes hmode hlip hclose hyphys K guardMod scoreMod hgm hsm guardLip scoreLip lo hi winner
    htimes hreleases before qualifies dominates μ _ hμ material intended other distinct true labels

/-- 19.42.2; L73. P: arbitrary original heterogeneous finite-role experiments, joint conditional ground, reference data, time windows and calibrated intended/other labels. E: the complete coupled coefficient, bracket, initial, defect, mode and read bounds, strict closure, reference first-event margins, unchanged material return functions and opposed reference labels. All prefixes and qualified actual performance responses are derived jointly with the finite failure bill. No actual tube or native winner is supplied. The retained loading may depend on state. See Chapters/L73.md for every binder and source span. U: none. -/
theorem result_19_42_2_L73 :
∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] (Role : Type u_5) [Fintype Role]
  (N n : Role → ℕ) (T : Role → Type u_2) (Λ : Role → Type u_3) (J : Role → Type u_4)
  [_inst_1 : ∀ r, Fintype (T r)] [_inst_2 : ∀ r, Fintype (Λ r)]
  [_inst_3 : ∀ r, Fintype (J r)]
  (E : (caseArg : Bool × Role) → StateExperiment Ω (N caseArg.2) (n caseArg.2)
    (T caseArg.2) (Λ caseArg.2) (J caseArg.2))
  {H : (caseArg : (Bool × Role)) → NNReal} (_hH : ∀ (caseArg : (Bool × Role)), H caseArg ≤ (E caseArg).horizon)
  (y : (caseArg : (Bool × Role)) → (a : Ω) → C(NNReal, MindState (Fin (N caseArg.2)) (n caseArg.2) (T caseArg.2) (Λ caseArg.2)))
  (_hadapt : ∀ (caseArg : (Bool × Role)), MeasureTheory.StronglyAdapted (E caseArg).ground.filtration fun t
    z => (y caseArg z) t)
  (g : (caseArg : (Bool × Role)) → (a : Ω) → (a : ℝ) → MindState (Fin (N caseArg.2)) (n caseArg.2) (T caseArg.2) (Λ caseArg.2))
  (hg : ∀ (caseArg : (Bool × Role)) (z : Ω), IntervalIntegrable (g caseArg z) MeasureTheory.volume 0 ↑(H
    caseArg))
  (v defect : (caseArg : (Bool × Role)) → (a : Ω) → C(↑(HorizonTime ↑(H caseArg)), MindState (Fin (N caseArg.2)) (n caseArg.2) (T caseArg.2) (Λ caseArg.2)))
  (f :
    (caseArg : (Bool × Role)) →
      (a : CoordinateIndex (Fin (N caseArg.2)) (n caseArg.2) (T caseArg.2) (Λ caseArg.2)) →
        (a : (J caseArg.2)) →
          ↥(MeasureTheory.Lp ℝ 2
              (ItoFiltration.predMeasure (E caseArg).ground.filtration (E caseArg).ground.μ (E
                caseArg).horizon)))
  (clearance : (caseArg : (Bool × Role)) → NNReal) (b Q : (caseArg : (Bool × Role)) → (a : CoordinateIndex (Fin (N caseArg.2)) (n caseArg.2)
    (T caseArg.2) (Λ caseArg.2)) → ℝ)
  {L entering mode comparison epsilon : (caseArg : (Bool × Role)) → ℝ} (_hL : ∀ (caseArg : (Bool × Role)), 0 ≤ L
    caseArg)
  (_he : ∀ (caseArg : (Bool × Role)), 0 ≤ entering caseArg) (_hm : ∀ (caseArg : (Bool × Role)), 0 ≤ mode caseArg)
  (_hc : ∀ (caseArg : (Bool × Role)), 0 ≤ comparison caseArg)
  (_hQ : ∀ (caseArg : (Bool × Role)) (c : CoordinateIndex (Fin (N caseArg.2)) (n caseArg.2) (T caseArg.2) (Λ caseArg.2)), 0 ≤ Q caseArg c)
  (_hb : ∀ (caseArg : (Bool × Role)) (c : CoordinateIndex (Fin (N caseArg.2)) (n caseArg.2) (T caseArg.2) (Λ caseArg.2)), 0 ≤ b caseArg c)
  (_hpos : ∀ (caseArg : (Bool × Role)) (c : CoordinateIndex (Fin (N caseArg.2)) (n caseArg.2) (T caseArg.2) (Λ caseArg.2)) (_a : Q caseArg c ≠ 0), 0 < b
    caseArg c)
  (cap : (caseArg : (Bool × Role)) → Set Ω) (_hcapm : ∀ (caseArg : (Bool × Role)), MeasurableSet (cap caseArg))
  (_hcap : ∀ (caseArg : (Bool × Role)), 1 - epsilon caseArg ≤ (E caseArg).ground.μ.real (cap caseArg))
  (_budget :
    ∀ (caseArg : (Bool × Role)) (z : Ω) (_a : z ∈ cap caseArg) (c : CoordinateIndex (Fin (N caseArg.2)) (n caseArg.2) (T caseArg.2) (Λ caseArg.2)),
      Transactions.comparisonBracket (E caseArg) (Transactions.coordinateRead c) (f caseArg c)
          (Transactions.comparisonExit (E caseArg) (y caseArg) (clearance caseArg)) (H caseArg) z ≤
        ENNReal.ofReal (Q caseArg c))
  (_href :
    ∀ (caseArg : (Bool × Role)) (z : Ω) (_a : z ∈ cap caseArg),
      reflectedForcing (NNReal.coe_nonneg (H caseArg)) mindFloor (g caseArg z) (hg caseArg z) ((y
        caseArg z) 0)
          (v caseArg z) =
        Transactions.referenceRestriction (H caseArg) (y caseArg z))
  (_hrefdriver :
    ∀ (caseArg : (Bool × Role)) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg)))
      (c : CoordinateIndex (Fin (N caseArg.2)) (n caseArg.2) (T caseArg.2) (Λ caseArg.2)),
      (v caseArg z) t c =
        ItoFiltration.itoVecCont (E caseArg).ground.brownian (E caseArg).horizon (f caseArg c) ⟨↑t,
          t.property.left⟩ z +
          (defect caseArg z) t c)
  (_hdefect :
    ∀ (caseArg : (Bool × Role)) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg))),
      ‖(defect caseArg z) t‖ ≤ comparison caseArg)
  (_hstart :
    ∀ (caseArg : (Bool × Role)) (z : Ω) (_a : z ∈ cap caseArg),
      ‖↑((E caseArg).supportHistory z).start - (y caseArg z) 0‖ ≤ entering caseArg)
  (_hmodes :
    ∀ (caseArg : (Bool × Role)) (z : Ω) (_a : z ∈ cap caseArg),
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
    ∀ (caseArg : (Bool × Role)) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg))),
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
    ∀ (caseArg : (Bool × Role)) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg))) (x :
      MindState (Fin (N caseArg.2)) (n caseArg.2) (T caseArg.2) (Λ caseArg.2))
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
    ∀ (caseArg : (Bool × Role)),
      Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode
        caseArg)
          (comparison caseArg) <
        ↑(clearance caseArg))
  (hyphys : ∀ (caseArg : (Bool × Role)) (z : Ω) (t : NNReal), PhysicalMindState ((y caseArg z) t))
  (K : (caseArg : (Bool × Role)) → ℕ) (guardMod scoreMod : (caseArg : (Bool × Role))
    → (a : Fin (N caseArg.2)) → ℝ)
  (_hgm : ∀ (caseArg : (Bool × Role)) (j : Fin (N caseArg.2)), 0 ≤ guardMod caseArg j)
  (_hsm : ∀ (caseArg : (Bool × Role)) (j : Fin (N caseArg.2)), 0 ≤ scoreMod caseArg j)
  (_guardLip :
    ∀ (caseArg : (Bool × Role)) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState (N caseArg.2) (n caseArg.2) (T caseArg.2) (Λ caseArg.2)) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin (N caseArg.2)),
      |(((E caseArg).supportHistory z).reads.guards false) x j -
            (((E caseArg).supportHistory z).reads.guards false)
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
        guardMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (_scoreLip :
    ∀ (caseArg : (Bool × Role)) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState (N caseArg.2) (n caseArg.2) (T caseArg.2) (Λ caseArg.2)) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin (N caseArg.2)),
      |(((E caseArg).supportHistory z).reads.scores false) x j -
            (((E caseArg).supportHistory z).reads.scores false)
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
        scoreMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (lo hi : (caseArg : (Bool × Role)) → (a : Ω) → (a : ℕ) → ℝ) (winner : (caseArg : (Bool × Role)) → (a : Ω) → (a :
    ℕ) → Fin (N caseArg.2))
  (_htimes :
    ∀ (caseArg : (Bool × Role)) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      0 ≤ lo caseArg z k ∧ lo caseArg z k ≤ hi caseArg z k ∧ hi caseArg z k ≤ ↑(H caseArg))
  (_hreleases :
    ∀ (caseArg : (Bool × Role)) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      Transactions.windowRelease (hi caseArg z) (((E caseArg).supportHistory z).pause false) k
        ≤ hi caseArg z k)
  (_before :
    ∀ (caseArg : (Bool × Role)) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg) (t : ℝ)
      (_a :
        t ∈
          Set.Ico (Transactions.windowRelease (lo caseArg z) (((E caseArg).supportHistory z).pause
            false) k)
            (lo caseArg z k))
      (j : Fin (N caseArg.2)),
      (((E caseArg).supportHistory z).reads.guards false) ⟨(y caseArg z) t.toNNReal, hyphys
        caseArg z t.toNNReal⟩
            j +
          guardMod caseArg j *
            Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
              (mode caseArg)
              (comparison caseArg) <
        0)
  (_qualifies :
    ∀ (caseArg : (Bool × Role)) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      guardMod caseArg (winner caseArg z k) *
          Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
            (mode caseArg)
            (comparison caseArg) ≤
        (((E caseArg).supportHistory z).reads.guards false)
          ⟨(y caseArg z) (hi caseArg z k).toNNReal, hyphys caseArg z (hi caseArg z k).toNNReal⟩
            (winner caseArg z k))
  (_dominates :
    ∀ (caseArg : (Bool × Role)) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg) (t : ℝ)
      (_a : t ∈ Set.Icc (lo caseArg z k) (hi caseArg z k)) (j : Fin (N caseArg.2)) (_a : j ≠ winner caseArg z
        k)
      (_eligible : 0 ≤ (((E caseArg).supportHistory z).reads.guards false)
          ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j +
        guardMod caseArg j * Transactions.transactionError (H caseArg) (L caseArg)
          (entering caseArg) ‖b caseArg‖ (mode caseArg) (comparison caseArg)),
      guardMod caseArg (winner caseArg z k) *
            Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
              (mode caseArg)
              (comparison caseArg) ≤
          (((E caseArg).supportHistory z).reads.guards false)
            ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ (winner caseArg z k) ∧
        (((E caseArg).supportHistory z).reads.scores false)
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j +
            scoreMod caseArg j *
              Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b
                caseArg‖ (mode caseArg)
                (comparison caseArg) <
          (((E caseArg).supportHistory z).reads.scores false)
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ (winner caseArg z k) -
            scoreMod caseArg (winner caseArg z k) *
              Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b
                caseArg‖ (mode caseArg)
                (comparison caseArg))
  (μ : Measure Ω) [IsProbabilityMeasure μ]
  (_hμ : ∀ q, (E q).ground.μ = μ)
  (_material : ∀ r t hist ω,
    (E (false,r)).mind.drift.reward ((E (false,r)).world.world t hist ω) =
      (E (true,r)).mind.drift.reward ((E (true,r)).world.world t hist ω))
  (intended other : (r : Role) → Fin (N r)) (_distinct : ∀ r, intended r ≠ other r)
  (_labels : ∀ arm r z, z ∈ cap (arm,r) → winner (arm,r) z (K (arm,r)) =
    if arm=false then intended r else other r),
  (∀ r t hist ω,
    (E (false,r)).mind.drift.reward ((E (false,r)).world.world t hist ω) =
      (E (true,r)).mind.drift.reward ((E (true,r)).world.world t hist ω)) ∧
  ∃ good : Set Ω, MeasurableSet good ∧
    1-(∑ q, min 1 (epsilon q+∑ j, Transactions.bracketPrice (b q j) (Q q j))) ≤ μ.real good ∧
    (∀ z ∈ good, ∀ q k, k ≤ K q →
      ∃ t ∈ Icc (lo q z k) (hi q z k),
        (E q).supportRecord (H q) false k z = (t,Sum.inl (winner q z k)) ∧
        0 ≤ ((E q).supportHistory z).reads.guards false
          (((E q).supportHistory z).realPath t) (winner q z k)) ∧
    (∀ z ∈ good, ∀ r,
      ((E (false,r)).supportRecord (H (false,r)) false (K (false,r)) z).2=Sum.inl (intended r) ∧
      ((E (!false,r)).supportRecord (H (!false,r)) false (K (!false,r)) z).2=Sum.inl (other r) ∧
      ((E (!false,r)).supportRecord (H (!false,r)) false (K (!false,r)) z).2≠Sum.inl (intended r)) := by
  intro Ω _ Role _ N n T Λ J _ _ _ E H hH y hadapt g hg v defect f clearance b Q L entering mode
    comparison epsilon hL he hm hc hQ hb hpos cap hcapm hcap budget href hrefdriver hdefect hstart
    hmodes hmode hlip hclose hyphys K guardMod scoreMod hgm hsm guardLip scoreLip lo hi winner
    htimes hreleases before qualifies dominates μ _ hμ material intended other distinct labels
  exact @ContractPerformance.presentation_comparison Ω _ Role _ N n T Λ J _ _ _ E H hH y hadapt g hg v defect f clearance b Q L entering mode
    comparison epsilon hL he hm hc hQ hb hpos cap hcapm hcap budget href hrefdriver hdefect hstart
    hmodes hmode hlip hclose hyphys K guardMod scoreMod hgm hsm guardLip scoreLip lo hi winner
    htimes hreleases before qualifies dominates μ _ hμ material intended other distinct false labels

/-- 19.42.5; L73. P: Ω, measurable structure, completed ground and ε>0. E: ε at most 10^-7. This reuses the exact 17.15 fixed family, including both native races, all eight unaware carriers, moving unequal-rate values, nonconstant gain, both relation writers, full returned continuation and the common tail bound. See Chapters/L73.md for the complete binder and source inventory. U: none. -/
theorem result_19_42_5_L73
    {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1/10000000)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    (∀ mark b, presentation false false mark (if b=(0:Fin 2) then 10 else 11) =
      presentation false true mark (if b=0 then 10 else 11)) ∧
    (∀ (s t : PhysicalState 12 2 Unit Unit) (i : Fin 12),
      mindActivity s.val i=mindActivity t.val i → mindValue s.val i=mindValue t.val i →
      (mind ε).reads.scores false s i=(mind ε).reads.scores false t i) ∧
    360*Real.exp (-(1/(6*ε^2))) < (1/4:ℝ) ∧
    ∃ good : Set Ω, MeasurableSet good ∧
      1-360*Real.exp (-(1/(6*ε^2))) ≤ G.μ.real good ∧
      ∀ ω ∈ good, ∀ expanded : Bool,
        let E := experiment ε hε false expanded G hG
        E.supportRecord 3 false 0 ω = (0,Sum.inl (favored false)) ∧
        E.supportRecord 3 true 0 ω = (0,Sum.inl (favored false)) ∧
        E.supportRecord 3 false 1 ω = (horizon,Sum.inl (winner false expanded)) ∧
        (∀ t ∈ Icc (0:ℝ) horizon, ∀ i : Fin 12, 2 ≤ i.val → i.val < 10 →
          mindActivity ((E.supportHistory ω).state t) i < E.mind.reads.awarenessBar) ∧
        (∀ t ∈ Icc (0:ℝ) horizon,
          E.mind.reads.awarenessBar < mindActivity ((E.supportHistory ω).state t) (favored false) ∧
          E.mind.reads.attentionBar < (E.supportHistory ω).reads.scores true
            ((E.supportHistory ω).realPath t) (favored false)) :=
  ContractPresentation.complete_family ε hε hsmall false G hG

/-- 19.42.7; L73. P: Ω, measurable structure, positive ε and completed ground. E: source hsmall. The neutral elaboration changes actual assent yet the explicit opposite task contingencies share a complete native continuation. Their arbitrary measurable records and common Markov continuations have identical laws and half binary risk. The required contrary response fails on the proved event. See Chapters/L73.md for the complete binder and source inventory. U: none. -/
theorem result_19_42_7_L73
    {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1/10000000)
    (G : EquationGround Ω ContractPresentation.Coord) (hG : CompletedEquationGround G) :
    (∀ mark b, ContractPresentation.presentation false false mark (if b=(0:Fin 2) then 10 else 11) =
      ContractPresentation.presentation false true mark (if b=0 then 10 else 11)) ∧
    (∃ good : Set Ω, MeasurableSet good ∧
      1-360*Real.exp (-(1/(6*ε^2))) ≤ G.μ.real good ∧
      ∀ ω ∈ good,
        (ContractPresentation.experiment ε hε false false G hG).supportRecord 3 false 1 ω =
          (ContractPresentation.horizon,Sum.inl 1) ∧
        (ContractPresentation.experiment ε hε false true G hG).supportRecord 3 false 1 ω =
          (ContractPresentation.horizon,Sum.inl 0)) ∧
    (let E := fun (_χ : Bool) ↦ ContractPresentation.experiment ε hε false true G hG
     let required := fun χ : Bool ↦ if χ then (1 : Fin 12) else 0
     (∃ good : Set Ω, MeasurableSet good ∧
      1-360*Real.exp (-(1/(6*ε^2))) ≤ G.μ.real good ∧
      ∀ ω ∈ good, ∀ χ,
        (E χ).supportRecord 3 false 0 ω=(0,Sum.inl 0) ∧
        (E χ).supportRecord 3 false 1 ω=(ContractPresentation.horizon,Sum.inl 0) ∧
        (χ=true → ((E χ).supportRecord 3 false 1 ω).2 ≠ Sum.inl (required χ))) ∧
     (∀ {R Y : Type*} [MeasurableSpace R] [MeasurableSpace Y]
      (record : Ω → R) (_hr : Measurable record) (κ : Kernel R Y) [IsMarkovKernel κ]
      (A : Set Y), MeasurableSet A →
      let Q := fun χ : Bool ↦ (E χ).ground.μ.map record
      Page.binaryRisk (κ ∘ₘ Q false) (κ ∘ₘ Q true) A=(1/2:ℝ))) :=
  ContractPerformance.neutral_counterpair ε hε hsmall G hG

/-- 19.42.8; L73. P: Ω, measurable structure, positive ε and completed ground. E: source hsmall. Two actual accepting signatures occur at zero and log 16 in both opposite task contingencies. The required contrary performance fails; any measurable complete record followed by a common Markov continuation has half binary risk. See Chapters/L73.md for the complete binder and source inventory. U: none. -/
theorem result_19_42_8_L73
    {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1/10000000)
    (G : EquationGround Ω ContractPresentation.Coord) (hG : CompletedEquationGround G) :
    let E := fun (_χ : Bool) ↦ ContractPresentation.experiment ε hε false true G hG
    let required := fun χ : Bool ↦ if χ then (1 : Fin 12) else 0
    (∃ good : Set Ω, MeasurableSet good ∧
      1-360*Real.exp (-(1/(6*ε^2))) ≤ G.μ.real good ∧
      ∀ ω ∈ good, ∀ χ,
        (E χ).supportRecord 3 false 0 ω=(0,Sum.inl 0) ∧
        (E χ).supportRecord 3 false 1 ω=(ContractPresentation.horizon,Sum.inl 0) ∧
        (χ=true → ((E χ).supportRecord 3 false 1 ω).2 ≠ Sum.inl (required χ))) ∧
    (∀ {R Y : Type*} [MeasurableSpace R] [MeasurableSpace Y]
      (record : Ω → R) (_hr : Measurable record) (κ : Kernel R Y) [IsMarkovKernel κ]
      (A : Set Y), MeasurableSet A →
      let Q := fun χ : Bool ↦ (E χ).ground.μ.map record
      Page.binaryRisk (κ ∘ₘ Q false) (κ ∘ₘ Q true) A=(1/2:ℝ)) :=
  ContractPerformance.signature_counterpair ε hε hsmall G hG

/-- 19.42.9; L73. P: arbitrary original heterogeneous role experiments, measurable role records and decoders, external required labels, calibrated native response meanings, horizons and response slots. E: nonnegative post-message times and the actual-response record factorization; neither asserts correctness. Actual implemented errors obey the total-variation lower bound, and each achieved native response is qualified after its own writes. Zero-error success additionally entails separation along every record-confusability chain. Success is a logical antecedent of that necessary condition, not a supplied construction. See Chapters/L73.md for the complete binder and source inventory. U: none. -/
theorem result_19_42_9_L73
    {Ω C Role D : Type*} [MeasurableSpace Ω]
    {R : Role → Type*} [∀ r, MeasurableSpace (R r)]
    [MeasurableSpace D] [MeasurableSingletonClass D]
    {N n : Role → ℕ} {T Λ J : Role → Type*}
    [∀ r, Fintype (T r)] [∀ r, Fintype (Λ r)] [∀ r, Fintype (J r)]
    (E : C → (r : Role) → StateExperiment Ω (N r) (n r) (T r) (Λ r) (J r))
    (H : C → Role → ℝ≥0) (K : C → Role → ℕ) (after : C → Role → ℝ)
    (hafter : ∀ c r, 0 ≤ after c r) (required : C → D)
    (response : (r : Role) → C → Fin (N r))
    (meaning : (r : Role) → Fin (N r) ⊕ Unit → D)
    (calibrated : ∀ c r, meaning r (Sum.inl (response r c))=required c)
    (record : C → (r : Role) → Ω → R r) (hrecord : ∀ c r, Measurable (record c r))
    (decode : (r : Role) → R r → D) (hdecode : ∀ r, Measurable (decode r))
    (implemented : ∀ c r, ∀ᵐ ω ∂(E c r).ground.μ,
      decode r (record c r ω)=meaning r (((E c r).supportRecord (H c r) false (K c r) ω).2)) :
    (∀ a b r, required a ≠ required b →
      1-Page.totalVariation ((E a r).ground.μ.map (record a r))
        ((E b r).ground.μ.map (record b r)) ≤
      (E a r).ground.μ.real {ω | meaning r (((E a r).supportRecord (H a r) false (K a r) ω).2) ≠ required a}+
      (E b r).ground.μ.real {ω | meaning r (((E b r).supportRecord (H b r) false (K b r) ω).2) ≠ required b}) ∧
    (∀ c r ω t, t ∈ Icc (after c r) (H c r : ℝ) →
      (E c r).supportRecord (H c r) false (K c r) ω=(t,Sum.inl (response r c)) →
      0 ≤ ((E c r).supportHistory ω).reads.guards false
        (((E c r).supportHistory ω).realPath t) (response r c) ∧
      ∀ j : CoordinateIndex (Fin (N r)) (n r) (T r) (Λ r), mindFloor j=false →
        ((E c r).supportHistory ω).state t j-((E c r).supportHistory ω).state 0 j =
          (∫ s in (0:ℝ)..t, assembledDrift ((E c r).supportHistory ω).data
            (((E c r).supportHistory ω).input s) (((E c r).supportHistory ω).pulse s)
            (((E c r).supportHistory ω).state s) j)+
          (((E c r).supportHistory ω).driver t.toNNReal j-
            ((E c r).supportHistory ω).driver 0 j)) ∧
    ((∀ c r, ∀ᵐ ω ∂(E c r).ground.μ, ∃ t ∈ Icc (after c r) (H c r : ℝ),
      (E c r).supportRecord (H c r) false (K c r) ω=(t,Sum.inl (response r c))) →
    (∀ a b, Relation.ReflTransGen
        (fun c c' ↦ ∃ r, ¬((E c r).ground.μ.map (record c r)) ⟂ₘ
          ((E c' r).ground.μ.map (record c' r))) a b → required a=required b) ∧
    (∀ c r, ∀ᵐ ω ∂(E c r).ground.μ,
      ∃ t ∈ Icc (after c r) (H c r : ℝ),
        (E c r).supportRecord (H c r) false (K c r) ω=(t,Sum.inl (response r c)) ∧
        0 ≤ ((E c r).supportHistory ω).reads.guards false
          (((E c r).supportHistory ω).realPath t) (response r c) ∧
        ∀ j : CoordinateIndex (Fin (N r)) (n r) (T r) (Λ r), mindFloor j=false →
          ((E c r).supportHistory ω).state t j-((E c r).supportHistory ω).state 0 j =
            (∫ s in (0:ℝ)..t, assembledDrift ((E c r).supportHistory ω).data
              (((E c r).supportHistory ω).input s) (((E c r).supportHistory ω).pulse s)
              (((E c r).supportHistory ω).state s) j)+
            (((E c r).supportHistory ω).driver t.toNNReal j-
              ((E c r).supportHistory ω).driver 0 j))) :=
  ContractPerformance.necessary_for_performance E H K after hafter required response meaning calibrated record hrecord decode hdecode implemented

end
end MindFormal
