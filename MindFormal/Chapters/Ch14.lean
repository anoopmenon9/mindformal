import MindFormal.Chapters.Ch14.ObservedQuotient
import MindFormal.Chapters.Ch14.SuffixTests
import MindFormal.Chapters.Ch14.CoarsenedPrediction
import MindFormal.Chapters.Ch14.RecordTotalVariation
import MindFormal.Chapters.Ch14.ReceptionExtension.NewInput
import MindFormal.Chapters.Ch14.LotteryRepresentation.Cases
import MindFormal.Chapters.Ch14.ChanceNative
import MindFormal.Chapters.Ch14.NumeralRoutes
import MindFormal.Chapters.Ch13.Utility
import MindFormal.Chapters.Ch14.ClassicalUniqueness
import MindFormal.Chapters.Ch14.ExpectedUtility
import MindFormal.Chapters.Ch14.HeldMargin
import MindFormal.Chapters.Ch14.Identification
import MindFormal.Chapters.Ch14.Margin
import MindFormal.Chapters.Ch14.ProtocolTransports
import MindFormal.Chapters.Ch14.Ranking
import MindFormal.Chapters.Ch14.Transports
import MindFormal.Run.ReadRecalibration
import MindFormal.Run.UnitTransport
import MindFormal.Run.ValueUnits
import MindFormal.Tools.Afriat
import MindFormal.Tools.AfriatEnvelope
import MindTag
import MindFormal.Chapters.Ch14.ActivityIdentification
import MindFormal.Chapters.Ch14.ActIdentification
import MindFormal.Chapters.Ch14.ChanceCycle
import MindFormal.Chapters.Ch14.ChanceRoutes
import MindFormal.Chapters.Ch14.RefreshStreamLimit
import MindFormal.Chapters.Ch14.RV1Completion.Records
import MindFormal.Chapters.Ch14.RV1Completion.Calibration
import MindFormal.Chapters.Ch14.RV1Completion.Anchors
import MindFormal.Chapters.Ch14.RV1Completion.NativeLimits
import MindFormal.Chapters.Ch14.GroupsTrade.FiniteOwner
import MindFormal.Chapters.Ch14.GroupsTrade.PreparedConsumer
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Chapter 14: L31 statements and readings. Existing proofs are applied unchanged.
New clause tags await an independent reader; entry-only tags state their narrower scope. -/
namespace MindFormal
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal BigOperators
universe u_1 u_2 u_3 u_4 u_5 u_6 u_7 u_8

/-- 08.28; ORDER L31. C is a specified common candidate class of protocol-indexed existing
experiments; each candidate's sameMind condition fixes one instance across protocols. kappa is
the candidate-independent observation kernel per protocol, law the full observed law family,
read the requested representation quantity and r its candidate value. Membership is exactly
existence of a compatible admitted family giving every law; a total set-theoretic recovery
exists iff each fiber is a subsingleton (Nonempty Read only totalizes off-image recovery). Both
complete timed native clocks are observed before the kernel. No measurable estimator or
finite-sample recovery is asserted. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`,
`T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `P`, `Y`, `_inst_4`, `Read`, `C`, `κ`, `law`,
`read`, `r`, `_inst_extra_13`. Existing proof: RevealedChoice.mem_identifiedSet,
RevealedChoice.native_identification. -/
@[clause "08.28" 1]
theorem result_08_28_identified_set :
    (∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] {P : Type u_5}
      {Y : P → Type u_6} [_inst_4 : (p : P) → MeasurableSpace (Y p)] {Read : Type u_7}
      (C : Set (P → MindFormal.StateExperiment Ω N n T Λ J))
      (κ : (p : P) → ProbabilityTheory.Kernel (Bool → ℕ → MindFormal.ActionSlot (Fin N)) (Y p))
      (law : (p : P) → MeasureTheory.Measure (Y p)) (read : (P → MindFormal.StateExperiment Ω N n T Λ J) → Read) (r : Read),
      r ∈ MindFormal.RevealedChoice.identifiedSet C κ law read ↔
        ∃ e ∈ C,
          MindFormal.RevealedChoice.sameMind e ∧
            (∀ (p : P), MindFormal.RevealedChoice.observedLaw (e p) (κ p) = law p) ∧ read e = r) ∧
    (∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] {P : Type u_5}
      {Y : P → Type u_6} [_inst_4 : (p : P) → MeasurableSpace (Y p)] {Read : Type u_7} [_inst_extra_13 : Nonempty Read]
      (C : Set (P → MindFormal.StateExperiment Ω N n T Λ J))
      (κ : (p : P) → ProbabilityTheory.Kernel (Bool → ℕ → MindFormal.ActionSlot (Fin N)) (Y p))
      (read : (P → MindFormal.StateExperiment Ω N n T Λ J) → Read),
      (∃ (recover : ((p : P) → MeasureTheory.Measure (Y p)) → Read),
          ∀ e ∈ C, MindFormal.RevealedChoice.sameMind e → recover (MindFormal.RevealedChoice.familyLaw e κ) = read e) ↔
        ∀ (law : (p : P) → MeasureTheory.Measure (Y p)), (MindFormal.RevealedChoice.identifiedSet C κ law read).Subsingleton) :=
  ⟨@MindFormal.RevealedChoice.mem_identifiedSet, @MindFormal.RevealedChoice.native_identification⟩

/-- 08.28; ORDER L31. E is any original own-noise experiment and a,ha any positive scalar unit. The
independent image experiment has W scaled by a, values by its inverse and unchanged
activities/traces, with both full timed records equal almost surely through each contained
horizon. The protocol conjunct takes e,hm with one common instance and arbitrary fixed
observation kernels kappa, deriving the sameMind property and every protocol law equality. Full
state-dependent joint loading and responsive world are transported. The standing ordinary floor
is retained; this does not extend 07.2 to extra boundaries. Named parameters and hypotheses:
`Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `a`, `ha`, `P`,
`Y`, `_inst_4`, `e`, `_hm`, `κ`. Existing proof: UnitTransport.own_fields,
UnitTransport.own_records, RevealedChoice.scalar_family. -/
@[clause "08.28" 4]
theorem result_08_28_scalar_protocols :
    (∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (a : ℝ) (ha : OfNat.ofNat 0 < a),
      ∀ᵐ (ω : Ω) ∂E.ground.μ,
        ∀ t ≤ E.horizon,
          have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
          have G' : MindFormal.PhysicalGlobalData N n T Λ := (MindFormal.UnitTransport.experiment E a ha).supportHistory ω;
          (∀ (i : Fin N), G'.x t.toReal i = G.x t.toReal i) ∧
            (∀ (i : Fin N), G'.r t.toReal i = G.r t.toReal i) ∧
              (∀ (i j : Fin N), G'.W t.toReal i j = a * G.W t.toReal i j) ∧
                ∀ (i : Fin N), G'.v t.toReal i = a⁻¹ • G.v t.toReal i) ∧
    (∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (a : ℝ) (ha : OfNat.ofNat 0 < a),
      ∀ᵐ (ω : Ω) ∂E.ground.μ,
        ∀ H ≤ E.horizon,
          ∀ (c : Bool) (k : ℕ), (MindFormal.UnitTransport.experiment E a ha).supportRecord H c k ω = E.supportRecord H c k ω) ∧
    (∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} {P : Type u_5} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      {Y : P → Type u_6} [_inst_4 : (p : P) → MeasurableSpace (Y p)] (e : P → MindFormal.StateExperiment Ω N n T Λ J)
      (_hm : MindFormal.RevealedChoice.sameMind e) (a : ℝ) (ha : OfNat.ofNat 0 < a)
      (κ : (p : P) → ProbabilityTheory.Kernel (Bool → ℕ → MindFormal.ActionSlot (Fin N)) (Y p)),
      (MindFormal.RevealedChoice.sameMind fun (p : P) => MindFormal.UnitTransport.experiment (e p) a ha) ∧
        MindFormal.RevealedChoice.familyLaw (fun (p : P) => MindFormal.UnitTransport.experiment (e p) a ha) κ =
          MindFormal.RevealedChoice.familyLaw e κ) :=
  ⟨@MindFormal.UnitTransport.own_fields, @MindFormal.UnitTransport.own_records, @MindFormal.RevealedChoice.scalar_family⟩

/-- 08.28; ORDER L31. E is any original own-noise experiment; h,hh give a positive unit for each
value kind. The independently constructed image has the specified transformed bank and unchanged
activity/traces and both timed native records through the horizon. e,hm,kappa specify the
same-instance protocol family and fixed observation kernels, whose laws agree. Every own
loading/cross-loading and the actual gain remain; no constant-noise assumption is made. Named
parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`,
`_inst_3`, `E`, `h`, `hh`, `P`, `Y`, `_inst_4`, `e`, `_hm`, `κ`. Existing proof:
ValueUnits.own_fields, ValueUnits.own_records, RevealedChoice.value_family. -/
@[clause "08.28" 5]
theorem result_08_28_value_protocols :
    (∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2} {Λ : Type u_3}
      {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (h : Fin n → ℝ) (hh : ∀ (b : Fin n), OfNat.ofNat 0 < h b),
      ∀ᵐ (ω : Ω) ∂E.ground.μ,
        ∀ t ≤ E.horizon,
          have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
          have G' : MindFormal.PhysicalGlobalData N n T Λ := (MindFormal.ValueUnits.experiment E h hh).supportHistory ω;
          (∀ (i : Fin N), G'.x t.toReal i = G.x t.toReal i) ∧
            (∀ (i : Fin N), G'.r t.toReal i = G.r t.toReal i) ∧
              G'.W t.toReal = G.W t.toReal ∧
                ∀ (i : Fin N), G'.v t.toReal i = MindFormal.ValueUnits.values h (G.v t.toReal i)) ∧
    (∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2} {Λ : Type u_3}
      {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (h : Fin n → ℝ) (hh : ∀ (b : Fin n), OfNat.ofNat 0 < h b),
      ∀ᵐ (ω : Ω) ∂E.ground.μ,
        ∀ H ≤ E.horizon,
          ∀ (c : Bool) (k : ℕ), (MindFormal.ValueUnits.experiment E h hh).supportRecord H c k ω = E.supportRecord H c k ω) ∧
    (∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} {P : Type u_5} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      {Y : P → Type u_6} [_inst_4 : (p : P) → MeasurableSpace (Y p)] (e : P → MindFormal.StateExperiment Ω N n T Λ J)
      (_hm : MindFormal.RevealedChoice.sameMind e) (h : Fin n → ℝ) (hh : ∀ (b : Fin n), OfNat.ofNat 0 < h b)
      (κ : (p : P) → ProbabilityTheory.Kernel (Bool → ℕ → MindFormal.ActionSlot (Fin N)) (Y p)),
      (MindFormal.RevealedChoice.sameMind fun (p : P) => MindFormal.ValueUnits.experiment (e p) h hh) ∧
        MindFormal.RevealedChoice.familyLaw (fun (p : P) => MindFormal.ValueUnits.experiment (e p) h hh) κ =
          MindFormal.RevealedChoice.familyLaw e κ) :=
  ⟨@MindFormal.ValueUnits.own_fields, @MindFormal.ValueUnits.own_records, @MindFormal.RevealedChoice.value_family⟩

/-- 08.28; ORDER L31. E or the coherent family e,hm supplies the admitted experiment. hO,hY and
hOm,hYm are strictly increasing read maps. hOL,hYL,hOB,hYB,hOG,hYG are exactly the local,
bounded-ball and growth admission holds on the composed reads (per protocol where appropriate).
kappa is any fixed observation-kernel family. The independent images preserve both complete
timed native records and the family laws under the original responsive world. These are P/E
hypotheses, not supplied proof steps; arbitrary increasing inadmissible compositions are not
asserted. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`,
`_inst_2`, `_inst_3`, `E`, `hO`, `hY`, `hOm`, `hYm`, `hOL`, `hYL`, `hOB`, `hYB`, `hOG`, `hYG`,
`P`, `Y`, `_inst_4`, `e`, `_hm`, `κ`. Existing proof: ReadRecalibration.own_records,
RevealedChoice.recalibration_family. -/
@[clause "08.28" 6]
theorem result_08_28_read_protocols :
    (∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (hO hY : ℝ → ℝ) (hOm : StrictMono hO) (hYm : StrictMono hY)
      (hOL : LocallyLipschitz (hO ∘ DFunLike.coe E.mind.reads.output))
      (hYL : LocallyLipschitz (hY ∘ DFunLike.coe E.mind.reads.attention))
      (hOB :
        ∀ (R : ℝ),
          OfNat.ofNat 0 ≤ R →
            ∃ (K : NNReal),
              LipschitzOnWith K (hO ∘ DFunLike.coe E.mind.reads.output) {z : MindFormal.NativeReadState n T | ‖z.val‖ ≤ R})
      (hYB :
        ∀ (R : ℝ),
          OfNat.ofNat 0 ≤ R →
            ∃ (K : NNReal),
              LipschitzOnWith K (hY ∘ DFunLike.coe E.mind.reads.attention)
                {z : MindFormal.NativeReadState n T | ‖z.val‖ ≤ R})
      (hOG :
        ∃ (K : ℝ),
          OfNat.ofNat 0 ≤ K ∧
            ∀ (z : MindFormal.NativeReadState n T),
              |hO (DFunLike.coe E.mind.reads.output z)| ≤ K * (OfNat.ofNat 1 + ‖z.val‖))
      (hYG :
        ∃ (K : ℝ),
          OfNat.ofNat 0 ≤ K ∧
            ∀ (z : MindFormal.NativeReadState n T),
              |hY (DFunLike.coe E.mind.reads.attention z)| ≤ K * (OfNat.ofNat 1 + ‖z.val‖)),
      ∀ᵐ (ω : Ω) ∂E.ground.μ,
        ∀ H ≤ E.horizon,
          ∀ (c : Bool) (k : ℕ),
            (MindFormal.ReadRecalibration.experiment E hO hY hOm hYm hOL hYL hOB hYB hOG hYG).supportRecord H c k ω =
              E.supportRecord H c k ω) ∧
    (∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} {P : Type u_5} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      {Y : P → Type u_6} [_inst_4 : (p : P) → MeasurableSpace (Y p)] (e : P → MindFormal.StateExperiment Ω N n T Λ J)
      (hO hY : ℝ → ℝ) (hOm : StrictMono hO) (hYm : StrictMono hY)
      (hOL : ∀ (p : P), LocallyLipschitz (hO ∘ DFunLike.coe (e p).mind.reads.output))
      (hYL : ∀ (p : P), LocallyLipschitz (hY ∘ DFunLike.coe (e p).mind.reads.attention))
      (hOB :
        ∀ (p : P) (R : ℝ),
          OfNat.ofNat 0 ≤ R →
            ∃ (K : NNReal),
              LipschitzOnWith K (hO ∘ DFunLike.coe (e p).mind.reads.output)
                {z : MindFormal.NativeReadState n T | ‖z.val‖ ≤ R})
      (hYB :
        ∀ (p : P) (R : ℝ),
          OfNat.ofNat 0 ≤ R →
            ∃ (K : NNReal),
              LipschitzOnWith K (hY ∘ DFunLike.coe (e p).mind.reads.attention)
                {z : MindFormal.NativeReadState n T | ‖z.val‖ ≤ R})
      (hOG :
        ∀ (p : P),
          ∃ (K : ℝ),
            OfNat.ofNat 0 ≤ K ∧
              ∀ (z : MindFormal.NativeReadState n T),
                |hO (DFunLike.coe (e p).mind.reads.output z)| ≤ K * (OfNat.ofNat 1 + ‖z.val‖))
      (hYG :
        ∀ (p : P),
          ∃ (K : ℝ),
            OfNat.ofNat 0 ≤ K ∧
              ∀ (z : MindFormal.NativeReadState n T),
                |hY (DFunLike.coe (e p).mind.reads.attention z)| ≤ K * (OfNat.ofNat 1 + ‖z.val‖))
      (_hm : MindFormal.RevealedChoice.sameMind e)
      (κ : (p : P) → ProbabilityTheory.Kernel (Bool → ℕ → MindFormal.ActionSlot (Fin N)) (Y p)),
      (MindFormal.RevealedChoice.sameMind fun (p : P) =>
          MindFormal.ReadRecalibration.experiment (e p) hO hY hOm hYm (hOL p) (hYL p) (hOB p) (hYB p) (hOG p) (hYG p)) ∧
        MindFormal.RevealedChoice.familyLaw
            (fun (p : P) =>
              MindFormal.ReadRecalibration.experiment (e p) hO hY hOm hYm (hOL p) (hYL p) (hOB p) (hYB p) (hOG p) (hYG p))
            κ =
          MindFormal.RevealedChoice.familyLaw e κ) :=
  ⟨@MindFormal.ReadRecalibration.own_records, @MindFormal.RevealedChoice.recalibration_family⟩

/-- 08.28; ORDER L31. menu and rho are the finite held co-occurrence menus and full ratios in
WithTop reals, including infinity. A common ranking respecting every tie and strict ratio
comparison exists iff the tie/strict quotient test passes. This is the declared full held
ordering, not merely a reported-winner fit. Named parameters and hypotheses: `I`, `M`,
`_inst_extra_2`, `menu`, `ρ`. Existing proof: RevealedChoice.ratio_ranking_iff. -/
@[clause "08.28" 8]
theorem result_08_28_ratio_ranking
    {I : Type u_1} {M : Type u_2} [_inst_extra_2 : Finite I] (menu : M → Finset I)
      (ρ : M → I → WithTop ℝ) :
    (∃ (u : I → ℝ), ∀ (m : M), ∀ i ∈ menu m, ∀ j ∈ menu m, (ρ m i = ρ m j → u i = u j) ∧ (ρ m i < ρ m j → u j < u i)) ↔
        MindFormal.FiniteOrder.TieTest (MindFormal.RevealedChoice.ratioTie menu ρ)
          (MindFormal.RevealedChoice.ratioBetter menu ρ) :=
  @MindFormal.RevealedChoice.ratio_ranking_iff I M _inst_extra_2 menu ρ

/-- 08.28; ORDER L31. menu,rho,chi are held menus, full ratios and qualification cutoffs. One common
ranking with a last-priority outside alternative represents all ratio orders and qualification
tests iff the augmented weak/strict graph has no strict cycle. Equality at the deadline
qualifies; unreachable ratios and explicit deferral are retained. Named parameters and
hypotheses: `M`, `N`, `menu`, `ρ`, `χ`. Existing proof: RevealedChoice.outside_cutoff_iff. -/
@[clause "08.28" 9]
theorem result_08_28_outside_cutoff
    {M : Type u_1} {N : ℕ} (menu : M → Finset (Fin N))
      (ρ : M → Fin N → WithTop ℝ) (χ : M → WithTop ℝ) :
    (∃ (u : Fin (N + OfNat.ofNat 1) → ℝ),
          (∀ (m : M),
              ∀ i ∈ menu m,
                ∀ j ∈ menu m,
                  (ρ m i = ρ m j → u i.castSucc = u j.castSucc) ∧ (ρ m i < ρ m j → u j.castSucc < u i.castSucc)) ∧
            ∀ (m : M), ∀ i ∈ menu m, ρ m i ≤ χ m ↔ u (Fin.last N) ≤ u i.castSucc) ↔
        MindFormal.FiniteOrder.NoStrictCycle (MindFormal.RevealedChoice.outsideWeak menu ρ χ)
          (MindFormal.RevealedChoice.outsideStrict menu ρ χ) :=
  @MindFormal.RevealedChoice.outside_cutoff_iff M N menu ρ χ

/-- 08.28; ORDER L31. menu and report give finite held observations, with hreport placing each
actual option report in its menu (or permitting none). One common fixed-priority ranking
rationalizes every reported winner/deferral iff the weaker observed weak/strict comparison graph
is feasible. This does not infer the unobserved pair ordering. Named parameters and hypotheses:
`M`, `N`, `menu`, `report`, `valid`. Existing proof: RevealedChoice.reported_choices_iff. -/
@[clause "08.28" 10]
theorem result_08_28_reported_choices
    {M : Type u_1} {N : ℕ} (menu : M → Finset (Fin N))
      (report : M → Option (Fin N)) (valid : ∀ (m : M) (i : Fin N), report m = Option.some i → i ∈ menu m) :
    (∃ (u : Fin (N + OfNat.ofNat 1) → ℝ),
          ∀ (m : M),
            letI : Nonempty (↥(MindFormal.RevealedChoice.menuWithOutside (menu m))) := ⟨⟨MindFormal.RevealedChoice.reportCode (report m), MindFormal.RevealedChoice.report_mem (menu m) (report m) (valid m)⟩⟩
            (MindFormal.Quantal.winner fun (i : ↥(MindFormal.RevealedChoice.menuWithOutside (menu m))) => u i.val) =
              (⟨MindFormal.RevealedChoice.reportCode (report m),
                  MindFormal.RevealedChoice.report_mem (menu m) (report m) (valid m)⟩ :
                ↥(MindFormal.RevealedChoice.menuWithOutside (menu m)))) ↔
        MindFormal.FiniteOrder.NoStrictCycle
          (MindFormal.RevealedChoice.winnerWeak (fun (m : M) => MindFormal.RevealedChoice.menuWithOutside (menu m))
            fun (m : M) => MindFormal.RevealedChoice.reportCode (report m))
          (MindFormal.RevealedChoice.winnerStrict (fun (m : M) => MindFormal.RevealedChoice.menuWithOutside (menu m))
            fun (m : M) => MindFormal.RevealedChoice.reportCode (report m)) :=
  @MindFormal.RevealedChoice.reported_choices_iff M N menu report valid

/-- 08.28; ORDER L31. p,x are finite price and bundle observations, hp makes every price positive,
hx makes every bundle nonnegative and Nonempty C supplies a commodity. GARP is equivalent to a
locally nonsatiated utility rationalizing each budget on the nonnegative domain. The sufficient
proof constructs an envelope; no native clock, probability model or latent calibration is
inferred. Named parameters and hypotheses: `I`, `C`, `_inst_extra_2`, `_inst`, `_inst_extra_4`,
`_inst_extra_5`, `p`, `x`, `hp`, `hx`. Existing proof: Afriat.afriat_iff. -/
@[clause "08.28" 12]
theorem result_08_28_budget_garp
    {I : Type u_1} {C : Type u_2} [_inst_extra_2 : Nonempty I] [_inst : Fintype C] [_inst_extra_4 : Finite I] [_inst_extra_5 : Nonempty C]
      (p x : I → C → ℝ) (hp : ∀ (i : I) (c : C), OfNat.ofNat 0 < p i c) (hx : ∀ (i : I) (c : C), OfNat.ofNat 0 ≤ x i c) :
    MindFormal.Afriat.GARP (MindFormal.Afriat.expenditure p x) ↔
        ∃ (U : (C → ℝ) → ℝ),
          MindFormal.Afriat.Nonsatiated {y : C → ℝ | ∀ (c : C), OfNat.ofNat 0 ≤ y c} U ∧
            ∀ (i : I) (y : C → ℝ),
              (∀ (c : C), OfNat.ofNat 0 ≤ y c) → ∑ c : C, p i c * (y c - x i c) ≤ OfNat.ofNat 0 → U y ≤ U (x i) :=
  @MindFormal.Afriat.afriat_iff I C _inst_extra_2 _inst _inst_extra_4 _inst_extra_5 p x hp hx

/-- 08.28; ORDER L31. acts and chosen are a finite state/consequence table. Exactly one common
normalized nonnegative probability and one consequence utility appear in the existential on each
side. The built qualified comparison searches give precisely the maximum and earlier-priority
strict inequalities, including the declared outside act. The objective-lottery and
constrained-anchor tests remain separately noted; native stochastic laws remain RP1.3's object.
Named parameters and hypotheses: `S`, `D`, `_inst`, `M`, `K`, `acts`, `chosen`. Existing proof:
Choice.subjective_feasibility. -/
@[clause "08.28" 14]
theorem result_08_28_utility_table
    {S : Type u_1} {D : Type u_2} [_inst : Fintype S] {M K : ℕ}
      (acts : Fin M → Fin K → S → D) (chosen : Fin M → Fin K) :
    (∃ (p : S → ℝ) (u : D → ℝ),
          ((∀ (s : S), OfNat.ofNat 0 ≤ p s) ∧ ∑ s : S, p s = OfNat.ofNat 1) ∧
            ∀ (m : Fin M), (MindFormal.Choice.subjective_search acts p u m).event = Option.some (OfNat.ofNat 0, chosen m)) ↔
        ∃ (p : S → ℝ) (u : D → ℝ),
          ((∀ (s : S), OfNat.ofNat 0 ≤ p s) ∧ ∑ s : S, p s = OfNat.ofNat 1) ∧
            ∀ (m : Fin M) (j : Fin K),
              ∑ s : S, p s * u (acts m j s) ≤ ∑ s : S, p s * u (acts m (chosen m) s) ∧
                (∑ s : S, p s * u (acts m j s) = ∑ s : S, p s * u (acts m (chosen m) s) → chosen m ≤ j) :=
  @MindFormal.Choice.subjective_feasibility S D _inst M K acts chosen

/-- 08.28; ORDER L31. E,omega,t retain the entire actual moving forecast; label,p,mass,b,a specify
the common state labels, weights, total mass, kind and horizon. routing is the entry's vanishing
complete routing residual, with repeated consequence labels and all unrepresented valued
contents retained. The forecast is exactly the weighted consequence expectation at that scale.
This structural hold is separate from a finite observed choice fit. Named parameters and
hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `S`,
`_inst_4`, `E`, `ω`, `t`, `label`, `p`, `mass`, `b`, `a`, `routing`. Existing proof:
Choice.subjective_forecast_own. -/
@[clause "08.28" 16]
theorem result_08_28_forecast_routing
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] {S : Type u_5}
      [_inst_4 : Fintype S] (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ) (label : S → Fin N) (p : S → ℝ)
      (mass : ℝ) (b : Fin n) (a : T)
      (routing :
        ∑ i : Fin N,
            ((E.supportHistory ω).p t i - ∑ s : S, if label s = i then mass * p s else OfNat.ofNat 0) *
              (E.supportHistory ω).v t i b a =
          OfNat.ofNat 0) :
    ∑ i : Fin N, (E.supportHistory ω).p t i * (E.supportHistory ω).v t i b a =
        mass * ∑ s : S, p s * (E.supportHistory ω).v t (label s) b a :=
  @MindFormal.Choice.subjective_forecast_own Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 S _inst_4 E ω t label p mass b a routing

/-- 08.28; ORDER L31. A is the finite state-weight table; ht gives positive row totals. Vanishing
two-by-two minors are exactly common normalized rows. For construction, hA gives nonnegative
entries, hm the tested minors, r0 an existing row and he equal totals: one positive common mass
and normalized state probability are then derived. These are RP1.11's stated structural
conditions, not unproved native weights. Named parameters and hypotheses: `R`, `S`, `_inst`,
`A`, `_ht`, `_hA`, `_hm`, `r₀`, `_he`. Existing proof: RevealedChoice.minors_iff_normalized,
RevealedChoice.equal_total_factorization. -/
@[clause "08.28" 17]
theorem result_08_28_common_state_rows :
    (∀ {R : Type u_1} {S : Type u_2} [_inst : Fintype S] (A : R → S → ℝ)
      (_ht : ∀ (r : R), OfNat.ofNat 0 < ∑ s : S, A r s),
      (∀ (r q : R) (s t : S), A r s * A q t = A r t * A q s) ↔
        ∀ (r q : R) (s : S), A r s / ∑ t : S, A r t = A q s / ∑ t : S, A q t) ∧
    (∀ {R : Type u_1} {S : Type u_2} [_inst : Fintype S]
      (A : R → S → ℝ) (_hA : ∀ (r : R) (s : S), OfNat.ofNat 0 ≤ A r s) (_ht : ∀ (r : R), OfNat.ofNat 0 < ∑ s : S, A r s)
      (_hm : ∀ (r q : R) (s t : S), A r s * A q t = A r t * A q s) (r₀ : R)
      (_he : ∀ (r : R), ∑ s : S, A r s = ∑ s : S, A r₀ s),
      ∃ (mass : ℝ) (π : S → ℝ),
        OfNat.ofNat 0 < mass ∧ MindFormal.FiniteDecision.Probability π ∧ ∀ (r : R) (s : S), A r s = mass * π s) :=
  ⟨@MindFormal.RevealedChoice.minors_iff_normalized, @MindFormal.RevealedChoice.equal_total_factorization⟩

/-- 08.28; ORDER L31. R,E,H,B,C,hH are the complete computed own-noise score certificate.
hL,hLU,hU,hw place an enabled winner in a valid window; scale,hscale,utility,common,calibrated
are this restricted certificate's positive local read calibration. gap exceeds both score bills, before excludes
earlier acts and qualifies ensures the deadline. The native first-act probability has the full
box bill; the utility table alone supplies none of these margins. Named parameters and
hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `H`,
`B`, `C`, `R`, `hH`, `w`, `L`, `U`, `scale`, `hL`, `hLU`, `hU`, `hw`, `hscale`, `utility`,
`common`, `calibrated`, `gap`, `before`, `qualifies`. Existing proof: Choice.utility_first_own. 
S286: narrower than the clause. NOT CONFIRMED, narrower. the native EU-margin theorem inherits the stronger all-chronological-history B/C/R certificate. The named local calibration holds themselves are legitimate. Retain the valid restricted theorem with an entry-only tag. Missing is the conclusion under the book clause's own stated holds; this is proof work, not missing general noise.
-/
@[clause "08.28"]
theorem result_08_28_native_utility_margin
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      {E : MindFormal.StateExperiment Ω N n T Λ J} {H : NNReal} {B : MindFormal.OwnBox E H}
      {C : MindFormal.LoadComparison B} (R : MindFormal.OutputComparison C) (hH : H ≤ E.horizon) (w : Fin N) {L U scale : ℝ}
      (hL : OfNat.ofNat 0 ≤ L) (hLU : L ≤ U) (hU : U ≤ H.toReal) (hw : E.mind.reads.outputs w = Bool.true)
      (hscale : OfNat.ofNat 0 < scale) (utility : Fin N → ℝ) (common : ℝ → ℝ)
      (calibrated : ∀ t ∈ Set.Icc L U, ∀ (i : Fin N), R.score t i = common t + scale * utility i)
      (gap :
        ∀ t ∈ Set.Icc L U,
          ∀ (j : Fin N),
            j ≠ w → E.mind.reads.outputs j = Bool.true → (R.error t j + R.error t w) / scale < utility w - utility j)
      (before :
        ∀ t ∈ Set.Ico (OfNat.ofNat 0) L,
          ∀ (j : Fin N), E.mind.reads.outputs j = Bool.true → R.score t j + R.error t j < E.mind.reads.actionBar)
      (qualifies : E.mind.reads.actionBar ≤ R.score U w - R.error U w) :
    OfNat.ofNat 1 - B.errorProbability ≤
        E.ground.μ.real {ω : Ω | ∃ t ∈ Set.Icc L U, E.supportRecord H Bool.false (OfNat.ofNat 0) ω = (t, Sum.inl w)} :=
  @MindFormal.Choice.utility_first_own Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E H B C R hH w L U scale hL hLU hU hw hscale utility common calibrated gap before qualifies

/-- 08.28; ORDER L31. u,v are real utility representations and same says all pair comparisons agree
on the complete stated consequence/preference domain. There is a strictly increasing map on u's
attained range taking u to v. No rich-domain existence theorem or uniqueness from an arbitrary
finite menu battery is asserted. Named parameters and hypotheses: `C`, `u`, `v`, `order`.
Existing proof: RevealedChoice.ordinal_uniqueness. -/
@[clause "08.28" 19]
theorem result_08_28_ordinal_uniqueness
    {C : Type u_1} (u v : C → ℝ)
      (order : ∀ (i j : C), u i ≤ u j ↔ v i ≤ v j) :
    ∃ (f : (Set.range u).Elem → ℝ),
        StrictMono f ∧ ∀ (i : C), f (⟨u i, Exists.intro i rfl⟩ : { x : ℝ // x ∈ Set.range u }) = v i :=
  @MindFormal.RevealedChoice.ordinal_uniqueness C u v order

/-- 08.28; ORDER L31. u,v are expected-utility representations on the finite consequence type with
the stated complete objective-lottery comparison agreement. best,worst and their strict
nondegenerate anchors, together with both directions of each common anchor-lottery indifference,
are supplied common anchor-lottery calibration, not a calibration derived from the complete lottery domain. The derived map is positive affine. Neither vNM existence nor
arbitrary finite-battery uniqueness is assumed. Named parameters and hypotheses: `C`, `_inst`,
`u`, `v`, `pref`, `best`, `worst`, `reprU`, `reprV`, `nonconstant`, `p`, `hp`, `indifferent`.
Existing proof: RevealedChoice.vnm_uniqueness. 
S286: narrower than the clause. NOT CONFIRMED, narrower. p, hp and indifferent supply a common anchor-lottery indifference for every consequence. The book derives that calibration on its rich complete lottery domain (14-what-choices-reveal.md:2160–2169); the theorem does not derive or eliminate it. Retain the valid restricted theorem with an entry-only tag. Missing is the conclusion under the book clause's own stated holds; this is proof work, not missing general noise.
-/
@[clause "08.28"]
theorem result_08_28_affine_uniqueness
    {C : Type u_1} [_inst : Fintype C] (u v : C → ℝ)
      (pref : (C → ℝ) → (C → ℝ) → Prop) (best worst : C)
      (reprU :
        ∀ (p : C → ℝ),
          MindFormal.FiniteDecision.Probability p →
            ∀ (q : C → ℝ),
              MindFormal.FiniteDecision.Probability q →
                (pref p q ↔ MindFormal.FiniteDecision.mean p u ≤ MindFormal.FiniteDecision.mean q u))
      (reprV :
        ∀ (p : C → ℝ),
          MindFormal.FiniteDecision.Probability p →
            ∀ (q : C → ℝ),
              MindFormal.FiniteDecision.Probability q →
                (pref p q ↔ MindFormal.FiniteDecision.mean p v ≤ MindFormal.FiniteDecision.mean q v))
      (nonconstant : ¬pref (MindFormal.RevealedChoice.pureLottery best) (MindFormal.RevealedChoice.pureLottery worst))
      (p : C → ℝ) (hp : ∀ (c : C), p c ∈ Set.Icc (OfNat.ofNat 0) (OfNat.ofNat 1))
      (indifferent :
        ∀ (c : C),
          pref (MindFormal.RevealedChoice.pureLottery c) (MindFormal.RevealedChoice.anchorLottery best worst (p c)) ∧
            pref (MindFormal.RevealedChoice.anchorLottery best worst (p c)) (MindFormal.RevealedChoice.pureLottery c)) :
    ∃ (a : ℝ) (b : ℝ), OfNat.ofNat 0 < a ∧ ∀ (c : C), v c = a * u c + b :=
  @MindFormal.RevealedChoice.vnm_uniqueness C _inst u v pref best worst reprU reprV nonconstant p hp indifferent

/-- 08.28; ORDER L31. There are no hypotheses. The explicit two-menu battery has the same winners
under two real utility arrays while their untested pair reverses. This proves that the stated
arbitrary finite menu observations do not imply classical complete-domain uniqueness; it is a
finite counterexample at exactly that observation design. Named parameters and hypotheses: none.
Existing proof: RevealedChoice.incomplete_battery. -/
@[clause "08.28" 21]
theorem result_08_28_finite_nonuniqueness :
    ∃ (u : Fin (OfNat.ofNat 3) → ℝ) (v : Fin (OfNat.ofNat 3) → ℝ),
      (∀ (m : Fin (OfNat.ofNat 2)),
          letI : Nonempty (↥(MindFormal.RevealedChoice.incompleteMenu m)) := ⟨⟨MindFormal.RevealedChoice.incompleteWinner m, MindFormal.RevealedChoice.incomplete_valid m⟩⟩
          (MindFormal.Quantal.winner fun (i : ↥(MindFormal.RevealedChoice.incompleteMenu m)) => u i.val) =
            (⟨MindFormal.RevealedChoice.incompleteWinner m, MindFormal.RevealedChoice.incomplete_valid m⟩ :
              ↥(MindFormal.RevealedChoice.incompleteMenu m))) ∧
        (∀ (m : Fin (OfNat.ofNat 2)),
            letI : Nonempty (↥(MindFormal.RevealedChoice.incompleteMenu m)) := ⟨⟨MindFormal.RevealedChoice.incompleteWinner m, MindFormal.RevealedChoice.incomplete_valid m⟩⟩
            (MindFormal.Quantal.winner fun (i : ↥(MindFormal.RevealedChoice.incompleteMenu m)) => v i.val) =
              (⟨MindFormal.RevealedChoice.incompleteWinner m, MindFormal.RevealedChoice.incomplete_valid m⟩ :
                ↥(MindFormal.RevealedChoice.incompleteMenu m))) ∧
          u (2 : Fin 3) < u (0 : Fin 3) ∧
            v (0 : Fin 3) < v (2 : Fin 3) :=
  @MindFormal.RevealedChoice.incomplete_battery

/-- 08.28; ORDER L31. R,E,H,B,C,hH specify the original complete coefficient certificate.
e,rlo,rhi,k and their order/horizon holds bound the native eligibility interval on B.stream; the
uniform computed error and all enabled winner/rival hit tests are this restricted certificate's strict finite
margins. One measurable own-noise event gives every score enclosure, hit bound, separated winner
and outer test with the complete box bill, including world and preparation failures. Named
parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`,
`_inst_3`, `E`, `H`, `B`, `C`, `R`, `hH`, `e`, `rlo`, `rhi`, `k`, `hr0`, `release`, `error`.
Existing proof: RevealedChoice.margin_event. 
S286: narrower than the clause. NOT CONFIRMED, narrower. the score/hit/winner/outer event is proved only from B/C/R, not RP1.12's full evolving LearningReference certificate. The stronger history envelope is also required. Retain the valid restricted theorem with an entry-only tag. Missing is the conclusion under the book clause's own stated holds; this is proof work, not missing general noise.
-/
@[clause "08.28"]
theorem result_08_28_margin_event
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      {E : MindFormal.StateExperiment Ω N n T Λ J} {H : NNReal} {B : MindFormal.OwnBox E H}
      {C : MindFormal.LoadComparison B} (R : MindFormal.OutputComparison C) (hH : H ≤ E.horizon) (e rlo rhi : ℝ) (k : ℕ)
      (hr0 : OfNat.ofNat 0 ≤ rlo)
      (release : ∀ ω ∈ B.stream, ((E.supportHistory ω).native H.toReal Bool.false).release k ∈ Set.Icc rlo rhi)
      (error : ∀ t ∈ Set.Icc (OfNat.ofNat 0) H.toReal, ∀ (i : Fin N), R.error t i ≤ e) :
    ∃ (good : Set Ω),
        MeasurableSet good ∧
          good ⊆ B.stream ∧
            OfNat.ofNat 1 - B.errorProbability ≤ E.ground.μ.real good ∧
              ∀ ω ∈ good,
                (∀ (i : Fin N),
                    MindFormal.hitTime (fun (t : ℝ) => R.score t i) (E.mind.reads.actionBar - e) rlo H.toReal ≤
                        MindFormal.hitTime
                          (fun (t : ℝ) =>
                            DFunLike.coe ((E.supportHistory ω).reads.scores Bool.false)
                              (DFunLike.coe (E.supportHistory ω).realPath t) i)
                          E.mind.reads.actionBar (((E.supportHistory ω).native H.toReal Bool.false).release k) H.toReal ∧
                      MindFormal.hitTime
                          (fun (t : ℝ) =>
                            DFunLike.coe ((E.supportHistory ω).reads.scores Bool.false)
                              (DFunLike.coe (E.supportHistory ω).realPath t) i)
                          E.mind.reads.actionBar (((E.supportHistory ω).native H.toReal Bool.false).release k) H.toReal ≤
                        MindFormal.hitTime (fun (t : ℝ) => R.score t i) (E.mind.reads.actionBar + e) rhi H.toReal) ∧
                  (∀ (w : Fin N),
                      E.mind.reads.outputs w = Bool.true →
                        MindFormal.hitTime (fun (t : ℝ) => R.score t w) (E.mind.reads.actionBar + e) rhi H.toReal ≤
                            WithTop.some H.toReal →
                          (∀ (j : Fin N),
                              j ≠ w →
                                E.mind.reads.outputs j = Bool.true →
                                  MindFormal.hitTime (fun (t : ℝ) => R.score t w) (E.mind.reads.actionBar + e) rhi
                                      H.toReal <
                                    MindFormal.hitTime (fun (t : ℝ) => R.score t j) (E.mind.reads.actionBar - e) rlo
                                      H.toReal) →
                            ∃ t ∈ Set.Icc (OfNat.ofNat 0) H.toReal,
                              E.supportRecord H Bool.false k ω = (t, Sum.inl w) ∧
                                MindFormal.hitTime (fun (t : ℝ) => R.score t w) (E.mind.reads.actionBar - e) rlo H.toReal ≤
                                    WithTop.some t ∧
                                  WithTop.some t ≤
                                    MindFormal.hitTime (fun (t : ℝ) => R.score t w) (E.mind.reads.actionBar + e) rhi
                                      H.toReal) ∧
                    ∀ (t : ℝ) (w : Fin N),
                      (((E.supportHistory ω).native H.toReal Bool.false).search k).event = Option.some (t, w) →
                        t ∈ Set.Icc (((E.supportHistory ω).native H.toReal Bool.false).release k) H.toReal ∧
                          E.mind.reads.outputs w = Bool.true ∧
                            E.mind.reads.actionBar ≤ R.score t w + e ∧
                              ∀ (s : ℝ),
                                ((E.supportHistory ω).native H.toReal Bool.false).release k ≤ s →
                                  s < t →
                                    ∀ (j : Fin N),
                                      E.mind.reads.outputs j = Bool.true → R.score s j - e < E.mind.reads.actionBar :=
  @MindFormal.RevealedChoice.margin_event Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E H B C R hH e rlo rhi k hr0 release error

/-- 08.28; ORDER L31. R,E,H,B,C,hH and e,rlo,rhi,k give the complete coefficient and clock
certificate. The computed-error bound, enabled winner, raised/lowered hit separation and
contained eligibility interval are this restricted certificate's finite holds. bin and hbin give a measurable time
bin; contain includes every certified event time. The actual timed native winner lies in that
bin with mass at least one minus the full box failure bill. Named parameters and hypotheses:
`Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `H`, `B`, `C`, `R`,
`hH`, `e`, `rlo`, `rhi`, `k`, `hr0`, `release`, `error`, `w`, `hw`, `deadline`, `separation`,
`bin`, `hbin`, `contains`. Existing proof: RevealedChoice.race_bin_probability. 
S286: narrower than the clause. NOT CONFIRMED, narrower. winner/time-bin probability is proved for that restricted certificate; RP1.12–13 permit the complete evolving reference and its stated control event. Retain the valid restricted theorem with an entry-only tag. Missing is the conclusion under the book clause's own stated holds; this is proof work, not missing general noise.
-/
@[clause "08.28"]
theorem result_08_28_winner_probability
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      {E : MindFormal.StateExperiment Ω N n T Λ J} {H : NNReal} {B : MindFormal.OwnBox E H}
      {C : MindFormal.LoadComparison B} (R : MindFormal.OutputComparison C) (hH : H ≤ E.horizon) (e rlo rhi : ℝ) (k : ℕ)
      (hr0 : OfNat.ofNat 0 ≤ rlo)
      (release : ∀ ω ∈ B.stream, ((E.supportHistory ω).native H.toReal Bool.false).release k ∈ Set.Icc rlo rhi)
      (error : ∀ t ∈ Set.Icc (OfNat.ofNat 0) H.toReal, ∀ (i : Fin N), R.error t i ≤ e) (w : Fin N)
      (hw : E.mind.reads.outputs w = Bool.true)
      (deadline :
        MindFormal.hitTime (fun (t : ℝ) => R.score t w) (E.mind.reads.actionBar + e) rhi H.toReal ≤ WithTop.some H.toReal)
      (separation :
        ∀ (j : Fin N),
          j ≠ w →
            E.mind.reads.outputs j = Bool.true →
              MindFormal.hitTime (fun (t : ℝ) => R.score t w) (E.mind.reads.actionBar + e) rhi H.toReal <
                MindFormal.hitTime (fun (t : ℝ) => R.score t j) (E.mind.reads.actionBar - e) rlo H.toReal)
      (bin : Set ℝ) (hbin : MeasurableSet bin)
      (contains :
        ∀ t ∈ Set.Icc (OfNat.ofNat 0) H.toReal,
          MindFormal.hitTime (fun (t : ℝ) => R.score t w) (E.mind.reads.actionBar - e) rlo H.toReal ≤ WithTop.some t →
            WithTop.some t ≤ MindFormal.hitTime (fun (t : ℝ) => R.score t w) (E.mind.reads.actionBar + e) rhi H.toReal →
              t ∈ bin) :
    MeasurableSet
          {ω : Ω | ∃ t ∈ Set.Icc (OfNat.ofNat 0) H.toReal, t ∈ bin ∧ E.supportRecord H Bool.false k ω = (t, Sum.inl w)} ∧
        OfNat.ofNat 1 - B.errorProbability ≤
          E.ground.μ.real
            {ω : Ω | ∃ t ∈ Set.Icc (OfNat.ofNat 0) H.toReal, t ∈ bin ∧ E.supportRecord H Bool.false k ω = (t, Sum.inl w)} :=
  @MindFormal.RevealedChoice.race_bin_probability Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E H B C R hH e rlo rhi k hr0 release error w hw deadline separation bin hbin contains

/-- 08.28; ORDER L31. R,E,H,B,C,hH give the full computed score certificate. e,rlo,rhi,k bound its
error and native release; the stated horizon/order, raised qualification and strict two-error
score gaps hold throughout that eligibility interval. Every enabled rival remains in the test.
The actual qualified release gives the intended first mark in the interval with the full failure
bill, including clock-control failure in B.stream. Named parameters and hypotheses: `Ω`,
`_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `H`, `B`, `C`, `R`,
`hH`, `e`, `rlo`, `rhi`, `k`, `hr0`, `hrr`, `hrH`, `release`, `error`, `w`, `hw`, `qual`, `gap`.
Existing proof: RevealedChoice.qualified_release_probability. 
S286: narrower than the clause. NOT CONFIRMED, narrower. the qualification and strict 2e gap are correctly required throughout the eligibility interval, but the source certificate is the narrower B/C/R family. Retain the valid restricted theorem with an entry-only tag. Missing is the conclusion under the book clause's own stated holds; this is proof work, not missing general noise.
-/
@[clause "08.28"]
theorem result_08_28_qualified_release
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ}
      {T : Type u_2} {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      {E : MindFormal.StateExperiment Ω N n T Λ J} {H : NNReal} {B : MindFormal.OwnBox E H}
      {C : MindFormal.LoadComparison B} (R : MindFormal.OutputComparison C) (hH : H ≤ E.horizon) (e rlo rhi : ℝ) (k : ℕ)
      (hr0 : OfNat.ofNat 0 ≤ rlo) (hrr : rlo ≤ rhi) (hrH : rhi ≤ H.toReal)
      (release : ∀ ω ∈ B.stream, ((E.supportHistory ω).native H.toReal Bool.false).release k ∈ Set.Icc rlo rhi)
      (error : ∀ t ∈ Set.Icc (OfNat.ofNat 0) H.toReal, ∀ (i : Fin N), R.error t i ≤ e) (w : Fin N)
      (hw : E.mind.reads.outputs w = Bool.true) (qual : ∀ t ∈ Set.Icc rlo rhi, E.mind.reads.actionBar + e ≤ R.score t w)
      (gap :
        ∀ t ∈ Set.Icc rlo rhi,
          ∀ (j : Fin N), j ≠ w → E.mind.reads.outputs j = Bool.true → OfNat.ofNat 2 * e < R.score t w - R.score t j) :
    OfNat.ofNat 1 - B.errorProbability ≤
        E.ground.μ.real {ω : Ω | ∃ t ∈ Set.Icc rlo rhi, E.supportRecord H Bool.false k ω = (t, Sum.inl w)} :=
  @MindFormal.RevealedChoice.qualified_release_probability Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E H B C R hH e rlo rhi k hr0 hrr hrH release error w hw qual gap

/-- 08.28; ORDER L31. nu,target,need,release,H and the printed positive-rate/need,
nonnegative-release and finite-horizon holds give the held uncensored passage. Eligibility takes
its maximum with the release and censors times beyond H to infinity, including empty/unreachable
hit sets. The computed-score specialization retains the original native comparison certificate;
no uncensored or zero-release time is substituted for the actual eligible interval. Named
parameters and hypotheses: `ν`, `target`, `need`, `release`, `H`, `_hν`, `_hn`, `_hr`, `Ω`,
`_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `B`, `C`, `R`, `_held`,
`i`, `shift`. Existing proof: RevealedChoice.held_eligible_time,
RevealedChoice.held_comparison_time. -/
@[clause "08.28" 25]
theorem result_08_28_eligibility_time :
    (∀ {ν target need release H : ℝ} (_hν : OfNat.ofNat 0 < ν)
      (_hn : OfNat.ofNat 0 < need) (_hr : OfNat.ofNat 0 ≤ release),
      MindFormal.hitTime (MindFormal.referenceActivity ν target (OfNat.ofNat 0)) need release H =
        if
            Max.max (WithTop.some release) (MindFormal.extendedPassageTime ν target (OfNat.ofNat 0) need) ≤
              WithTop.some H then
          Max.max (WithTop.some release) (MindFormal.extendedPassageTime ν target (OfNat.ofNat 0) need)
        else ⊤) ∧
    (∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      {E : MindFormal.StateExperiment Ω N n T Λ J} {H : NNReal} {B : MindFormal.OwnBox E H}
      {C : MindFormal.LoadComparison B} (R : MindFormal.OutputComparison C) (ν : ℝ) (target need : Fin N → ℝ)
      (_hν : OfNat.ofNat 0 < ν)
      (_held :
        ∀ t ∈ Set.Icc (OfNat.ofNat 0) H.toReal,
          ∀ (j : Fin N),
            R.score t j = MindFormal.referenceActivity ν (target j) (OfNat.ofNat 0) t + E.mind.reads.actionBar - need j)
      (i : Fin N) (shift release : ℝ) (_hn : OfNat.ofNat 0 < need i + shift) (_hr : OfNat.ofNat 0 ≤ release),
      MindFormal.hitTime (fun (t : ℝ) => R.score t i) (E.mind.reads.actionBar + shift) release H.toReal =
        if
            Max.max (WithTop.some release) (MindFormal.extendedPassageTime ν (target i) (OfNat.ofNat 0) (need i + shift)) ≤
              WithTop.some H.toReal then
          Max.max (WithTop.some release) (MindFormal.extendedPassageTime ν (target i) (OfNat.ofNat 0) (need i + shift))
        else ⊤) :=
  ⟨@MindFormal.RevealedChoice.held_eligible_time, @MindFormal.RevealedChoice.held_comparison_time⟩

/-- 08.28; ORDER L31. R,E,H,B,C,hH are the complete own-noise certificate. e,rlo,k and the
clock-control and uniform computed-error holds are this restricted certificate's eligibility/error data. Every
enabled upper score stays strictly below the bar on the complete eligible interval, so deferral
has probability at least one minus the full box bill. This is a finite-horizon probability, not
an unrestricted waiting time. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`,
`J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `H`, `B`, `C`, `R`, `hH`, `e`, `rlo`, `k`, `hr0`,
`release`, `error`, `quiet`. Existing proof: RevealedChoice.deferral_probability. 
S286: narrower than the clause. NOT CONFIRMED, narrower. the whole-eligibility-interval deferral test is correct, but its theorem is restricted to the B/C/R certificate rather than RP1.12's full learning reference. Retain the valid restricted theorem with an entry-only tag. Missing is the conclusion under the book clause's own stated holds; this is proof work, not missing general noise.
-/
@[clause "08.28"]
theorem result_08_28_deferral_probability
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      {E : MindFormal.StateExperiment Ω N n T Λ J} {H : NNReal} {B : MindFormal.OwnBox E H}
      {C : MindFormal.LoadComparison B} (R : MindFormal.OutputComparison C) (hH : H ≤ E.horizon) (e rlo : ℝ) (k : ℕ)
      (hr0 : OfNat.ofNat 0 ≤ rlo)
      (release : ∀ ω ∈ B.stream, rlo ≤ ((E.supportHistory ω).native H.toReal Bool.false).release k)
      (error : ∀ t ∈ Set.Icc (OfNat.ofNat 0) H.toReal, ∀ (i : Fin N), R.error t i ≤ e)
      (quiet :
        ∀ t ∈ Set.Icc rlo H.toReal,
          ∀ (j : Fin N), E.mind.reads.outputs j = Bool.true → R.score t j < E.mind.reads.actionBar - e) :
    OfNat.ofNat 1 - B.errorProbability ≤
        E.ground.μ.real {ω : Ω | E.supportRecord H Bool.false k ω = MindFormal.emptyActionSlot (Fin N)} :=
  @MindFormal.RevealedChoice.deferral_probability Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E H B C R hH e rlo k hr0 release error quiet

/-- 08.28; ORDER L31. p,x are finite positive-price (hp), nonnegative-bundle (hx) budget
observations with a nonempty commodity type. The first conjunct gives GARP iff locally
nonsatiated budget rationalization on nonnegative bundles; the second gives GARP iff the exact
finite Afriat inequalities for the expenditure-difference matrix (and, more generally, every
finite comparison matrix d). Together these existing equivalences state RP1.8's
necessary-and-sufficient test. No timing or stochastic native interpretation is added. Named
parameters and hypotheses: `I`, `C`, `_inst_extra_2`, `_inst`, `_inst_extra_4`, `_inst_extra_5`,
`p`, `x`, `_hp`, `_hx`, `_inst_extra_1`, `d`. Existing proof: Afriat.afriat_iff,
Afriat.garp_iff_feasible. -/
@[clause "08.28" 11]
theorem result_08_28_budget_afriat :
    (∀ {I : Type u_1} {C : Type u_2} [_inst_extra_2 : Nonempty I] [_inst : Fintype C] [_inst_extra_4 : Finite I] [_inst_extra_5 : Nonempty C]
      (p x : I → C → ℝ) (_hp : ∀ (i : I) (c : C), OfNat.ofNat 0 < p i c) (_hx : ∀ (i : I) (c : C), OfNat.ofNat 0 ≤ x i c),
      MindFormal.Afriat.GARP (MindFormal.Afriat.expenditure p x) ↔
        ∃ (U : (C → ℝ) → ℝ),
          MindFormal.Afriat.Nonsatiated {y : C → ℝ | ∀ (c : C), OfNat.ofNat 0 ≤ y c} U ∧
            ∀ (i : I) (y : C → ℝ),
              (∀ (c : C), OfNat.ofNat 0 ≤ y c) → ∑ c : C, p i c * (y c - x i c) ≤ OfNat.ofNat 0 → U y ≤ U (x i)) ∧
    (∀ {I : Type u_1} [_inst_extra_1 : Finite I] (d : I → I → ℝ),
      MindFormal.Afriat.GARP d ↔ MindFormal.Afriat.Feasible d) :=
  ⟨@MindFormal.Afriat.afriat_iff, @MindFormal.Afriat.garp_iff_feasible⟩

/-- 07.2; ORDER L31. C is the specified candidate class, e,he,hm a coherent member, a,ha,hne a
positive nonunit scale and closed the class's stated closure under the admitted scalar
conjugacy. kappa is any fixed two-clock observation kernel family and p a selected protocol. The
positive pool-floor scale cannot be recovered from that timed-record law family. Separately
E,a,ha give equality of the joint activity/record laws. This is narrower than clause 1: it does
not combine those conclusions into nonrecovery for joint activity-path observations. The
ordinary floor and arbitrary own joint loading are retained. Named parameters and hypotheses:
`Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `P`, `_inst_1`, `_inst_2`, `_inst_3`, `Y`, `_inst_4`,
`C`, `e`, `_he`, `_hm`, `a`, `ha`, `_hne`, `_closed`, `κ`, `p`, `E`. Existing proof:
RevealedChoice.scalar_floor_not_recovered, UnitTransport.activity_record_law. -/
@[clause "07.2"]
theorem result_07_2_hidden_scale :
    (∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ}
      {T : Type u_2} {Λ : Type u_3} {J : Type u_4} {P : Type u_5} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ]
      [_inst_3 : Fintype J] {Y : P → Type u_6} [_inst_4 : (p : P) → MeasurableSpace (Y p)]
      (C : Set (P → MindFormal.StateExperiment Ω N n T Λ J)) (e : P → MindFormal.StateExperiment Ω N n T Λ J) (_he : e ∈ C)
      (_hm : MindFormal.RevealedChoice.sameMind e) (a : ℝ) (ha : OfNat.ofNat 0 < a) (_hne : a ≠ OfNat.ofNat 1)
      (_closed :
        ∀ f ∈ C, MindFormal.RevealedChoice.sameMind f → (fun (p : P) => MindFormal.UnitTransport.experiment (f p) a ha) ∈ C)
      (κ : (p : P) → ProbabilityTheory.Kernel (Bool → ℕ → MindFormal.ActionSlot (Fin N)) (Y p)) (p : P),
      ¬∃ (recover : ((p : P) → MeasureTheory.Measure (Y p)) → ℝ),
          ∀ f ∈ C,
            MindFormal.RevealedChoice.sameMind f → recover (MindFormal.RevealedChoice.familyLaw f κ) = (f p).mind.activity.σ) ∧
    (∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (a : ℝ) (ha : OfNat.ofNat 0 < a),
      MindFormal.RevealedChoice.activityRecordLaw (MindFormal.UnitTransport.experiment E a ha) =
        MindFormal.RevealedChoice.activityRecordLaw E) :=
  ⟨@MindFormal.RevealedChoice.scalar_floor_not_recovered, @MindFormal.UnitTransport.activity_record_law⟩

/-- 07.2; ORDER L31. E is any admitted own-noise experiment and a,ha any positive scale. The
independently built scalar image has W scaled by a and values by its inverse, unchanged
activities/traces and both timed clocks, and equal joint activity-record law through each
contained horizon. This is narrower than clause 2: ordinary activity floor only, without
transported extra boundary ranges or the maximal-lifetime statement. Named parameters and
hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `a`,
`ha`. Existing proof: UnitTransport.own_fields, UnitTransport.own_records,
UnitTransport.activity_record_law. -/
@[clause "07.2"]
theorem result_07_2_floor_transport :
    (∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (a : ℝ) (ha : OfNat.ofNat 0 < a),
      ∀ᵐ (ω : Ω) ∂E.ground.μ,
        ∀ t ≤ E.horizon,
          have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
          have G' : MindFormal.PhysicalGlobalData N n T Λ := (MindFormal.UnitTransport.experiment E a ha).supportHistory ω;
          (∀ (i : Fin N), G'.x t.toReal i = G.x t.toReal i) ∧
            (∀ (i : Fin N), G'.r t.toReal i = G.r t.toReal i) ∧
              (∀ (i j : Fin N), G'.W t.toReal i j = a * G.W t.toReal i j) ∧
                ∀ (i : Fin N), G'.v t.toReal i = a⁻¹ • G.v t.toReal i) ∧
    (∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (a : ℝ) (ha : OfNat.ofNat 0 < a),
      ∀ᵐ (ω : Ω) ∂E.ground.μ,
        ∀ H ≤ E.horizon,
          ∀ (c : Bool) (k : ℕ), (MindFormal.UnitTransport.experiment E a ha).supportRecord H c k ω = E.supportRecord H c k ω) ∧
    (∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (a : ℝ) (ha : OfNat.ofNat 0 < a),
      MindFormal.RevealedChoice.activityRecordLaw (MindFormal.UnitTransport.experiment E a ha) =
        MindFormal.RevealedChoice.activityRecordLaw E) :=
  ⟨@MindFormal.UnitTransport.own_fields, @MindFormal.UnitTransport.own_records, @MindFormal.UnitTransport.activity_record_law⟩

/-- 07.2; ORDER L31. E,a,ha give the original own-noise experiment and positive scalar transport. At
each contained time almost surely, equality of an individual relation/value coordinate is
equivalent to unit scale OR that original coordinate zero. This is narrower than clause 3's
unqualified read-difference sentence; no nonzero-coordinate assumption is silently inserted.
Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`,
`_inst_3`, `E`, `a`, `ha`. Existing proof: UnitTransport.own_hidden_reads. -/
@[clause "07.2"]
theorem result_07_2_hidden_coordinates
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (a : ℝ) (ha : OfNat.ofNat 0 < a) :
    ∀ᵐ (ω : Ω) ∂E.ground.μ,
        ∀ t ≤ E.horizon,
          have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
          have G' : MindFormal.PhysicalGlobalData N n T Λ := (MindFormal.UnitTransport.experiment E a ha).supportHistory ω;
          (∀ (i j : Fin N), G'.W t.toReal i j = G.W t.toReal i j ↔ a = OfNat.ofNat 1 ∨ G.W t.toReal i j = OfNat.ofNat 0) ∧
            ∀ (i : Fin N) (b : Fin n) (z : T),
              G'.v t.toReal i b z = G.v t.toReal i b z ↔ a = OfNat.ofNat 1 ∨ G.v t.toReal i b z = OfNat.ofNat 0 :=
  @MindFormal.UnitTransport.own_hidden_reads Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E a ha

end
end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory RevealedChoice ActIdentification ChanceCycle
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J P : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
variable {Y : P → Type*} [∀ p, MeasurableSpace (Y p)]

/-- 07.2; ORDER L48. P: Ω, N, n, T, Λ, J, P and their measurable/finite instances, e and p₀ specify an arbitrary admitted protocol family and a scale query. E: hm requires the same mind across protocols. The candidate class is ALL coherent admitted own-noise families, with no closure premise. Its scalar closure and positivity of both writers, all η and gain are proved by scalar_all_families. No map of the joint full activity path and both complete timed-record law family recovers σ. Horizons are retained in the dependent pair; no constant-loading hold is used. -/
@[clause "07.2" 1]
theorem result_07_2_joint_scale (e : P → StateExperiment Ω N n T Λ J)
    (hm : sameMind e) (p₀ : P) :
    ¬ ∃ recover : (P → Σ H : ℝ≥0,
        Measure ((HorizonTime (H : ℝ) → Fin N → ℝ) ×
          (Bool → ℕ → ActionSlot (Fin N)))) → ℝ,
      ∀ f : P → StateExperiment Ω N n T Λ J, sameMind f →
        recover (fun p ↦ ⟨(f p).horizon, activityRecordLaw (f p)⟩) =
          (f p₀).mind.activity.σ := by
  apply RevealedChoice.joint_scale_not_recovered
  all_goals assumption

/-- 07.2; ORDER L48. P: Ω, N, n, T, Λ, J and their measurable/finite instances, E and a are any admitted own-noise experiment and scalar. E: ha is positive scale. Almost surely at every contained time each relation/value coordinate agrees exactly at unit scale or at an original zero coordinate. Thus at nonunit scale every nonzero coordinate differs. This includes zero coordinates without a nonzero-coordinate hypothesis and matches the landed Claim correction. The original three entry-tied theorems are unchanged. -/
@[clause "07.2" 3]
theorem result_07_2_corrected_coordinates (E : StateExperiment Ω N n T Λ J) (a : ℝ) (ha : 0 < a) :
    ∀ᵐ ω ∂E.ground.μ, ∀ t : ℝ≥0, t ≤ E.horizon →
      let G := E.supportHistory ω
      let G' := (UnitTransport.experiment E a ha).supportHistory ω
      (∀ i j, G'.W t i j = G.W t i j ↔ a = 1 ∨ G.W t i j = 0) ∧
      (∀ i b z, G'.v t i b z = G.v t i b z ↔ a = 1 ∨ G.v t i b z = 0) := by
  apply UnitTransport.own_hidden_reads

/-- 08.6; ORDER L48. P: Ω, N, n, T, Λ, J, P, Y, Read, C, κ and read, with all measurable/finite instances, specify the calibrated candidate class, fixed observation kernels and requested firing-rule read. E: Nonempty Read totalizes recovery away from the image; coherent candidates use sameMind. Recovery exists exactly when every family-relative identified set is a subsingleton. This is set-theoretic identification, without a finite-sample or measurable-estimator assertion. -/
theorem result_08_6_family_identification {Read : Type*} [Nonempty Read]
    (C : Set (P → StateExperiment Ω N n T Λ J))
    (κ : ∀ p, Kernel (Bool → ℕ → ActionSlot (Fin N)) (Y p))
    (read : (P → StateExperiment Ω N n T Λ J) → Read) :
    (∃ recover : (∀ p, Measure (Y p)) → Read,
      ∀ e ∈ C, sameMind e → recover (familyLaw e κ) = read e) ↔
      ∀ law, (identifiedSet C κ law read).Subsingleton := by
  apply RevealedChoice.native_identification

/-- 08.6; ORDER L48. P: N, score, bar, release, H, t, search and i specify the known continuous native action search and its queried mark. E: he is the observed hit and hstart is strict subthreshold release. The native rule proves the selected score equals the bar and every rival is at most the bar, hence the reached maximum equals the bar. Continuity is in search; no differentiability or independent noise is imposed. -/
theorem result_08_6_interior_contact {N : ℕ} {score : ℝ → Fin N → ℝ}
    {bar release H t : ℝ}
    (search : NativeSearch (fun s j ↦ score s j - bar) score release H)
    (i : Fin N) (he : search.event = some (t, i))
    (hstart : ∀ j, score release j < bar) :
    score t i = bar ∧ ∀ j, score t j ≤ bar :=
  native_action_contact search i he hstart

/-- 08.6; ORDER L48. P: M, score, bar, release, H, S and i specify the known continuous native search; value and S′ range over the comparison constant paths. E: he is the observed release hit and the comparison value is strictly above bar. The hit gives qualification and maximality inequalities. For every chosen strict overshoot the native constant-path rule still produces a release hit. No equality with the bar follows for an initial or refractory release. -/
theorem result_08_6_release_inequalities {M : ℕ} {score : ℝ → Fin M → ℝ}
    {bar release H : ℝ}
    (S : NativeSearch (fun s j ↦ score s j - bar) score release H)
    (i : Fin M) (he : S.event = some (release, i)) :
    bar ≤ score release i ∧ (∀ j, score release j ≤ score release i) ∧
    ∀ value : ℝ, bar < value →
      ∀ S' : NativeSearch (fun _ (_ : Fin 1) ↦ value - bar)
        (fun _ _ ↦ value) release H,
        S'.event = some (release, 0) ∧ bar < value := by
  apply ActIdentification.release_qualification_and_overshoot
  all_goals assumption

/-- 08.6; ORDER L48. P: Ω, N, n, T, Λ, J and their measurable/finite instances, E and C specify an admitted candidate and its calibrated family. E: he includes E, hbar selects a nonzero threshold, and closed is the family’s stated allowance of common positive output-read/bar scaling. The admitted affine recalibration by factor two constructs a different threshold with the same full native two-clock record law; no native law is assumed. A calibration fixing the threshold is outside this nonidentification condition. -/
theorem result_08_6_bar_nonidentification (E : StateExperiment Ω N n T Λ J)
    (C : Set (StateExperiment Ω N n T Λ J)) (he : E ∈ C)
    (hbar : E.mind.reads.actionBar ≠ 0)
    (closed : ∀ F ∈ C, ReadRecalibration.affineExperiment F 2 0 1 0
      (by norm_num) zero_lt_one ∈ C) :
    ∃ F ∈ C, RevealedChoice.completeRecordLaw F =
      RevealedChoice.completeRecordLaw E ∧ F.mind.reads.actionBar ≠ E.mind.reads.actionBar := by
  apply ActIdentification.bar_not_identified
  all_goals assumption

/-- 08.6; ORDER L48. P: Ω, N, n, T, Λ, J and their measurable/finite instances, E, C and z specify the candidate family and requested readout coordinate. E: he includes E, hz selects a nonzero read magnitude and closed is the allowed common positive read/bar rescaling. The admitted recalibration constructs another candidate with equal full native act-record law and a different magnitude at z. The law is derived from the transport; its equality is not a premise. -/
theorem result_08_6_magnitude_nonidentification (E : StateExperiment Ω N n T Λ J)
    (C : Set (StateExperiment Ω N n T Λ J)) (he : E ∈ C)
    (z : NativeReadState n T) (hz : E.mind.reads.output z ≠ 0)
    (closed : ∀ F ∈ C, ReadRecalibration.affineExperiment F 2 0 1 0
      (by norm_num) zero_lt_one ∈ C) :
    ∃ F ∈ C, RevealedChoice.completeRecordLaw F =
      RevealedChoice.completeRecordLaw E ∧ F.mind.reads.output z ≠ E.mind.reads.output z := by
  apply ActIdentification.magnitude_not_identified
  all_goals assumption

/-- 08.29; ORDER L48. P: baseline, prize, coupling, cutoff, total and contrast are the common PC1.3 reference routes and complete pools, with the AC, CE and AE amounts fixed by PC1.1. Static relation/value/focus/feature data define the explicit held reference (h_relations, h_values, h_focus and h_features); these are not holds on a native mind. E: hcoupling is positive coupling, hpool positive whole pools, hpositive both response branches positive. The three strict target advantages are equivalent to PC1.4. In its equilibrium application contrast is contrastEquilibrium and total is pool₀ plus its feedback. The algebra holds for every contrast argument. -/
@[clause "08.29" 2]
theorem result_08_29_reference_targets (baseline prize coupling cutoff : ℝ)
    (total contrast : Fin 3 → ℝ) (hcoupling : 0 < coupling)
    (hpool : ∀ q, 0 < total q)
    (hpositive : ∀ q i, 0 < responseTargets baseline prize coupling cutoff
      (total q) (![5, 9/2, 5] q) (![9/2, 4, 4] q) (contrast q) i) :
    (responseTargets baseline prize coupling cutoff (total 0) 5 (9/2) (contrast 0) 1 <
        responseTargets baseline prize coupling cutoff (total 0) 5 (9/2) (contrast 0) 0 ∧
      responseTargets baseline prize coupling cutoff (total 1) (9/2) 4 (contrast 1) 1 <
        responseTargets baseline prize coupling cutoff (total 1) (9/2) 4 (contrast 1) 0 ∧
      responseTargets baseline prize coupling cutoff (total 2) 5 4 (contrast 2) 0 <
        responseTargets baseline prize coupling cutoff (total 2) 5 4 (contrast 2) 1) ↔
      max (2 * contrast 0) (2 * contrast 1) < prize / coupling ∧
        prize / coupling < contrast 2 := by
  apply ChanceCycle.reference_iff
  all_goals assumption

/-- 08.29; ORDER L48. P: baseline, prize, coupling, cutoff, total, contrast, deadline, need and ν are the same explicit static reference; starts are zero and requirements common. E: hcoupling, hpool, hpositive, hneed, hν, hH and hdeadline give the positive branches, clock and actual deadlines; hseparated additionally excludes equal target pairs. The strict reference first-choice iff follows by the existing full priority race test. ENTRY ONLY: the complete clause 3 does not name target separation, while the source allows priority wins at equality. L48.md records that unresolved boundary, rather than tagging this smaller statement at clause 3. -/
@[clause "08.29"]
theorem result_08_29_strict_reference_choices (baseline prize coupling cutoff : ℝ)
    (total contrast deadline : Fin 3 → ℝ) {need ν : ℝ}
    (hcoupling : 0 < coupling) (hpool : ∀ q, 0 < total q)
    (hpositive : ∀ q i, 0 < queryTargets baseline prize coupling cutoff total contrast q i)
    (hneed : 0 < need) (hν : 0 < ν) (hH : ∀ q, 0 ≤ deadline q)
    (hseparated : ∀ q, queryTargets baseline prize coupling cutoff total contrast q 0 ≠
      queryTargets baseline prize coupling cutoff total contrast q 1)
    (hdeadline : ∀ q, need ≤ referenceActivity ν
      (queryTargets baseline prize coupling cutoff total contrast q (![0,0,1] q)) 0 (deadline q)) :
    (∀ q, ∃ t ≤ deadline q, FirstAt
      (fun j ↦ referenceActivity ν (queryTargets baseline prize coupling cutoff total contrast q j) 0)
      (fun _ ↦ need) t (![0,0,1] q)) ↔
      max (2 * contrast 0) (2 * contrast 1) < prize / coupling ∧ prize / coupling < contrast 2 := by
  apply ChanceCycle.first_choices_iff
  all_goals assumption

/-- 08.29; ORDER L48. P: none; the proof constructs the source’s χ=1/2 and χ=1/10 preparations of the same fully admitted three-content, two-value-kind instance. Their display inputs, entering activities and value banks agree; option-to-option links are zero and the contrast coefficient differs. E: none. With the source’s fixed baseline, prize/contrast gains and complete background pools the two route calibrations disagree on PC1.4. All C2 rows and both writers are live. This is a preparation-level quantitative-route nonidentification; it does not assert a native outcome for either control. -/
@[clause "08.29" 6]
theorem result_08_29_route_nonidentification :
    let I := routeData.toInstance routeData_admissible 1
    InstanceAdmission I ∧
    mindRelation (routeState (1 / 2)).val 1 2 ≠
      mindRelation (routeState (1 / 10)).val 1 2 ∧
    (∀ i j, (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) →
      mindRelation (routeState (1 / 2)).val i j = 0 ∧
        mindRelation (routeState (1 / 10)).val i j = 0) ∧
    (∀ i, mindActivity (routeState (1 / 2)).val i =
      mindActivity (routeState (1 / 10)).val i) ∧
    (∀ i b a, mindValue (routeState (1 / 2)).val i b a =
      mindValue (routeState (1 / 10)).val i b a) ∧
    (∀ q i, 0 ≤ controlInput q i) ∧
    (max (2 * controlContrast (1 / 2) 0) (2 * controlContrast (1 / 2) 1) <
      (1 / 100) / (1 / 2) ∧ (1 / 100) / (1 / 2) < controlContrast (1 / 2) 2) ∧
    ¬ (max (2 * controlContrast (1 / 10) 0) (2 * controlContrast (1 / 10) 1) <
      (1 / 100) / (1 / 10) ∧ (1 / 100) / (1 / 10) < controlContrast (1 / 10) 2) := by
  apply ChanceCycle.route_not_identified

end
end MindFormal


namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators
open LotteryRepresentation
attribute [local instance] Classical.propDecidable Classical.decEq

/-- 08.28 RP1.10; L64. Both fixed objective-lottery designs and one-common-probability subjective acts have exactly their menu, outside and priority inequality tests. Known strict consequence preferences and all available numerical and best/worst anchors occur unchanged on both sides. These are external deterministic representation tests. See L64.md for every P/E/U classification and source span. -/
@[clause "08.28" 13 15]
theorem result_08_28_constrained_tests_L64 :
    (∀ {C K T : Type*} [Fintype C] [LinearOrder K]
    (lottery : T → K → C → ℝ) (menu : T → Finset K) (outside : K)
    (outsideConsequence : C) (chosen : T → K)
    (valid : ∀ t, chosen t ∈ insert outside (menu t))
    (_design : ∀ t i, FiniteDecision.Probability (lottery t i))
    (_outsideDesign : ∀ t, lottery t outside = RevealedChoice.pureLottery outsideConsequence)
    (known : C → C → Prop) (anchors : Set (C × ℝ)) (best worst : Option C),
    (∃ u : C → ℝ, restrictions known anchors best worst u ∧
      (∀ t i, FiniteDecision.Probability (lottery t i)) ∧
      (∀ t, FiniteDecision.mean (lottery t outside) u = u outsideConsequence) ∧
      ∀ t, letI : Nonempty {i // i ∈ insert outside (menu t)} := ⟨⟨_,valid t⟩⟩
        Quantal.winner (fun i : {i // i ∈ insert outside (menu t)} ↦
          FiniteDecision.mean (lottery t i.val) u) = ⟨chosen t, valid t⟩) ↔
    (∃ u : C → ℝ, restrictions known anchors best worst u ∧
      ∀ t, (∀ j ∈ insert outside (menu t),
        FiniteDecision.mean (lottery t j) u ≤ FiniteDecision.mean (lottery t (chosen t)) u) ∧
      (∀ j ∈ insert outside (menu t), j < chosen t →
        FiniteDecision.mean (lottery t j) u < FiniteDecision.mean (lottery t (chosen t)) u))) ∧
    (∀ {S C T K : Type*} [Fintype S] [LinearOrder K]
    (acts : T → K → S → C) (menu : T → Finset K) (outside : K)
    (outsideConsequence : C) (chosen : T → K)
    (valid : ∀ t, chosen t ∈ insert outside (menu t))
    (_outsideAct : ∀ t s, acts t outside s = outsideConsequence)
    (known : C → C → Prop) (anchors : Set (C × ℝ)) (best worst : Option C),
    (∃ (p : S → ℝ) (u : C → ℝ), FiniteDecision.Probability p ∧
      restrictions known anchors best worst u ∧
      (∀ t, (∑ s, p s * u (acts t outside s)) = u outsideConsequence) ∧
      ∀ t, letI : Nonempty {i // i ∈ insert outside (menu t)} := ⟨⟨_,valid t⟩⟩
        Quantal.winner (fun i : {i // i ∈ insert outside (menu t)} ↦
          ∑ s, p s * u (acts t i.val s)) = ⟨chosen t,valid t⟩) ↔
    (∃ (p : S → ℝ) (u : C → ℝ), FiniteDecision.Probability p ∧
      restrictions known anchors best worst u ∧
      ∀ t, (∀ j ∈ insert outside (menu t),
        (∑ s, p s * u (acts t j s)) ≤ ∑ s, p s * u (acts t (chosen t) s)) ∧
        (∀ j ∈ insert outside (menu t), j < chosen t →
          (∑ s, p s * u (acts t j s)) < ∑ s, p s * u (acts t (chosen t) s)))) :=
  ⟨@LotteryRepresentation.objective_test,@LotteryRepresentation.subjective_outside_test⟩

/-- 08.28 complete rich lottery domain; L64. Nonconstant expected-utility orderings agree on every lottery iff the utilities differ positively affinely. Best/worst extrema, every consequence calibration and anchor indifference are derived, not supplied; affine changes also preserve all comparisons. See L64.md for every P/E/U classification and source span. -/
@[clause "08.28" 20]
theorem result_08_28_affine_L64 :
    ∀ {C : Type*} [Fintype C] (u v : C → ℝ)
    (_nonconstant : ∃ c d, u c < u d),
    (∀ p, FiniteDecision.Probability p → ∀ q, FiniteDecision.Probability q →
      (FiniteDecision.mean p u ≤ FiniteDecision.mean q u ↔
        FiniteDecision.mean p v ≤ FiniteDecision.mean q v)) ↔
      ∃ a b : ℝ, 0 < a ∧ ∀ c, v c = a*u c+b :=
  @LotteryRepresentation.affine_characterization

end
end MindFormal

namespace MindFormal
noncomputable section

/-- 08.29; ORDER L59. There are no supplied hypotheses. The admitted
source route and same entering bank survive a small positive additional
numeral load with the full reference cycle inequality still strict.
Numerical expected-money products alone do not replace that bank. The
separate common scalar calibration excludes the cycle; pref and its
calibration are P/E inside that conditional statement. This is the source's
condition-level unchanged-route/small-load control, not a native majority
comparison or a claim that printing numbers acquires arithmetic. -/
@[clause "08.29" 8]
theorem result_08_29_numbers_route_control_L59 :
    InstanceAdmission (ChanceCycle.routeData.toInstance ChanceCycle.routeData_admissible 1) ∧
    (∀ q i, 0 ≤ ChanceCycle.controlInput q i) ∧
    (∀ q, ChanceCycle.controlInput q 2 < ChanceCycle.controlInput q 2+1/10000) ∧
    (∀ i j, mindRelation (ChanceCycle.routeState (1/2)).val i j =
      mindRelation (ChanceCycle.routeState (1/2)).val i j) ∧
    (max (2*ChanceCycle.numeralContrast 0) (2*ChanceCycle.numeralContrast 1) < (1/100)/(1/2) ∧
      (1/100)/(1/2) < ChanceCycle.numeralContrast 2) ∧
    (∀ pref : Fin 5 → Fin 5 → Prop,
      (∀ i j, pref i j ↔ ChanceCycle.expectedMoney j < ChanceCycle.expectedMoney i) →
      ¬ (pref 0 2 ∧ pref 2 4 ∧ pref 4 0)) :=
  ChanceCycle.numeral_route_control

end
end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- 08.29; ORDER L59. P: the three original experiments, complete
support references, full value banks, every native output and the PC1.7
reference requirements. E: hH, hstream/hmass, ha/hax/haW/hav,
htrace/htrace0/hrate, hKW/hKv, relation/value/amplitude,
hcloseW/hclosev/hclosex are PC1.6--PC1.8's primitive complete-state,
stream and own-loading conditions. initial/initial_value, hZ/support,
reference_integrable/error_integrable and hLx/hLv/read are its full-pool,
entering-state and signed vector-read comparisons over arbitrary box states
and every focus mode. error_nonneg/requirement, held_score/computed_bill,
output/deadline/pairs are the computed PC1.7 reference and complete
raised/lowered score margins; sameGround gives the joint protocol measure.
We derive each original first-choice probability, the joint cycle bound
without independence, and majority bounds when each bill is below one half.
All writers, native focus, returned inputs and nonconstant own loading remain.
The held identity concerns the computed reference; no native enclosure,
winning event or winning chance is a hypothesis. -/
@[clause "08.29" 4]
theorem result_08_29_moving_probability_L59
    (E : (q : Fin 3) → StateExperiment Ω N n T Λ J)
    (H : (q : Fin 3) → ℝ≥0)
    (hH : (q : Fin 3) → (H q) ≤ (E q).horizon)
    (stream : (q : Fin 3) → Set Ω)
    (hstream : (q : Fin 3) → MeasurableSet (stream q))
    (failure : (q : Fin 3) → ℝ)
    (hmass : (q : Fin 3) → 1-(failure q) ≤ (E q).ground.μ.real (stream q))
    (X Xr rw rv KW Kv bx bW bv lam : (q : Fin 3) → ℝ)
    (allowance loading : (q : Fin 3) → CoordinateIndex (Fin N) n T Λ → ℝ)
    (ha : (q : Fin 3) → ∀ c, 0 < (allowance q) c)
    (hax : (q : Fin 3) → ∀ i, (allowance q) (.inr (.inl i)) ≤ (bx q))
    (haW : (q : Fin 3) → ∀ i j, (allowance q) (.inl (i,j)) ≤ (bW q))
    (hav : (q : Fin 3) → ∀ i b a, (allowance q) (.inr (.inr (.inl (i,b,a)))) ≤ (bv q))
    (htrace : (q : Fin 3) → (X q) ≤ (Xr q))
    (htrace0 : (q : Fin 3) → ∀ ω ∈ (stream q), ∀ i l, mindTrace ((E q).start.state ω).val i l ≤ (Xr q))
    (hrate : (q : Fin 3) → ∀ l, (E q).mind.drift.rate l ≤ (lam q))
    (hKW : (q : Fin 3) → 0 ≤ (KW q))
    (hKv : (q : Fin 3) → 0 ≤ (Kv q))
    (relation : (q : Fin 3) → ∀ ω ∈ (stream q), ∀ t ∈ Icc (0 : ℝ) (H q), ∀ s,
      InCorridorBox ((E q).start.state ω).val (X q) (Xr q) (rw q) (rv q) s → ∀ mode : Fin N → ℝ,
      (∀ i, mode i ∈ ({0,1} : Set ℝ)) → ∀ i j,
      |assembledDrift (E q).mind.drift (((E q).supportHistory ω).input t) mode s (.inl (i,j))| ≤ (KW q))
    (value : (q : Fin 3) → ∀ ω ∈ (stream q), ∀ t ∈ Icc (0 : ℝ) (H q), ∀ s,
      InCorridorBox ((E q).start.state ω).val (X q) (Xr q) (rw q) (rv q) s → ∀ mode : Fin N → ℝ,
      (∀ i, mode i ∈ ({0,1} : Set ℝ)) → ∀ i b a,
      |assembledDrift (E q).mind.drift (((E q).supportHistory ω).input t) mode s
        (.inr (.inr (.inl (i,b,a))))| ≤ (Kv q))
    (amplitude : (q : Fin 3) → ∀ ω ∈ (stream q), ∀ t ∈ Icc (0 : ℝ) (H q), ∀ s,
      PhysicalMindState s → InCorridorBox ((E q).start.state ω).val (X q) (Xr q) (rw q) (rv q) s →
      ∀ mode : Fin N → ℝ, (∀ i, mode i ∈ ({0,1} : Set ℝ)) → ∀ c,
      ∑ j, ((E q).mind.amplitude (s,((E q).supportHistory ω).input t,mode) c j)^2 ≤ (loading q) c^2)
    (hcloseW : (q : Fin 3) → (KW q)*(H q)+(bW q) < (rw q))
    (hclosev : (q : Fin 3) → (Kv q)*(H q)+(bv q) < (rv q))
    (hclosex : (q : Fin 3) → ∀ ω ∈ (stream q), ∀ i,
      max (mindActivity ((E q).start.state ω).val i) (1-(E q).mind.drift.activity.g)+2*(bx q) ≤ (X q))
    (start startError : (q : Fin 3) → Fin N → ℝ)
    (initial : (q : Fin 3) → ∀ ω ∈ (stream q), ∀ i,
      |mindActivity ((E q).start.state ω).val i-(start q) i| ≤ (startError q) i)
    (Z d : (q : Fin 3) → ℝ → Fin N → ℝ)
    (hZ : (q : Fin 3) → ∀ t ∈ Icc (0:ℝ) (H q), ∀ i, 0 ≤ (Z q) t i)
    (reference_integrable : (q : Fin 3) → ∀ i, IntervalIntegrable
      (fun t ↦ normalizedTarget (E q).mind.activity.σ (E q).mind.activity.g ((Z q) t) i) volume 0 (H q))
    (error_integrable : (q : Fin 3) → ∀ i, IntervalIntegrable
      (fun t ↦ comparisonTargetError (E q).mind.activity.σ ((Z q) t) ((d q) t) i) volume 0 (H q))
    (support : (q : Fin 3) → ∀ ω ∈ (stream q), ∀ t ∈ Icc (0:ℝ) (H q),
      ∀ s, InCorridorBox ((E q).start.state ω).val (X q) (Xr q) (rw q) (rv q) s →
      ∀ mode : Fin N → ℝ, (∀ i, mode i ∈ ({0,1}:Set ℝ)) → ∀ i,
        |assembledInputs (E q).mind.drift (((E q).supportHistory ω).input t) mode s i-(Z q) t i| ≤ (d q) t i)
    (vstart valueError : (q : Fin 3) → Fin N → Fin n → T → ℝ)
    (initial_value : (q : Fin 3) → ∀ ω ∈ (stream q), ∀ i b a,
      |mindValue ((E q).start.state ω).val i b a-(vstart q) i b a| ≤ (valueError q) i b a)
    (Lx : (q : Fin 3) → Fin N → ℝ)
    (Lv : (q : Fin 3) → Fin N → Fin n → T → ℝ)
    (hLx : (q : Fin 3) → ∀ i, 0 ≤ (Lx q) i)
    (hLv : (q : Fin 3) → ∀ i b a, 0 ≤ (Lv q) i b a)
    (score : (q : Fin 3) → ℝ → Fin N → ℝ)
    (read : (q : Fin 3) → ∀ ω ∈ (stream q), ∀ t ∈ Icc (0:ℝ) (H q),
      ∀ s : PhysicalState N n T Λ, InCorridorBox ((E q).start.state ω).val (X q) (Xr q) (rw q) (rv q) s.val → ∀ i,
      |(E q).mind.reads.output (physicalReadState i s)-(score q) t i| ≤
        (Lx q) i*|mindActivity s.val i-pendingReference (E q) (start q) (Z q) i t|+
          ∑ b, ∑ a, (Lv q) i b a*|mindValue s.val i b a-(vstart q) i b a|)
    (error : (q : Fin 3) → ℝ)
    (error_nonneg : (q : Fin 3) → 0 ≤ (error q))
    (target need : (q : Fin 3) → Fin N → ℝ)
    (requirement : (q : Fin 3) → ∀ i, (error q) < (need q) i)
    (held_score : (q : Fin 3) → ∀ t ∈ Icc (0:ℝ) (H q), ∀ i,
      (score q) t i=referenceActivity (E q).mind.activity.ν ((target q) i) 0 t+(E q).mind.reads.actionBar-(need q) i)
    (computed_bill : (q : Fin 3) → ∀ t ∈ Icc (0:ℝ) (H q), ∀ i,
      pendingScoreBill (E q) (startError q) (Z q) (d q) (allowance q) (valueError q) (Kv q) (Lx q) (Lv q) i t ≤ (error q))
    (w : (q : Fin 3) → Fin N)
    (output : (q : Fin 3) → (E q).mind.reads.outputs (w q)=true)
    (deadline : (q : Fin 3) → (need q) (w q)+(error q) < referenceActivity (E q).mind.activity.ν ((target q) (w q)) 0 (H q))
    (pairs : (q : Fin 3) → ∀ j, j ≠ (w q) → (E q).mind.reads.outputs j=true → 0 < (target q) j →
      ((need q) (w q)+(error q))*(target q) j<((need q) j-(error q))*(target q) (w q))
    (sameGround : ∀ q, (E q).ground.μ=(E 0).ground.μ) :
    (∀ q, 1-min 1 ((failure q)+∑ c ∈ Finset.univ.filter (fun c ↦ (loading q) c ≠ 0), 2*Real.exp (-((allowance q) c^2/(2*(loading q) c^2*(H q))))) ≤ (E q).ground.μ.real {ω | ∃ t ∈ Icc (0:ℝ) (H q), (E q).supportRecord (H q) false 0 ω=(t,Sum.inl (w q))}) ∧
    (1-∑ q, min 1 ((failure q)+∑ c ∈ Finset.univ.filter (fun c ↦ (loading q) c ≠ 0), 2*Real.exp (-((allowance q) c^2/(2*(loading q) c^2*(H q))))) ≤ (E 0).ground.μ.real
      {ω | ∀ q, ∃ t ∈ Icc (0:ℝ) (H q),
        (E q).supportRecord (H q) false 0 ω=(t,Sum.inl (w q))}) ∧
    (∀ q, min 1 ((failure q)+∑ c ∈ Finset.univ.filter (fun c ↦ (loading q) c ≠ 0), 2*Real.exp (-((allowance q) c^2/(2*(loading q) c^2*(H q))))) < 1/2 → 1/2 < (E q).ground.μ.real {ω | ∃ t ∈ Icc (0:ℝ) (H q), (E q).supportRecord (H q) false 0 ω=(t,Sum.inl (w q))}) :=
  ChanceCycle.complete_cycle E H hH stream hstream failure hmass X Xr rw rv KW Kv bx bW bv lam allowance loading ha hax haW hav htrace htrace0 hrate hKW hKv relation value amplitude hcloseW hclosev hclosex start startError initial Z d hZ reference_integrable error_integrable support vstart valueError initial_value Lx Lv hLx hLv score read error error_nonneg target need requirement held_score computed_bill w output deadline pairs sameGround

/-- 08.29; ORDER L59. P/E: every named moving-race premise is sorted
as in result_08_29_moving_probability_L59. P additionally includes the same
common attribute-route gains, complete pools and response ports for all
three queries. E: hcoupling/hpool/hpositive select PC1.3's positive
reference branches; hroute calibrates its two response targets from those
common routes, referenceWinner interprets higher prize in AC/CE and larger
sector in AE, and strictCycle is PC1.4. We derive the three intended target
advantages and the complete native PC1.7 individual/joint/majority bounds.
Nothing holds the actual relation bank, values, focus or feature supports. -/
@[clause "08.29" 1]
theorem result_08_29_common_attribute_cycle_L59
    (E : (q : Fin 3) → StateExperiment Ω N n T Λ J)
    (H : (q : Fin 3) → ℝ≥0)
    (hH : (q : Fin 3) → (H q) ≤ (E q).horizon)
    (stream : (q : Fin 3) → Set Ω)
    (hstream : (q : Fin 3) → MeasurableSet (stream q))
    (failure : (q : Fin 3) → ℝ)
    (hmass : (q : Fin 3) → 1-(failure q) ≤ (E q).ground.μ.real (stream q))
    (X Xr rw rv KW Kv bx bW bv lam : (q : Fin 3) → ℝ)
    (allowance loading : (q : Fin 3) → CoordinateIndex (Fin N) n T Λ → ℝ)
    (ha : (q : Fin 3) → ∀ c, 0 < (allowance q) c)
    (hax : (q : Fin 3) → ∀ i, (allowance q) (.inr (.inl i)) ≤ (bx q))
    (haW : (q : Fin 3) → ∀ i j, (allowance q) (.inl (i,j)) ≤ (bW q))
    (hav : (q : Fin 3) → ∀ i b a, (allowance q) (.inr (.inr (.inl (i,b,a)))) ≤ (bv q))
    (htrace : (q : Fin 3) → (X q) ≤ (Xr q))
    (htrace0 : (q : Fin 3) → ∀ ω ∈ (stream q), ∀ i l, mindTrace ((E q).start.state ω).val i l ≤ (Xr q))
    (hrate : (q : Fin 3) → ∀ l, (E q).mind.drift.rate l ≤ (lam q))
    (hKW : (q : Fin 3) → 0 ≤ (KW q))
    (hKv : (q : Fin 3) → 0 ≤ (Kv q))
    (relation : (q : Fin 3) → ∀ ω ∈ (stream q), ∀ t ∈ Icc (0 : ℝ) (H q), ∀ s,
      InCorridorBox ((E q).start.state ω).val (X q) (Xr q) (rw q) (rv q) s → ∀ mode : Fin N → ℝ,
      (∀ i, mode i ∈ ({0,1} : Set ℝ)) → ∀ i j,
      |assembledDrift (E q).mind.drift (((E q).supportHistory ω).input t) mode s (.inl (i,j))| ≤ (KW q))
    (value : (q : Fin 3) → ∀ ω ∈ (stream q), ∀ t ∈ Icc (0 : ℝ) (H q), ∀ s,
      InCorridorBox ((E q).start.state ω).val (X q) (Xr q) (rw q) (rv q) s → ∀ mode : Fin N → ℝ,
      (∀ i, mode i ∈ ({0,1} : Set ℝ)) → ∀ i b a,
      |assembledDrift (E q).mind.drift (((E q).supportHistory ω).input t) mode s
        (.inr (.inr (.inl (i,b,a))))| ≤ (Kv q))
    (amplitude : (q : Fin 3) → ∀ ω ∈ (stream q), ∀ t ∈ Icc (0 : ℝ) (H q), ∀ s,
      PhysicalMindState s → InCorridorBox ((E q).start.state ω).val (X q) (Xr q) (rw q) (rv q) s →
      ∀ mode : Fin N → ℝ, (∀ i, mode i ∈ ({0,1} : Set ℝ)) → ∀ c,
      ∑ j, ((E q).mind.amplitude (s,((E q).supportHistory ω).input t,mode) c j)^2 ≤ (loading q) c^2)
    (hcloseW : (q : Fin 3) → (KW q)*(H q)+(bW q) < (rw q))
    (hclosev : (q : Fin 3) → (Kv q)*(H q)+(bv q) < (rv q))
    (hclosex : (q : Fin 3) → ∀ ω ∈ (stream q), ∀ i,
      max (mindActivity ((E q).start.state ω).val i) (1-(E q).mind.drift.activity.g)+2*(bx q) ≤ (X q))
    (start startError : (q : Fin 3) → Fin N → ℝ)
    (initial : (q : Fin 3) → ∀ ω ∈ (stream q), ∀ i,
      |mindActivity ((E q).start.state ω).val i-(start q) i| ≤ (startError q) i)
    (Z d : (q : Fin 3) → ℝ → Fin N → ℝ)
    (hZ : (q : Fin 3) → ∀ t ∈ Icc (0:ℝ) (H q), ∀ i, 0 ≤ (Z q) t i)
    (reference_integrable : (q : Fin 3) → ∀ i, IntervalIntegrable
      (fun t ↦ normalizedTarget (E q).mind.activity.σ (E q).mind.activity.g ((Z q) t) i) volume 0 (H q))
    (error_integrable : (q : Fin 3) → ∀ i, IntervalIntegrable
      (fun t ↦ comparisonTargetError (E q).mind.activity.σ ((Z q) t) ((d q) t) i) volume 0 (H q))
    (support : (q : Fin 3) → ∀ ω ∈ (stream q), ∀ t ∈ Icc (0:ℝ) (H q),
      ∀ s, InCorridorBox ((E q).start.state ω).val (X q) (Xr q) (rw q) (rv q) s →
      ∀ mode : Fin N → ℝ, (∀ i, mode i ∈ ({0,1}:Set ℝ)) → ∀ i,
        |assembledInputs (E q).mind.drift (((E q).supportHistory ω).input t) mode s i-(Z q) t i| ≤ (d q) t i)
    (vstart valueError : (q : Fin 3) → Fin N → Fin n → T → ℝ)
    (initial_value : (q : Fin 3) → ∀ ω ∈ (stream q), ∀ i b a,
      |mindValue ((E q).start.state ω).val i b a-(vstart q) i b a| ≤ (valueError q) i b a)
    (Lx : (q : Fin 3) → Fin N → ℝ)
    (Lv : (q : Fin 3) → Fin N → Fin n → T → ℝ)
    (hLx : (q : Fin 3) → ∀ i, 0 ≤ (Lx q) i)
    (hLv : (q : Fin 3) → ∀ i b a, 0 ≤ (Lv q) i b a)
    (score : (q : Fin 3) → ℝ → Fin N → ℝ)
    (read : (q : Fin 3) → ∀ ω ∈ (stream q), ∀ t ∈ Icc (0:ℝ) (H q),
      ∀ s : PhysicalState N n T Λ, InCorridorBox ((E q).start.state ω).val (X q) (Xr q) (rw q) (rv q) s.val → ∀ i,
      |(E q).mind.reads.output (physicalReadState i s)-(score q) t i| ≤
        (Lx q) i*|mindActivity s.val i-pendingReference (E q) (start q) (Z q) i t|+
          ∑ b, ∑ a, (Lv q) i b a*|mindValue s.val i b a-(vstart q) i b a|)
    (error : (q : Fin 3) → ℝ)
    (error_nonneg : (q : Fin 3) → 0 ≤ (error q))
    (target need : (q : Fin 3) → Fin N → ℝ)
    (requirement : (q : Fin 3) → ∀ i, (error q) < (need q) i)
    (held_score : (q : Fin 3) → ∀ t ∈ Icc (0:ℝ) (H q), ∀ i,
      (score q) t i=referenceActivity (E q).mind.activity.ν ((target q) i) 0 t+(E q).mind.reads.actionBar-(need q) i)
    (computed_bill : (q : Fin 3) → ∀ t ∈ Icc (0:ℝ) (H q), ∀ i,
      pendingScoreBill (E q) (startError q) (Z q) (d q) (allowance q) (valueError q) (Kv q) (Lx q) (Lv q) i t ≤ (error q))
    (w : (q : Fin 3) → Fin N)
    (output : (q : Fin 3) → (E q).mind.reads.outputs (w q)=true)
    (deadline : (q : Fin 3) → (need q) (w q)+(error q) < referenceActivity (E q).mind.activity.ν ((target q) (w q)) 0 (H q))
    (pairs : (q : Fin 3) → ∀ j, j ≠ (w q) → (E q).mind.reads.outputs j=true → 0 < (target q) j →
      ((need q) (w q)+(error q))*(target q) j<((need q) j-(error q))*(target q) (w q))
    (sameGround : ∀ q, (E q).ground.μ=(E 0).ground.μ)
    (baseline prize coupling cutoff : ℝ) (total contrast : Fin 3 → ℝ)
    (ports : Fin 3 → Fin 2 → Fin N)
    (hcoupling : 0 < coupling) (hpool : ∀ q, 0 < total q)
    (hpositive : ∀ q i, 0 < ChanceCycle.queryTargets baseline prize coupling cutoff total contrast q i)
    (hroute : ∀ q i, target q (ports q i)=
      ChanceCycle.queryTargets baseline prize coupling cutoff total contrast q i)
    (referenceWinner : ∀ q, w q=ports q (![0,0,1] q))
    (strictCycle : max (2*contrast 0) (2*contrast 1) < prize/coupling ∧
      prize/coupling < contrast 2) :
    (∀ q, target q (ports q (![1,1,0] q)) < target q (w q)) ∧
(∀ q, 1-min 1 ((failure q)+∑ c ∈ Finset.univ.filter (fun c ↦ (loading q) c ≠ 0), 2*Real.exp (-((allowance q) c^2/(2*(loading q) c^2*(H q))))) ≤ (E q).ground.μ.real {ω | ∃ t ∈ Icc (0:ℝ) (H q), (E q).supportRecord (H q) false 0 ω=(t,Sum.inl (w q))}) ∧
    (1-∑ q, min 1 ((failure q)+∑ c ∈ Finset.univ.filter (fun c ↦ (loading q) c ≠ 0), 2*Real.exp (-((allowance q) c^2/(2*(loading q) c^2*(H q))))) ≤ (E 0).ground.μ.real
      {ω | ∀ q, ∃ t ∈ Icc (0:ℝ) (H q),
        (E q).supportRecord (H q) false 0 ω=(t,Sum.inl (w q))}) ∧
    (∀ q, min 1 ((failure q)+∑ c ∈ Finset.univ.filter (fun c ↦ (loading q) c ≠ 0), 2*Real.exp (-((allowance q) c^2/(2*(loading q) c^2*(H q))))) < 1/2 → 1/2 < (E q).ground.μ.real {ω | ∃ t ∈ Icc (0:ℝ) (H q), (E q).supportRecord (H q) false 0 ω=(t,Sum.inl (w q))}) := by
  have hr := (ChanceCycle.reference_iff baseline prize coupling cutoff total contrast
    hcoupling hpool hpositive).mpr strictCycle
  refine ⟨?_,ChanceCycle.complete_cycle E H hH stream hstream failure hmass X Xr rw rv KW Kv bx bW bv lam allowance loading ha hax haW hav htrace htrace0 hrate hKW hKv relation value amplitude hcloseW hclosev hclosex start startError initial Z d hZ reference_integrable error_integrable support vstart valueError initial_value Lx Lv hLx hLv score read error error_nonneg target need requirement held_score computed_bill w output deadline pairs sameGround⟩
  intro q
  rw [referenceWinner q,hroute,hroute]
  fin_cases q
  · simpa [ChanceCycle.queryTargets] using hr.1
  · simpa [ChanceCycle.queryTargets] using hr.2.1
  · simpa [ChanceCycle.queryTargets] using hr.2.2

/-- 08.29; ORDER L59. P/E: the complete moving common-attribute-route
conditions are exactly those of result_08_29_common_attribute_cycle_L59.
E additionally includes noOptionLinks, the source's zero entering relation
in each direction between the offered responses. The proof retains these
zeros as preparation data and derives the same target and original native
cycle probability conclusions. II remains free to write after presentation;
no circulating option relation, frozen writer or independent race is needed.
This is the conditional native sufficiency claim, not an incidence estimate
for the laboratory population. -/
@[clause "08.29" 5]
theorem result_08_29_no_option_cycle_L59
    (E : (q : Fin 3) → StateExperiment Ω N n T Λ J)
    (H : (q : Fin 3) → ℝ≥0)
    (hH : (q : Fin 3) → (H q) ≤ (E q).horizon)
    (stream : (q : Fin 3) → Set Ω)
    (hstream : (q : Fin 3) → MeasurableSet (stream q))
    (failure : (q : Fin 3) → ℝ)
    (hmass : (q : Fin 3) → 1-(failure q) ≤ (E q).ground.μ.real (stream q))
    (X Xr rw rv KW Kv bx bW bv lam : (q : Fin 3) → ℝ)
    (allowance loading : (q : Fin 3) → CoordinateIndex (Fin N) n T Λ → ℝ)
    (ha : (q : Fin 3) → ∀ c, 0 < (allowance q) c)
    (hax : (q : Fin 3) → ∀ i, (allowance q) (.inr (.inl i)) ≤ (bx q))
    (haW : (q : Fin 3) → ∀ i j, (allowance q) (.inl (i,j)) ≤ (bW q))
    (hav : (q : Fin 3) → ∀ i b a, (allowance q) (.inr (.inr (.inl (i,b,a)))) ≤ (bv q))
    (htrace : (q : Fin 3) → (X q) ≤ (Xr q))
    (htrace0 : (q : Fin 3) → ∀ ω ∈ (stream q), ∀ i l, mindTrace ((E q).start.state ω).val i l ≤ (Xr q))
    (hrate : (q : Fin 3) → ∀ l, (E q).mind.drift.rate l ≤ (lam q))
    (hKW : (q : Fin 3) → 0 ≤ (KW q))
    (hKv : (q : Fin 3) → 0 ≤ (Kv q))
    (relation : (q : Fin 3) → ∀ ω ∈ (stream q), ∀ t ∈ Icc (0 : ℝ) (H q), ∀ s,
      InCorridorBox ((E q).start.state ω).val (X q) (Xr q) (rw q) (rv q) s → ∀ mode : Fin N → ℝ,
      (∀ i, mode i ∈ ({0,1} : Set ℝ)) → ∀ i j,
      |assembledDrift (E q).mind.drift (((E q).supportHistory ω).input t) mode s (.inl (i,j))| ≤ (KW q))
    (value : (q : Fin 3) → ∀ ω ∈ (stream q), ∀ t ∈ Icc (0 : ℝ) (H q), ∀ s,
      InCorridorBox ((E q).start.state ω).val (X q) (Xr q) (rw q) (rv q) s → ∀ mode : Fin N → ℝ,
      (∀ i, mode i ∈ ({0,1} : Set ℝ)) → ∀ i b a,
      |assembledDrift (E q).mind.drift (((E q).supportHistory ω).input t) mode s
        (.inr (.inr (.inl (i,b,a))))| ≤ (Kv q))
    (amplitude : (q : Fin 3) → ∀ ω ∈ (stream q), ∀ t ∈ Icc (0 : ℝ) (H q), ∀ s,
      PhysicalMindState s → InCorridorBox ((E q).start.state ω).val (X q) (Xr q) (rw q) (rv q) s →
      ∀ mode : Fin N → ℝ, (∀ i, mode i ∈ ({0,1} : Set ℝ)) → ∀ c,
      ∑ j, ((E q).mind.amplitude (s,((E q).supportHistory ω).input t,mode) c j)^2 ≤ (loading q) c^2)
    (hcloseW : (q : Fin 3) → (KW q)*(H q)+(bW q) < (rw q))
    (hclosev : (q : Fin 3) → (Kv q)*(H q)+(bv q) < (rv q))
    (hclosex : (q : Fin 3) → ∀ ω ∈ (stream q), ∀ i,
      max (mindActivity ((E q).start.state ω).val i) (1-(E q).mind.drift.activity.g)+2*(bx q) ≤ (X q))
    (start startError : (q : Fin 3) → Fin N → ℝ)
    (initial : (q : Fin 3) → ∀ ω ∈ (stream q), ∀ i,
      |mindActivity ((E q).start.state ω).val i-(start q) i| ≤ (startError q) i)
    (Z d : (q : Fin 3) → ℝ → Fin N → ℝ)
    (hZ : (q : Fin 3) → ∀ t ∈ Icc (0:ℝ) (H q), ∀ i, 0 ≤ (Z q) t i)
    (reference_integrable : (q : Fin 3) → ∀ i, IntervalIntegrable
      (fun t ↦ normalizedTarget (E q).mind.activity.σ (E q).mind.activity.g ((Z q) t) i) volume 0 (H q))
    (error_integrable : (q : Fin 3) → ∀ i, IntervalIntegrable
      (fun t ↦ comparisonTargetError (E q).mind.activity.σ ((Z q) t) ((d q) t) i) volume 0 (H q))
    (support : (q : Fin 3) → ∀ ω ∈ (stream q), ∀ t ∈ Icc (0:ℝ) (H q),
      ∀ s, InCorridorBox ((E q).start.state ω).val (X q) (Xr q) (rw q) (rv q) s →
      ∀ mode : Fin N → ℝ, (∀ i, mode i ∈ ({0,1}:Set ℝ)) → ∀ i,
        |assembledInputs (E q).mind.drift (((E q).supportHistory ω).input t) mode s i-(Z q) t i| ≤ (d q) t i)
    (vstart valueError : (q : Fin 3) → Fin N → Fin n → T → ℝ)
    (initial_value : (q : Fin 3) → ∀ ω ∈ (stream q), ∀ i b a,
      |mindValue ((E q).start.state ω).val i b a-(vstart q) i b a| ≤ (valueError q) i b a)
    (Lx : (q : Fin 3) → Fin N → ℝ)
    (Lv : (q : Fin 3) → Fin N → Fin n → T → ℝ)
    (hLx : (q : Fin 3) → ∀ i, 0 ≤ (Lx q) i)
    (hLv : (q : Fin 3) → ∀ i b a, 0 ≤ (Lv q) i b a)
    (score : (q : Fin 3) → ℝ → Fin N → ℝ)
    (read : (q : Fin 3) → ∀ ω ∈ (stream q), ∀ t ∈ Icc (0:ℝ) (H q),
      ∀ s : PhysicalState N n T Λ, InCorridorBox ((E q).start.state ω).val (X q) (Xr q) (rw q) (rv q) s.val → ∀ i,
      |(E q).mind.reads.output (physicalReadState i s)-(score q) t i| ≤
        (Lx q) i*|mindActivity s.val i-pendingReference (E q) (start q) (Z q) i t|+
          ∑ b, ∑ a, (Lv q) i b a*|mindValue s.val i b a-(vstart q) i b a|)
    (error : (q : Fin 3) → ℝ)
    (error_nonneg : (q : Fin 3) → 0 ≤ (error q))
    (target need : (q : Fin 3) → Fin N → ℝ)
    (requirement : (q : Fin 3) → ∀ i, (error q) < (need q) i)
    (held_score : (q : Fin 3) → ∀ t ∈ Icc (0:ℝ) (H q), ∀ i,
      (score q) t i=referenceActivity (E q).mind.activity.ν ((target q) i) 0 t+(E q).mind.reads.actionBar-(need q) i)
    (computed_bill : (q : Fin 3) → ∀ t ∈ Icc (0:ℝ) (H q), ∀ i,
      pendingScoreBill (E q) (startError q) (Z q) (d q) (allowance q) (valueError q) (Kv q) (Lx q) (Lv q) i t ≤ (error q))
    (w : (q : Fin 3) → Fin N)
    (output : (q : Fin 3) → (E q).mind.reads.outputs (w q)=true)
    (deadline : (q : Fin 3) → (need q) (w q)+(error q) < referenceActivity (E q).mind.activity.ν ((target q) (w q)) 0 (H q))
    (pairs : (q : Fin 3) → ∀ j, j ≠ (w q) → (E q).mind.reads.outputs j=true → 0 < (target q) j →
      ((need q) (w q)+(error q))*(target q) j<((need q) j-(error q))*(target q) (w q))
    (sameGround : ∀ q, (E q).ground.μ=(E 0).ground.μ)
    (baseline prize coupling cutoff : ℝ) (total contrast : Fin 3 → ℝ)
    (ports : Fin 3 → Fin 2 → Fin N)
    (hcoupling : 0 < coupling) (hpool : ∀ q, 0 < total q)
    (hpositive : ∀ q i, 0 < ChanceCycle.queryTargets baseline prize coupling cutoff total contrast q i)
    (hroute : ∀ q i, target q (ports q i)=
      ChanceCycle.queryTargets baseline prize coupling cutoff total contrast q i)
    (referenceWinner : ∀ q, w q=ports q (![0,0,1] q))
    (strictCycle : max (2*contrast 0) (2*contrast 1) < prize/coupling ∧
      prize/coupling < contrast 2)
    (noOptionLinks : ∀ q, ∀ ω ∈ stream q,
      mindRelation ((E q).start.state ω).val (ports q 0) (ports q 1)=0 ∧
      mindRelation ((E q).start.state ω).val (ports q 1) (ports q 0)=0) :
    (∀ q, ∀ ω ∈ stream q,
      mindRelation ((E q).start.state ω).val (ports q 0) (ports q 1)=0 ∧
      mindRelation ((E q).start.state ω).val (ports q 1) (ports q 0)=0) ∧
    ((∀ q, target q (ports q (![1,1,0] q)) < target q (w q)) ∧
(∀ q, 1-min 1 ((failure q)+∑ c ∈ Finset.univ.filter (fun c ↦ (loading q) c ≠ 0), 2*Real.exp (-((allowance q) c^2/(2*(loading q) c^2*(H q))))) ≤ (E q).ground.μ.real {ω | ∃ t ∈ Icc (0:ℝ) (H q), (E q).supportRecord (H q) false 0 ω=(t,Sum.inl (w q))}) ∧
    (1-∑ q, min 1 ((failure q)+∑ c ∈ Finset.univ.filter (fun c ↦ (loading q) c ≠ 0), 2*Real.exp (-((allowance q) c^2/(2*(loading q) c^2*(H q))))) ≤ (E 0).ground.μ.real
      {ω | ∀ q, ∃ t ∈ Icc (0:ℝ) (H q),
        (E q).supportRecord (H q) false 0 ω=(t,Sum.inl (w q))}) ∧
    (∀ q, min 1 ((failure q)+∑ c ∈ Finset.univ.filter (fun c ↦ (loading q) c ≠ 0), 2*Real.exp (-((allowance q) c^2/(2*(loading q) c^2*(H q))))) < 1/2 → 1/2 < (E q).ground.μ.real {ω | ∃ t ∈ Icc (0:ℝ) (H q), (E q).supportRecord (H q) false 0 ω=(t,Sum.inl (w q))})) := by
  exact ⟨noOptionLinks,result_08_29_common_attribute_cycle_L59 E H hH stream hstream failure hmass X Xr rw rv KW Kv bx bW bv lam allowance loading ha hax haW hav htrace htrace0 hrate hKW hKv relation value amplitude hcloseW hclosev hclosex start startError initial Z d hZ reference_integrable error_integrable support vstart valueError initial_value Lx Lv hLx hLv score read error error_nonneg target need requirement held_score computed_bill w output deadline pairs sameGround baseline prize coupling cutoff total contrast ports hcoupling hpool hpositive hroute referenceWinner strictCycle⟩

end
end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory ReceptionExtension
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- 08.25.2; L69. P: Ω,Z and measurable spaces; ell,γ,ε,h with their
sign proofs hell,hγ,hε,hh; original completed Brownian ground G,hG;
any square-integrable complete preparation X,hX, causal world W, finite
horizon H and common instrument. E: old is the entry's all-history input
range u≤2, with nonnegativity supplied by W. Admission, changed W/v and
untested reception, and exact joint law of the entire input/activity/trace/
focus/two-clock record are conclusions. Every own innovation and both
moving writers are retained. Source RV1.2–5; no U premise. -/
@[clause "08.25" 2]
theorem result_08_25_reception_family_L69 {Z : Type*} [MeasurableSpace Z]
    (ell γ ε h : ℝ) (hell : 0<ell) (hγ : 0≤γ) (hε : 0<ε) (hh : 0<h)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (W : ConstructedWorld (mind 0 ε h) G) (X : EquationStart G 2 2 Unit Unit)
    (hX : MemLp (fun ω ↦ (X.state ω).val) 2 G.μ) (H : ℝ≥0)
    (old : ∀ ω hist, ChronologicalHistory hist → ∀ t ∈ Icc (0:ℝ) H, ∀ i,
      strictPastInput W.world t hist ω i≤2)
    (instrument : ((HorizonTime (H:ℝ) → Fin 2 → ℝ) ×
      (HorizonTime (H:ℝ) → Fin 2 → ℝ) × (HorizonTime (H:ℝ) → Fin 2 → Unit → ℝ) ×
      (HorizonTime (H:ℝ) → Fin 2 → ℝ) × (Bool → ℕ → ActionSlot (Fin 2))) → Z) :
    let E := experiment γ ε h hγ hε hh G hG W X hX H
    let E0 := experiment 0 ε h (by norm_num) hε hh G hG W X hX H
    let F := UnitTransport.experiment E ell hell
    InstanceAdmission (family ell γ ε h hell) ∧
    (mindRelation (UnitTransport.state 2 start.val) 0 0=4 ∧
      mindRelation start.val 0 0=2 ∧
      mindValue (UnitTransport.state 2 start.val) 0 0 ()=1/2 ∧
      mindValue start.val 0 0 ()=1 ∧
      (family 2 20 ε h (by norm_num)).drive 3 0 0=46 ∧
      (mind 0 ε h).drive 3 0 0=3) ∧
    G.μ.map (fun ω ↦ instrument
      (fun t ↦ (F.supportHistory ω).input t,
       fun t ↦ mindActivity ((F.supportHistory ω).path ⟨t,t.property.1⟩).val,
       fun t ↦ mindTrace ((F.supportHistory ω).path ⟨t,t.property.1⟩).val,
       fun t ↦ (F.supportHistory ω).pulse t,
       fun c k ↦ F.supportRecord H c k ω))=
    G.μ.map (fun ω ↦ instrument
      (fun t ↦ (E0.supportHistory ω).input t,
       fun t ↦ mindActivity ((E0.supportHistory ω).path ⟨t,t.property.1⟩).val,
       fun t ↦ mindTrace ((E0.supportHistory ω).path ⟨t,t.property.1⟩).val,
       fun t ↦ (E0.supportHistory ω).pulse t,
       fun c k ↦ E0.supportRecord H c k ω)) :=
  admitted_old_family ell γ ε h hell hγ hε hh G hG W X hX H old instrument

/-- 08.25.3; L69. P: Ω and its measurable space, original completed
ground G,hG, and requested positive failure allowance δ,hδ. RV1.5's exact
pair and returned-input protocol are constructed. The parameters, admission,
complete reference/actual error, native score and qualification margins,
both next clocks, one ten-innovation probability bill and post-change TV
bound of RV1.7–9 are all conclusions. The full state and scores are related
to the scaled original own run. No supplied state, winner or chance; no E/U
premise. Old maximal laws are equal by result_08_25_reception_family_L69. -/
@[clause "08.25" 3]
theorem result_08_25_new_input_reversal_L69 (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ h r e ε : ℝ, ∃ hε : 0 < ε, ∃ hh : 0 < h,
      0 < r ∧ r < 1/24 ∧ 0 < e ∧
      h < r/(4*commonB) ∧ h < margin/(24*commonL*commonB) ∧
      e*Real.exp (2*commonL*h) < r/4 ∧
      e*Real.exp (2*commonL*h) < margin*h/24 ∧
      min 1 (20*ε^2*h/e^2) < δ ∧
      (∀ m, InstanceAdmission (newMember m ε h hε hh G hG).mind) ∧
      (1-min 1 (20*ε^2*h/e^2) ≤ G.μ.real (noiseEvent G ε e ⟨2*h,by positivity⟩)) ∧
      (∀ᵐ ω ∂G.μ, ω∈noiseEvent G ε e ⟨2*h,by positivity⟩ → ∀ m : Bool,
        let D := (newExperiment (strength m) ε h (strength_nonnegative m) hε hh G hG).supportHistory ω
        let R := reference (strength m) ε h (strength_nonnegative m) hε hh
        (∀ t : HorizonTime (2*h), ‖D.state t-R.path t‖≤e*Real.exp (2*commonL*h)) ∧
        (∀ i, 1/2 < score (D.state (2*h)) i) ∧
        (if m then margin*h/4 < contrast (D.state (2*h))
          else contrast (D.state (2*h)) < -margin*h/4) ∧
        (∀ c, (newMember m ε h hε hh G hG).supportRecord
          ⟨2*h,by positivity⟩ c 1 ω=(2*h,Sum.inl (winner m)))) ∧
      (∀ᵐ ω ∂G.μ, ∀ m, ∀ t : ℝ≥0, (t:ℝ) ≤ 2*h →
        (((newMember m ε h hε hh G hG).supportHistory ω).path t).val=
        if m then UnitTransport.state 2
          (((newExperiment (strength m) ε h (strength_nonnegative m) hε hh G hG).supportHistory
            ω).path t).val
        else (((newExperiment (strength m) ε h (strength_nonnegative m) hε hh G hG).supportHistory
          ω).path t).val) ∧
      (∀ᵐ ω ∂G.μ, ∀ m, ∀ t : ℝ≥0, (t:ℝ) ≤ 2*h → ∀ c i,
        (newMember m ε h hε hh G hG).mind.reads.scores c
          (((newMember m ε h hε hh G hG).supportHistory ω).path t) i=
        score (((newExperiment (strength m) ε h (strength_nonnegative m) hε hh G hG).supportHistory
          ω).path t).val i) ∧
      (1-min 1 (20*ε^2*h/e^2) ≤ G.μ.real {ω | ∀ m c,
        (newMember m ε h hε hh G hG).supportRecord ⟨2*h,by positivity⟩ c 1 ω=
          (2*h,Sum.inl (winner m))}) ∧
      1-2*min 1 (20*ε^2*h/e^2) ≤ Page.totalVariation
        (G.μ.map ((newMember false ε h hε hh G hG).supportRecord ⟨2*h,by positivity⟩ false 1))
        (G.μ.map ((newMember true ε h hε hh G hG).supportRecord ⟨2*h,by positivity⟩ false 1)) :=
  admitted_new_input G hG δ hδ

/-- 08.28.7; L69. P: Ω,Z and measurable spaces; positive ell,γ,ε,h
and their sign proofs; completed ground G,hG, complete preparation X,hX,
causal W, horizon H and common instrument. E: old is exactly RV1.4's
old input restriction, for every permitted history. The admitted member
has the same entire old record law yet lies outside every finite
composition of full-instance scales, componentwise value scales and read
recalibrations. The preserved reception identity is proved from the
primitive drive, not assumed identification algebra. Source RP1.4–5 and
08.25 RV1.2–4. No U step. -/
@[clause "08.28" 7]
theorem result_08_28_reception_outside_transports_L69 {Z : Type*} [MeasurableSpace Z]
    (ell γ ε h : ℝ) (hell : 0<ell) (hγ : 0<γ) (hε : 0<ε) (hh : 0<h)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (W : ConstructedWorld (mind 0 ε h) G) (X : EquationStart G 2 2 Unit Unit)
    (hX : MemLp (fun ω ↦ (X.state ω).val) 2 G.μ) (H : ℝ≥0)
    (old : ∀ ω hist, ChronologicalHistory hist → ∀ t ∈ Icc (0:ℝ) H, ∀ i,
      strictPastInput W.world t hist ω i≤2)
    (instrument : ((HorizonTime (H:ℝ) → Fin 2 → ℝ) ×
      (HorizonTime (H:ℝ) → Fin 2 → ℝ) × (HorizonTime (H:ℝ) → Fin 2 → Unit → ℝ) ×
      (HorizonTime (H:ℝ) → Fin 2 → ℝ) × (Bool → ℕ → ActionSlot (Fin 2))) → Z) :
    let E := experiment γ ε h hγ.le hε hh G hG W X hX H
    let E0 := experiment 0 ε h (by norm_num) hε hh G hG W X hX H
    let F := UnitTransport.experiment E ell hell
    InstanceAdmission (family ell γ ε h hell) ∧
    (¬Relation.ReflTransGen (fun I J : EquationInstance 2 2 Unit Unit Coord ↦
      (∃ a ha, J=UnitTransport.rescale I a ha) ∨
      (∃ a, J=ValueUnits.rescale I a) ∨
      (∃ hO hY hOL hYL, J=ReadRecalibration.recalibrate I hO hY hOL hYL))
      (mind 0 ε h) (family ell γ ε h hell)) ∧
    G.μ.map (fun ω ↦ instrument
      (fun t ↦ (F.supportHistory ω).input t,
       fun t ↦ mindActivity ((F.supportHistory ω).path ⟨t,t.property.1⟩).val,
       fun t ↦ mindTrace ((F.supportHistory ω).path ⟨t,t.property.1⟩).val,
       fun t ↦ (F.supportHistory ω).pulse t,
       fun c k ↦ F.supportRecord H c k ω))=
    G.μ.map (fun ω ↦ instrument
      (fun t ↦ (E0.supportHistory ω).input t,
       fun t ↦ mindActivity ((E0.supportHistory ω).path ⟨t,t.property.1⟩).val,
       fun t ↦ mindTrace ((E0.supportHistory ω).path ⟨t,t.property.1⟩).val,
       fun t ↦ (E0.supportHistory ω).pulse t,
       fun c k ↦ E0.supportRecord H c k ω)) :=
  nonexhaustive_old_family ell γ ε h hell hγ hε hh G hG W X hX H old instrument

end
end MindFormal


namespace MindFormal
noncomputable section
open MeasureTheory Set ProbabilityTheory Filter
open scoped NNReal Topology

/-- 07.1 clause 1; L77. P: M is the declared candidate domain, P its protocols,
R its measurable records, law the complete law family, allowed the admitted
protocols and f the requested quantity into V. E: constant says precisely that
f is constant on equal-law classes. Equality of quotient points is exactly
equality of all admitted laws, and f factors through this set-theoretic quotient.
No measurable quotient or measurable recovery is asserted or supplied. -/
theorem result_07_1_clause_1_L77 {M P R V : Type*} [MeasurableSpace R]
    (law : P → M → Measure R) (allowed : Set P) (f : M → V)
    (constant : ∀ x y, ObservedQuotient.equivalent law allowed x y → f x = f y) :
    (∀ x y, Quotient.mk (ObservedQuotient.setoid law allowed) x =
      Quotient.mk (ObservedQuotient.setoid law allowed) y ↔
        ObservedQuotient.equivalent law allowed x y) ∧
    ∃ g : Quotient (ObservedQuotient.setoid law allowed) → V,
      ∀ x, g (Quotient.mk (ObservedQuotient.setoid law allowed) x) = f x :=
  ⟨ObservedQuotient.quotient_exact law allowed, ObservedQuotient.factors law allowed f constant⟩

/-- 07.1 clause 2; L77. P: Ω, its measurable space, G and its completed-ground
proof hG are the admitted independent Brownian preparation; H is the finite
record horizon. The explicitly admitted zero-response bank has two content
indices and strictly positive independent value innovations. Its actual timed
native record is measurably discarded to a one-symbol instrument. All finite
words of that deterministic symbol have unnormalized probability one: the
suffix span has dimension one although the content set has size two. This is
an instrument-relative example, with no identification of a predictive basis
with latent contents and no arbitrary native realization premise. -/
theorem result_07_1_clause_2_L77 {Ω : Type*} [MeasurableSpace Ω]
    (G : EquationGround Ω ValueWitnesses.ResponseBanks.Coord)
    (hG : CompletedEquationGround G) (H : ℝ≥0) :
    InstanceAdmission (ValueWitnesses.ResponseBanks.mind false) ∧
    ((ValueWitnesses.ResponseBanks.experiment false G hG H).ground.μ.map
      (fun ω ↦ fun c k ↦
        (ValueWitnesses.ResponseBanks.experiment false G hG H).supportRecord H c k ω)).map
          CoarsenedPrediction.discard = Measure.dirac () ∧
    (∀ w : List Unit, G.μ.real {ω | List.replicate w.length
      (CoarsenedPrediction.discard (fun c k ↦
        (ValueWitnesses.ResponseBanks.experiment false G hG H).supportRecord H c k ω)) = w} = 1) ∧
    Module.finrank ℝ (SuffixTests.space (fun (_ : Fin 2) (_ : List Unit) ↦ (1 : ℝ))) = 1 ∧
    Fintype.card (Fin 2) = 2 := CoarsenedPrediction.compatible_discard G hG H

/-- 07.1 clause 3; L77. P: A and C index symbols and preparations; p gives the
unnormalized probabilities of every continuation-closed word test. For any
finite coefficients a on s and prefixes c,w, E: zero is the stated relation on
all suffixes. Evaluating it at b::z proves the shifted relation. The displayed
linear step acts on the suffix span by that evaluation, without division by a
prefix probability, normalization, or linear-independence assumptions. -/
theorem result_07_1_clause_3_L77 {A C : Type u_1} (p : C → List A → ℝ) :
    (∀ {ι : Type u_2} (s : Finset ι) (a : ι → ℝ) (c : ι → C) (w : ι → List A),
      (∀ z, ∑ i ∈ s, a i * SuffixTests.suffix p (c i) (w i) z = 0) →
      ∀ b z, ∑ i ∈ s, a i * SuffixTests.suffix p (c i) (w i ++ [b]) z = 0) ∧
    ∀ b, ∃ step : SuffixTests.space p →ₗ[ℝ] SuffixTests.space p,
      ∀ f z, (step f).val z = f.val (b :: z) := by
  refine ⟨fun s a c w zero b ↦ SuffixTests.relation_shift p s a c w zero b, ?_⟩
  exact fun b ↦ ⟨SuffixTests.step p b, fun _ _ ↦ rfl⟩

/-- 07.1 clause 4; L77. P: A,C and p are the continuation-closed unnormalized
tests. For every real linear state space V, initial states start, operations op
and linear read out, E: _represents means these operations realize precisely p.
The reachable span maps onto the suffix span, so its rank is bounded by V's
rank, including infinite ranks. The canonical shifts and empty-suffix read
realize the tests. Only the finite-basis conjunct assumes FiniteDimensional;
it supplies a basis of size finrank, not an identification of latent contents. -/
theorem result_07_1_clause_4_L77 {A C : Type u_1} (p : C → List A → ℝ) :
    (∀ {V : Type u_1} [AddCommGroup V] [Module ℝ V] (start : C → V)
      (op : A → V →ₗ[ℝ] V) (out : V →ₗ[ℝ] ℝ)
      (_represents : ∀ c w, out (SuffixTests.run op w (start c)) = p c w),
      (SuffixTests.reachable start op).map (SuffixTests.response op out) = SuffixTests.space p ∧
        Module.rank ℝ (SuffixTests.space p) ≤ Module.rank ℝ V) ∧
    (∀ c w, SuffixTests.read p
      (SuffixTests.run (SuffixTests.step p) w (SuffixTests.initial p c)) = p c w) ∧
    (∀ [FiniteDimensional ℝ (SuffixTests.space p)],
      Nonempty (Module.Basis (Fin (Module.finrank ℝ (SuffixTests.space p))) ℝ
        (SuffixTests.space p))) := by
  refine ⟨fun start op out represents ↦ ⟨SuffixTests.image_reachable p start op out represents,
    SuffixTests.minimal_rank p start op out represents⟩, (SuffixTests.canonical p).1, ?_⟩
  intro
  exact ⟨Module.finBasis ℝ (SuffixTests.space p)⟩

/-- 07.4 clause 1; L77. P: M,P,R,S, their record measurable spaces and the
rich/poor law families share the same candidates, clocks, world, calibration
and read noise; allowed is the matched protocol family and read the retained
record map. E: retains gives the poorer law as its pushforward for each allowed
protocol and member. Richer equivalence classes are contained in poorer ones.
This is weak refinement and asserts no strict separating pair. -/
theorem result_07_4_clause_1_L77 {M P R S : Type*}
    [MeasurableSpace R] [MeasurableSpace S]
    (rich : P → M → Measure R) (poor : P → M → Measure S)
    (allowed : Set P) (read : P → R → S)
    (retains : ∀ p ∈ allowed, ∀ x, poor p x = (rich p x).map (read p)) (x : M) :
    {y | ObservedQuotient.equivalent rich allowed x y} ⊆
      {y | ObservedQuotient.equivalent poor allowed x y} :=
  ObservedQuotient.coarsened_class rich poor allowed read retains x

/-- 07.4 clause 2; L77. P: M,P,R, its measurable space and law fix candidates,
world, clocks and instrument; small and large are protocol families. E: included
is their inclusion. Equal laws on the enlarged experiment family imply equal
laws on the smaller family on this same domain; no automatic strictness follows. -/
theorem result_07_4_clause_2_L77 {M P R : Type*} [MeasurableSpace R]
    (law : P → M → Measure R) {small large : Set P} (included : small ⊆ large)
    {x y : M} (equal : ObservedQuotient.equivalent law large x y) :
    ObservedQuotient.equivalent law small x y := ObservedQuotient.restrict law included equal

/-- 07.4 clause 3; L77. P: Ω,M,P,R,S and their measurable spaces, μ the
matched candidate/protocol preparations, rich their record maps, read the
per-protocol coarsening, small/large the A/B protocol families. E: hrich,hread
are measurability on every A protocol, included is A-protocol inclusion in B and equal is B-law
equivalence. Measure.map composition proves A-law equality on every A protocol.
The mind, clock, calibration and read-noise assignments are held fixed. -/
theorem result_07_4_clause_3_L77 {Ω M P R S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace R] [MeasurableSpace S]
    (μ : P → M → Measure Ω) (rich : P → Ω → R) (read : P → R → S)
    {small large : Set P} (hrich : ∀ p ∈ small, Measurable (rich p))
    (hread : ∀ p ∈ small, Measurable (read p)) (included : small ⊆ large) {x y : M}
    (equal : ObservedQuotient.equivalent (fun p m ↦ (μ p m).map (rich p)) large x y) :
    ObservedQuotient.equivalent (fun p m ↦ (μ p m).map (read p ∘ rich p)) small x y :=
  ObservedQuotient.coarsening_records μ rich read small hrich hread
    (ObservedQuotient.restrict _ included equal)

/-- 07.4 clause 4; L77. P: M,P,R, its measurable space and law are the
matched candidate, protocol and complete-record family; x is a candidate.
E: included restricts large to small. The class under large is contained in the
class under small. Restriction weakly enlarges classes on that same instrument
and world; neither strictness nor a new symmetry of the mind is inferred. -/
theorem result_07_4_clause_4_L77 {M P R : Type*} [MeasurableSpace R]
    (law : P → M → Measure R) {small large : Set P} (included : small ⊆ large) (x : M) :
    {y | ObservedQuotient.equivalent law large x y} ⊆
      {y | ObservedQuotient.equivalent law small x y} :=
  fun _ h ↦ ObservedQuotient.restrict law included h

/-- 08.18 clause 1; L77. P: X,Y and their measurable spaces are the fixed raw
experiment and complete-record spaces; κ is the one specified common Markov
kernel, with its IsMarkovKernel field. μ,ν,μn,νn and their probability instances
are the limiting and approximating experiment laws, indexed by I along the
nontrivial limit filter l. E: equal gives equality of the κ-record laws at
every index; left_limit and right_limit are input TV limits.
TV uses measurable tests in [0,1]. The same kernel contracts TV for all arms
and indices and preserves equality at the limits. Kernel existence is supplied,
not asserted from state-dependent admission by this clause. -/
@[clause "08.18" 1]
theorem result_08_18_clause_1_L77 {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel X Y) [IsMarkovKernel κ]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {I : Type*} (l : Filter I) [NeBot l]
    (μn νn : I → Measure X) [∀ n, IsProbabilityMeasure (μn n)]
    [∀ n, IsProbabilityMeasure (νn n)]
    (equal : ∀ n, κ ∘ₘ μn n = κ ∘ₘ νn n)
    (left_limit : Tendsto (fun n ↦ RecordTotalVariation.tv μ (μn n)) l (𝓝 0))
    (right_limit : Tendsto (fun n ↦ RecordTotalVariation.tv (νn n) ν) l (𝓝 0)) :
    (∀ (α β : Measure X) [IsProbabilityMeasure α] [IsProbabilityMeasure β],
      RecordTotalVariation.tv (κ ∘ₘ α) (κ ∘ₘ β) ≤ RecordTotalVariation.tv α β) ∧
    κ ∘ₘ μ = κ ∘ₘ ν :=
  ⟨RecordTotalVariation.contraction κ,
    RecordTotalVariation.equal_limits κ μ ν l μn νn equal left_limit right_limit⟩

/-- 08.18 clause 2; L77. P: Y with its measurable space, target record laws
ρ₀,ρ₁ and common candidate record law Q, all probability measures; δ is the
target separation. E: separated certifies δ ≤ TV(ρ₀,ρ₁). The triangle
inequality forces at least one TV error to be at least δ/2. These may be the
limiting record laws from clause 1. No native target pair, numerical separator
or Brownian observation kernel is constructed or assumed to follow from this
conditional distance statement. -/
@[clause "08.18" 2]
theorem result_08_18_clause_2_L77 {Y : Type*} [MeasurableSpace Y]
    (ρ₀ ρ₁ Q : Measure Y) [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ρ₁]
    [IsProbabilityMeasure Q] {δ : ℝ} (separated : δ ≤ RecordTotalVariation.tv ρ₀ ρ₁) :
    δ / 2 ≤ RecordTotalVariation.tv ρ₀ Q ∨ δ / 2 ≤ RecordTotalVariation.tv Q ρ₁ :=
  RecordTotalVariation.separation ρ₀ ρ₁ Q separated

end
end MindFormal


namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

/-- 08.18 clause 6; L80. P: a fixed measurable mark instrument J (in
particular the source Euclidean posts), baseline b, and mark probability mu.
E: the same supplied Markov observation kernel for every parameter and both
histories; no observation kernel is constructed here. U: the packet measure,
initial mixture, Poisson count of mean 2*eps, independent uniform finite time
and mark arrays, chronological sorting, measurable common history, agreement
mass, bounded-test TV estimate and kernel transfer are constructed below.
All times in [0,2] use the SAME packet; this is a whole-history coupling.
The endpoint eps=0 is the constant stream and eps=1 permits a vacuous bound.
No admitted separated target pair, general parameter kernel, or intrinsic
noise law is supplied by this particular exogenous preparation. -/
@[clause "08.18" 6]
theorem result_08_18_clause_6_L80 {J Y : Type*}
    [MeasurableSpace J] [MeasurableSingletonClass J] [MeasurableSpace Y]
    (b : J) (mu : Measure J) [IsProbabilityMeasure mu]
    (kappa : Kernel (Icc (0:ℝ) 2 → J) Y) [IsMarkovKernel kappa] :
    Measurable (RefreshStream.stream (J := J)) ∧
    (∀ (eps : ℝ≥0),eps ≤ 1 →
      IsProbabilityMeasure (RefreshStream.coupling eps b mu) ∧
      (∀ k : ℕ,RefreshStream.coupling eps b mu {p | p.1=k} =
        (poissonMeasure (2*eps)) {k}) ∧
      (∀ n : ℕ,∀ᵐ p ∂ RefreshStream.fibreLaw eps b mu n,
        ∀ i,p.2.1 i ∈ Icc (0:ℝ) 2) ∧
      (1-(eps:ℝ))*Real.exp (-2*(eps:ℝ)) ≤
        (RefreshStream.coupling eps b mu).real (RefreshStream.good b) ∧
      RecordTotalVariation.tv (RefreshStream.law eps b mu) (Measure.dirac (fun _ ↦ b)) ≤
        RefreshStream.error eps ∧
      RecordTotalVariation.tv (kappa ∘ₘ RefreshStream.law eps b mu)
        (kappa ∘ₘ Measure.dirac (fun _ ↦ b)) ≤ RefreshStream.error eps) ∧
    (∀ {p : RefreshStream.Sample J},p ∈ RefreshStream.good b →
      RefreshStream.stream p = fun _ ↦ b) ∧
    (∀ n (p : RefreshStream.Fibre J n),
      (RefreshStream.ordered p).Perm (List.ofFn fun i ↦ (p.2.1 i,p.2.2 i)) ∧
      (RefreshStream.ordered p).length=n ∧
      (RefreshStream.ordered p).Pairwise (fun a b ↦ a.1 ≤ b.1)) ∧
    RefreshStream.law 0 b mu = Measure.dirac (fun _ ↦ b) ∧
    RecordTotalVariation.tv (RefreshStream.law 1 b mu) (Measure.dirac (fun _ ↦ b)) ≤ 1 ∧
    Tendsto (fun eps : ℝ≥0 ↦ RecordTotalVariation.tv (RefreshStream.law eps b mu)
      (Measure.dirac (fun _ ↦ b))) (𝓝 0) (𝓝 0) ∧
    Tendsto (fun eps : ℝ≥0 ↦ RecordTotalVariation.tv (kappa ∘ₘ RefreshStream.law eps b mu)
      (kappa ∘ₘ Measure.dirac (fun _ ↦ b))) (𝓝 0) (𝓝 0) := by
  refine ⟨RefreshStream.stream_measurable,fun eps he ↦ ?_,
    RefreshStream.agreement_on_good b,?_,RefreshStream.law_zero b mu,
    RefreshStream.tv_one b mu,RefreshStream.tv_tendsto b mu,
    RefreshStream.kernel_tendsto kappa b mu⟩
  · exact ⟨RefreshStream.coupling_probability eps he b mu,
      RefreshStream.count_atom eps he b mu,RefreshStream.fibre_times_in_window eps he b mu,
      RefreshStream.good_mass_lower eps he b mu,RefreshStream.tv_bound eps he b mu,
      RefreshStream.kernel_bound kappa eps he b mu⟩
  · intro n p
    exact ⟨RefreshStream.ordered_perm p,RefreshStream.ordered_length p,RefreshStream.ordered_times p⟩

end
end MindFormal


namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory RV1Completion
open scoped NNReal BigOperators Matrix

/-- 08.25 clause 1; L493. P: Ω,N,n,T,Λ,J describe complete admitted
StateExperiments; P indexes the entire specified permitted protocol family C,
H its certified horizons, Y the retained record spaces, κ the common
candidate-independent kernels and read the requested quantity. Permitted C H
retains one mind across protocols and the complete causal world/start/own run.
The maximal record contains all inputs, activities, traces, focus and every
slot/absence of both native clocks. E: the fiber criterion is set theoretic;
Nonempty R totalizes recovery off the observed image. U: exact recovery is
possible iff read is constant on every equal-family-law fiber, equivalently
every identified set is a subsingleton. Measurable observation and measurable
recovery are SEPARATE premises in the last conjunct. No measurable choice,
finite-sample estimator, or population law from a single path is inferred. -/
@[clause "08.25" 1]
theorem result_08_25_clause_1_L493 {Ω : Type*} [MeasurableSpace Ω]
    {N n : ℕ} {T Λ J P : Type*} [Fintype T] [Fintype Λ] [Fintype J]
    {Y : P → Type*} [∀ p, MeasurableSpace (Y p)] {R : Type*} [Nonempty R]
    (C : Set (P → StateExperiment Ω N n T Λ J)) (H : P → ℝ≥0)
    (κ : ∀ p, Kernel (MaximalRecord N Λ (H p)) (Y p)) (read : Permitted C H → R) :
    ((∃ recover : (∀ p, Measure (Y p)) → R,
      ∀ e : Permitted C H, recover (protocolLaws H κ e.val) = read e) ↔
      ∀ e e' : Permitted C H,
        (∀ p, κ p ∘ₘ (e.val p).ground.μ.map (maximalRecord (e.val p) (H p)) =
          κ p ∘ₘ (e'.val p).ground.μ.map (maximalRecord (e'.val p) (H p))) → read e = read e') ∧
    ((∃ recover : (∀ p, Measure (Y p)) → R,
      ∀ e : Permitted C H, recover (protocolLaws H κ e.val) = read e) ↔
      ∀ law, (RV1Completion.identified C H κ law read).Subsingleton) ∧
    (∀ [MeasurableSpace (Permitted C H)] [MeasurableSpace (∀ p, Measure (Y p))]
      [MeasurableSpace R] (recover : (∀ p, Measure (Y p)) → R),
      Measurable (fun e : Permitted C H ↦ protocolLaws H κ e.val) → Measurable recover →
      (∀ e : Permitted C H, recover (protocolLaws H κ e.val) = read e) → Measurable read) := by
  refine ⟨criterion C H κ read,fiber_criterion C H κ read,?_⟩
  intro _ _ _ recover ho hr hf
  exact measurable_factorization _ read recover ho hr hf

/-- 08.25 clause 4; L493. P: ell,γ,ε,h are the installed moving reception
family's scale, untested reception, positive noise and release duration;
G,hG,W,X,hX,H,old are any completed ground, causal old-range world,
square-integrable complete preparation and horizon of that original family.
κ is any common observation kernel on the ACTUAL full maximal old record.
E: hell,hγ,hε,hh and old retain the exact installed construction's premises;
old bounds every chronological action history, not just a selected path.
U: old_maximal_law derives equality of all five native fields before the
common kernel is applied. This covers arbitrary Markov observation noise,
filtering/coarsening and every compatible old protocol; no unrelated supplied
law equality, sampled clock slot, held learning or new native run is used. -/
@[clause "08.25" 4]
theorem result_08_25_clause_4_L493 {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    (ell γ ε h : ℝ) (hell : 0<ell) (hγ : 0≤γ) (hε : 0<ε) (hh : 0<h)
    (G : EquationGround Ω ReceptionExtension.Coord) (hG : CompletedEquationGround G)
    (W : ConstructedWorld (ReceptionExtension.mind 0 ε h) G)
    (X : EquationStart G 2 2 Unit Unit) (hX : MemLp (fun ω ↦ (X.state ω).val) 2 G.μ)
    (H : ℝ≥0)
    (old : ∀ ω hist, ChronologicalHistory hist → ∀ t ∈ Icc (0:ℝ) H, ∀ i,
      strictPastInput W.world t hist ω i≤2)
    (κ : Kernel (MaximalRecord 2 Unit H) Z) :
    let E := ReceptionExtension.experiment γ ε h hγ hε hh G hG W X hX H
    let E0 := ReceptionExtension.experiment 0 ε h (by norm_num) hε hh G hG W X hX H
    let F := UnitTransport.experiment E ell hell
    κ ∘ₘ G.μ.map (maximalRecord F H) = κ ∘ₘ G.μ.map (maximalRecord E0 H) :=
  old_kernel ell γ ε h hell hγ hε hh G hG W X hX H old κ

/-- 08.25 clause 5; L493. P: D is a completely calibrated instantaneous
native design, over all N contents and all columns K; A carries independently
known structural restrictions. D contains one common admitted mind, each
complete original experiment/start, sample, certified time, native input and
focus, full physical state, full value bank and residue, known σ,ν,g and
ReLU. E: D.interior and D.active require every pool member interior with a
positive target; D.calibrated supplies the exact conditional I field, and
D.matched requires the SAME unknown instantaneous row across columns.
U: t=x+b/ν+g equals I/P, 1-sum t is positive, P=σ/(1-sum t); subtracting
the known drive and residue gives row*X=z. Its exact fiber is row+null(X),
intersected with A; full row rank gives z Xᵀ (X Xᵀ)⁻¹ and a singleton fiber.
There is no learning-episode hold or derivative of a noisy observed path.
Only exact data/design are used. RV1.12 estimation bounds would additionally
need calibration/drive/residue error and design perturbation/rank margins;
no approximate-design or finite-data estimator conclusion is asserted. -/
@[clause "08.25" 5]
theorem result_08_25_clause_5_L493 {Ω : Type*} [MeasurableSpace Ω]
    {N n : ℕ} {T Λ J K : Type*} [Fintype T] [Fintype Λ] [Fintype J] [Fintype K]
    (D : CalibratedDesign (Ω:=Ω) (N:=N) (n:=n) (T:=T) (Λ:=Λ) (J:=J) (K:=K))
    (A : Set (Fin N → ℝ)) :
    (∀ k, FieldInverse D.mind.activity (mindActivity (D.state k)) (D.field k)
      (assembledInputs D.mind.drift (D.input k) (D.pulse k) (D.state k))) ∧
    D.row ᵥ* D.design = D.residual ∧
    {w | w ᵥ* D.design = D.residual} =
      {w | ∃ h : Fin N → ℝ, h ᵥ* D.design = 0 ∧ w = D.row+h} ∧
    A ∩ {w | w ᵥ* D.design = D.residual} =
      A ∩ {w | ∃ h : Fin N → ℝ, h ᵥ* D.design = 0 ∧ w = D.row+h} ∧
    (D.design.rank = N →
      D.row = D.residual ᵥ* (D.design.transpose * (D.design * D.design.transpose)⁻¹) ∧
      {w | w ᵥ* D.design = D.residual} =
        {D.residual ᵥ* (D.design.transpose * (D.design * D.design.transpose)⁻¹)}) :=
  D.recovery A

/-- 08.25 clause 6; L493. P: F indexes the known features, M the specified
menus, φ their calibrated feature vectors, bar the known common threshold,
report the observed act or deferral and A the normalizations/restrictions.
One common θ is fitted across all menus. E: h_static is precisely the named
noiseless comparison evaluated by staticCode: coefficients and scores fixed,
no innovations, learning/attention contributions held, action-insensitive
menu, common known preparation and one known released race. It is not an
admitted C2 trajectory or an inference that a noisy first-passage choice
suppresses its noise. valid supplies only menu membership of reported acts.
U: the fitted coefficient set is exactly RV1.13's intersection: qualification,
weak dominance over every offered rival, strict dominance against every
earlier-priority rival, and strict all-below-bar deferral. The last outside
label loses equality to qualifying acts. No uniqueness follows from rank. -/
@[clause "08.25" 6]
theorem result_08_25_clause_6_L493 {N : ℕ} {F M : Type*} [Fintype F]
    (A : Set (F → ℝ)) (menu : M → Finset (Fin N)) (φ : M → Fin N → F → ℝ)
    (bar : ℝ) (report : M → Option (Fin N))
    (valid : ∀ m a, report m = some a → a ∈ menu m) :
    {θ ∈ A | ∀ m, staticCode (menu m) (linearScore θ (φ m)) bar = RevealedChoice.reportCode (report m)} =
    {θ ∈ A | ∀ m, match report m with
      | none => ∀ j ∈ menu m, linearScore θ (φ m) j < bar
      | some a => bar ≤ linearScore θ (φ m) a ∧
        (∀ j ∈ menu m, 0 ≤ ∑ f, θ f * (φ m a f - φ m j f)) ∧
        (∀ j ∈ menu m, j<a → 0 < ∑ f, θ f * (φ m a f - φ m j f))} :=
  coefficient_set A menu φ bar report valid

/-- 08.25 clause 7; L493. P: bar<0 is the source's common static threshold;
ε,h and their positivity give the existing admitted reception family.
E: the four h_static acts use the same two-state features with utility
anchors zero and one, probabilities (p,1-p), and fixed threshold/priority;
the static comparison makes no C2 admission assertion. U: p=3/5 and 4/5
agree on EVERY menu, with positive normalized weights and fixed anchors,
but even their score at act 2 differs. No function of the whole ordinal
table recovers their exact calibrated score vector. Separately, the installed
positive-noise native minds have identical static V tables at every complete
physical state yet different exact conditional I coefficients at the SAME
source preparation and new input, with all activities interior and all
targets positive. There is no recovery of that field from their static table.
No assertion of different fields on the tested old input range is made;
conditional-field probes and known drive/calibration are extra information. -/
@[clause "08.25" 7]
theorem result_08_25_clause_7_L493 (bar ε h : ℝ) (hbar : bar<0) (hε : 0<ε) (hh : 0<h) :
    (∀ p ∈ Ioo (1/2:ℝ) 1, (∀ i, 0<anchorWeights p i) ∧ (∑ i, anchorWeights p i)=1) ∧
    (∀ p, linearScore (anchorWeights p) anchorFeatures 0=0 ∧
      linearScore (anchorWeights p) anchorFeatures 3=1) ∧
    anchorTable bar (3/5) = anchorTable bar (4/5) ∧
    linearScore (anchorWeights (3/5)) anchorFeatures 2 ≠
      linearScore (anchorWeights (4/5)) anchorFeatures 2 ∧
    (¬∃ recover : (Finset (Fin 4) → Fin 5) → (Fin 4 → ℝ),
      ∀ p ∈ Ioo (1/2:ℝ) 1, recover (anchorTable bar p) = linearScore (anchorWeights p) anchorFeatures) ∧
    InstanceAdmission (ReceptionExtension.mind (3/5) ε h) ∧
    InstanceAdmission (ReceptionExtension.mind (4/5) ε h) ∧
    (∀ (s : PhysicalState 2 2 Unit Unit) (c : Bool) (menu : Finset (Fin 2)),
      staticCode menu ((ReceptionExtension.mind (3/5) ε h).reads.scores c s)
        (ReceptionExtension.mind (3/5) ε h).reads.actionBar =
      staticCode menu ((ReceptionExtension.mind (4/5) ε h).reads.scores c s)
        (ReceptionExtension.mind (4/5) ε h).reads.actionBar) ∧
    receptionField (3/5) ε h ≠ receptionField (4/5) ε h ∧
    (∀ i, 0 < mindActivity ReceptionExtension.start.val i) ∧
    (∀ γ ∈ ({3/5,4/5}:Set ℝ), ∀ i, 0 < normalizedTarget
      (ReceptionExtension.mind γ ε h).activity.σ (ReceptionExtension.mind γ ε h).activity.g
      (assembledInputs (ReceptionExtension.mind γ ε h).drift
        ReceptionExtension.inputAfter ReceptionExtension.firstFocus ReceptionExtension.start.val) i) ∧
    (¬∃ recover : (Finset (Fin 2) → Fin 3) → ℝ,
      ∀ γ ∈ ({3/5,4/5}:Set ℝ), recover (receptionStaticTable γ ε h) = receptionField γ ε h) := by
  have ha := anchored_counterexample bar hbar
  have hf := native_field_contrast ε h
  exact ⟨ha.1,ha.2.1,ha.2.2.1,ha.2.2.2.2.1,ha.2.2.2.2.2.1,
    ReceptionExtension.admitted (by norm_num) hε hh,ReceptionExtension.admitted (by norm_num) hε hh,
    native_static_equal ε h,hf.1,hf.2.1,hf.2.2,no_field_calibration ε h⟩

/-- 08.25 clause 8; L493. P: bar,hbar specify the anchored h_static
comparison. ε,h,hε,hh,G,hG,W,X,hX,H,old,κ retain the installed full moving
family's common ground, complete causal old-range protocols, matched full
preparations, own positive innovations and common maximal-record instrument.
E: the static comparison is a noiseless reference only; the native minds
are independently admitted complete C2 instances and are never held static.
U: fixed utility units and all static menus still leave weights 3/5 versus
4/5 nonunique; no table recovery of the normalized weights exists. The
installed untested-reception family separately gives two DISTINCT admitted
internal minds, even at the same scale, with equal actual old maximal kernel
laws for EVERY compatible old protocol/preparation/horizon and equal static
V comparisons at every physical state/menu. Their new-input conditional
fields differ. Thus the old account's predictive sufficiency, even with all
activity/trace/focus/event records, does not identify its off-range mechanism.
The confirmed full-family .2 and native new-input reversal .3 are reused
unchanged; no new first-act/noise certificate is claimed here. -/
@[clause "08.25" 8]
theorem result_08_25_clause_8_L493 {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    (bar ε h : ℝ) (hbar : bar<0) (hε : 0<ε) (hh : 0<h)
    (G : EquationGround Ω ReceptionExtension.Coord) (hG : CompletedEquationGround G)
    (W : ConstructedWorld (ReceptionExtension.mind 0 ε h) G)
    (X : EquationStart G 2 2 Unit Unit) (hX : MemLp (fun ω ↦ (X.state ω).val) 2 G.μ)
    (H : ℝ≥0)
    (old : ∀ ω hist, ChronologicalHistory hist → ∀ t ∈ Icc (0:ℝ) H, ∀ i,
      strictPastInput W.world t hist ω i≤2)
    (κ : Kernel (MaximalRecord 2 Unit H) Z) :
    let E := ReceptionExtension.experiment (3/5) ε h (by norm_num) hε hh G hG W X hX H
    let F := ReceptionExtension.experiment (4/5) ε h (by norm_num) hε hh G hG W X hX H
    anchorTable bar (3/5) = anchorTable bar (4/5) ∧
    anchorWeights (3/5) ≠ anchorWeights (4/5) ∧
    (¬∃ recover : (Finset (Fin 4) → Fin 5) → (Fin 2 → ℝ),
      ∀ p ∈ Ioo (1/2:ℝ) 1, recover (anchorTable bar p) = anchorWeights p) ∧
    InstanceAdmission (ReceptionExtension.mind (3/5) ε h) ∧
    InstanceAdmission (ReceptionExtension.mind (4/5) ε h) ∧
    ReceptionExtension.mind (3/5) ε h ≠ ReceptionExtension.mind (4/5) ε h ∧
    (∀ (s : PhysicalState 2 2 Unit Unit) (c : Bool) (menu : Finset (Fin 2)),
      staticCode menu ((ReceptionExtension.mind (3/5) ε h).reads.scores c s)
        (ReceptionExtension.mind (3/5) ε h).reads.actionBar =
      staticCode menu ((ReceptionExtension.mind (4/5) ε h).reads.scores c s)
        (ReceptionExtension.mind (4/5) ε h).reads.actionBar) ∧
    receptionField (3/5) ε h ≠ receptionField (4/5) ε h ∧
    κ ∘ₘ G.μ.map (maximalRecord E H) = κ ∘ₘ G.μ.map (maximalRecord F H) := by
  have ha := anchored_counterexample bar hbar
  exact ⟨ha.2.2.1,ha.2.2.2.1,ha.2.2.2.2.2.2,
    native_counterpair ε h hε hh G hG W X hX H old κ⟩

end
end MindFormal


namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld
open scoped NNReal BigOperators
open ItoFiltration

/-- 17.18 clause 1; ORDER L510. P: E and E' are arbitrary admitted
heterogeneous two-trader native experiments on their original probability
and common Brownian grounds, with finite state indices and countably many
original sources J. Each may independently use the constructed primitive
world route or the separately stipulated well-posed complete route. Both
native clocks, full II/III writers, returns, inherited releases and actual
raw input samples are retained. P and P' are their specified one-good
protocols, with feasible cash and ownership, represented agreements,
actual two-sided assent, funding and settlement; m is the finite deadline.
H: C gives the source's native awareness, first-event, rival and release
margins on certified successful records, no reversal through this deadline,
and deterministic lower hazards p at entry-measurable certified survivors
of the actual offer kernels. Their only conditioning information is enter;
there is no conditioning on future certificate validity. C' gives the
initial-target arm's native reverse barriers. hi assigns its initial owner
to the common target true; ho and ho' make the final owners measurable.
hf and hf' bound the two assignments' separate accumulated failure events
by epsilon and epsilon'. No independence, exhaustive offers, favorable
acquisition from a blank start, homogeneous restart, fixed price, or
whole-run certificate is imposed. C: the first wrong-owner probability is
at most the deterministic product plus its failure bill; the initial-target
arm pays only its own bill; final-owner total variation is bounded by the
product plus both bills, clipped at one. Each bill is charged once. The
constructed prepared two-heterogeneous-trader native feasibility instance,
with positive original innovations, funded actual settlement and both
initial ownership arms, is exists_prepared_finite_comparison; no preparation
acquisition is asserted there. This tag claims only .1, not the other seven
clauses of 17.18, payment-law equality or a whole-run conclusion. -/
@[clause "17.18" 1]
theorem result_17_18_clause_1_L510
    {Ω Ω' J : Type*} [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω']
    [Countable J] {N n : Bool → ℕ} {V Λ : Bool → Type*}
    [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {ℱ : Filtration ℝ≥0 mΩ} {ℱ' : Filtration ℝ≥0 mΩ'}
    {B : J → ℝ≥0 → Ω → ℝ} {B' : J → ℝ≥0 → Ω' → ℝ}
    {hB : BrownianFiltration μ ℱ B} {hB' : BrownianFiltration μ' ℱ' B'}
    {X Mark : Type*} [MeasurableSpace X] [MeasurableSpace Mark]
    [StandardBorelSpace Mark] [Nonempty Mark]
    (E : NativeExperiment (A := Bool) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (E' : NativeExperiment (A := Bool) (N := N) (n := n) (V := V) (Λ := Λ) hB')
    (P : NativeTradeProtocol E.observed) (P' : NativeTradeProtocol E'.observed)
    (m : ℕ) (p : ℕ → ℝ)
    (C : P.FiniteOpportunities (X := X) (Mark := Mark) m p)
    (C' : P'.FiniteProtection m)
    (hi : ∀ ω, (P'.initial ω).owner = true)
    (ho : Measurable (P.owner m)) (ho' : Measurable (P'.owner m))
    {epsilon epsilon' : ℝ} (hf : μ.real (C.failed m) ≤ epsilon)
    (hf' : μ'.real (C'.failed m) ≤ epsilon') :
    μ.real {ω | P.owner m ω ≠ true} ≤ (∏ k ∈ Finset.range m, (1 - p k)) + epsilon ∧
    μ'.real {ω | P'.owner m ω ≠ true} ≤ epsilon' ∧
    Page.totalVariation (μ.map (P.owner m)) (μ'.map (P'.owner m)) ≤
      min 1 ((∏ k ∈ Finset.range m, (1 - p k)) + epsilon + epsilon') :=
  GroupsTrade.finite_native_owner_comparison E E' P P' m p C C' hi ho ho' hf hf'

end
end MindFormal
