import MindFormal.Chapters.Ch15.NativeSettlement
import MindFormal.Chapters.Ch15.NativeDelayPriceBrackets
import MindFormal.Chapters.Ch15.NativePriceBrackets
import MindFormal.Chapters.Ch15.CostlyRefusal
import MindFormal.Chapters.Ch15.DelayEstimates
import MindFormal.Chapters.Ch15.DelayPrices
import MindFormal.Chapters.Ch15.DelayWrites
import MindFormal.Chapters.Ch15.GaussianRefusal
import MindFormal.Chapters.Ch15.RefusalAcquisition
import MindFormal.Chapters.Ch15.ContrastMargin
import MindFormal.Chapters.Ch15.DistributionRead
import MindFormal.Chapters.Ch15.EventError
import MindFormal.Chapters.Ch15.ExperienceNativeWrites
import MindFormal.Chapters.Ch15.ExposureOrder
import MindFormal.Chapters.Ch15.FamilyReads
import MindFormal.Chapters.Ch15.FixedTraders
import MindFormal.Chapters.Ch15.ForecastAttenuation
import MindFormal.Chapters.Ch15.FourHistoryAttenuation
import MindFormal.Chapters.Ch15.FullComparison
import MindFormal.Chapters.Ch15.FullRelease
import MindFormal.Chapters.Ch15.GaussianAllocation
import MindFormal.Chapters.Ch15.GaussianMargins
import MindFormal.Chapters.Ch15.HeldExposure
import MindFormal.Chapters.Ch15.HeldStructure
import MindFormal.Chapters.Ch15.LinearContrast
import MindFormal.Chapters.Ch15.MatchedPrice
import MindFormal.Chapters.Ch15.NativeFamilyProbabilities
import MindFormal.Chapters.Ch15.NativeMargins
import MindFormal.Chapters.Ch15.NativePriceBands
import MindFormal.Chapters.Ch15.NativeRoute
import MindFormal.Chapters.Ch15.NativeTransfer
import MindFormal.Chapters.Ch15.NativeTube
import MindFormal.Chapters.Ch15.NativeWindows
import MindFormal.Chapters.Ch15.NormalQuantile
import MindFormal.Chapters.Ch15.OwnershipAccounting
import MindFormal.Chapters.Ch15.PairedNativeWrites
import MindFormal.Chapters.Ch15.PreservedRoute
import MindFormal.Chapters.Ch15.ReadBills
import MindFormal.Chapters.Ch15.SettlementRead
import MindFormal.Chapters.Ch15.StoppedComparison
import MindFormal.Chapters.Ch15.StoppedMargins
import MindFormal.Chapters.Ch07.CoupledRecall
import MindFormal.Chapters.Ch15.Certificate
import MindFormal.Chapters.Ch15.Directions
import MindFormal.Chapters.Ch15.NextAcceptance
import MindFormal.Chapters.Ch15.Reservation
import MindFormal.Chapters.Ch15.Transactions
import MindFormal.Chapters.Ch15.Writes
import MindTag
import MindFormal.Example.ContractPresentation.CounterNative
import MindFormal.Chapters.Ch15.ContractPresentation.Support
import MindFormal.Chapters.Ch15.ContractCompletion.Clauses
import MindFormal.Chapters.Ch15.ReceiptTiming.Case
import MindFormal.Chapters.Ch15.RedundantPrice.Statements
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Chapter 15: L32 statements and readings, applying existing proofs unchanged.
Entry-only tags keep their exact narrower scope; clause tags await the reader. -/
namespace MindFormal
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
attribute [local instance] Classical.propDecidable
universe u_1 u_2 u_3 u_4 u_5 u_6 u_7 u_8 u_9 u_10 u_11 u_12 u_13 u_14 u_15 u_16

/-- 17.10; ORDER L32. P: E is any admitted StateExperiment on its own noise, omega a draw, t0,t1 the
offer/return endpoints and i,j,b,a the receiver, sender, kind and horizon. E: h0 and h01 order a
nonnegative interval. The three conjuncts retain both complete writers, all rates and actual
innovations, and D4 presence velocity. No gain, value, attention or act is held. Named
parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`,
`_inst_3`, `E`, `ω`, `t0`, `t1`, `h0`, `h01`, `i`, `j`, `b`, `a`. Existing source:
Transactions.offer_writes_own. -/
@[clause "17.10" 1 2 3]
theorem result_17_10_offer_writes
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (t0 t1 : ℝ) (h0 : OfNat.ofNat 0 ≤ t0) (h01 : t0 ≤ t1)
      (i j : Fin N) (b : Fin n) (a : T) :
    have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
      G.W t1 i j - G.W t0 i j =
          (∫ (t : ℝ) in t0..t1,
              MindFormal.currentGain G.data (G.input t) (DFunLike.coe G.state t) *
                ((OfNat.ofNat 1 - G.data.β) * G.p t j * (G.e t i - ∑ l : Fin N, G.W t i l * G.x t l) +
                  G.data.β * G.x t i * (G.p t j - G.W t i j))) +
            (DFunLike.coe G.driver t1.toNNReal (Sum.inl (i, j)) - DFunLike.coe G.driver t0.toNNReal (Sum.inl (i, j))) ∧
        G.v t1 i b a - G.v t0 i b a =
            (∫ (t : ℝ) in t0..t1,
                G.p t i * G.data.η b *
                  G.data.response
                    (fun (b' : Fin n) =>
                      G.data.reward (G.input t) b' + ∑ l : Fin N, (G.dp t l - G.p t l / G.data.τ a) * G.v t l b' a)
                    b) +
              (DFunLike.coe G.driver t1.toNNReal (Sum.inr (Sum.inr (Sum.inl (i, b, a)))) -
                DFunLike.coe G.driver t0.toNNReal (Sum.inr (Sum.inr (Sum.inl (i, b, a))))) ∧
          G.dp t1 i = ∑ l : Λ, G.data.presenceDerivative (G.r t1 i) l * G.data.rate l * (G.x t1 i - G.r t1 i l) :=
  @MindFormal.Transactions.offer_writes_own Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω t0 t1 h0 h01 i j b a

/-- 17.10; ORDER S288. P: E is any own-noise StateExperiment, X a nonempty standard Borel context
space, enter/next measurable instruments, H a prefix deadline and k a fixed native output index.
E: the joint record read is strongly measurable and integrable. This proves conditional
disintegration of Transactions.record=(next, E.supportRecord H false k). The record is the kth
native slot in the prefix from time zero. No identification with the first act in a general
offer-response window, empty-window absence or an act-dependent offer opening is stated; hence
this remains entry-only.
Named
parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`,
`_inst_3`, `X`, `_inst_4`, `_inst_5`, `_inst_6`, `E`, `enter`, `next`, `he`, `hn`, `H`, `k`,
`f`, `hf`, `hi`. Existing source: Transactions.marked_transition_own_floor_corner. -/
@[clause "17.10"]
theorem result_17_10_marked_transition
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ}
      {T : Type u_2} {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      {X : Type u_5} [_inst_4 : MeasurableSpace X] [_inst_5 : StandardBorelSpace X] [_inst_6 : Nonempty X]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (enter next : Ω → X) (he : Measurable enter) (hn : Measurable next)
      (H : NNReal) (k : ℕ) (f : X × MindFormal.ActionSlot (Fin N) → ℝ) (hf : MeasureTheory.StronglyMeasurable f)
      (hi : MeasureTheory.Integrable (fun (ω : Ω) => f (MindFormal.Transactions.record E next H k ω)) E.ground.μ) :
    letI : MeasureTheory.IsProbabilityMeasure E.ground.μ := E.ground.probability; E.ground.μ[fun (ω : Ω) => f (MindFormal.Transactions.record E next H k ω) |
          MeasurableSpace.comap enter inferInstance] =ᵐ[E.ground.μ]
        fun (ω : Ω) =>
        ∫ (r : X × MindFormal.ActionSlot (Fin N)),
          f
            r ∂DFunLike.coe (MindFormal.encounterKernel E.ground.μ enter (MindFormal.Transactions.record E next H k))
            (enter ω) :=
  @MindFormal.Transactions.marked_transition_own_floor_corner Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 X _inst_4 _inst_5 _inst_6 E enter next he hn H k f hf hi

/-- 17.10; ORDER S288. P: E is any own-noise StateExperiment, enter/next are measurable standard
Borel instruments, H,Hprime prefix deadlines and k,l fixed global native output indices. E:
retains nests the entering information in the next context, as complete histories permit. The
acceptance indicator is proved integrable and the tower identity is derived through the actual
fixed-slot record. No identification of these slots with current/next offer-window first marks
or the actual next-offer rule is stated, and no compressed-context sufficiency result is proved;
hence this remains entry-only.
Named parameters and
hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `X`,
`_inst_4`, `_inst_5`, `_inst_6`, `E`, `enter`, `next`, `he`, `hn`, `retains`, `H`, `H'`, `k`,
`l`, `accept`. Existing source: Transactions.next_acceptance_probability_own. -/
@[clause "17.10"]
theorem result_17_10_next_acceptance
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ}
      {T : Type u_2} {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      {X : Type u_5} [_inst_4 : MeasurableSpace X] [_inst_5 : StandardBorelSpace X] [_inst_6 : Nonempty X]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (enter next : Ω → X) (he : Measurable enter) (hn : Measurable next)
      (retains : MeasurableSpace.comap enter inferInstance ≤ MeasurableSpace.comap next inferInstance) (H H' : NNReal)
      (k l : ℕ) (accept : Fin N) :
    have _this : MeasureTheory.IsProbabilityMeasure E.ground.μ := E.ground.probability;
      have A : Set (MindFormal.ActionSlot (Fin N)) := {a : MindFormal.ActionSlot (Fin N) | a.2 = Sum.inl accept};
      E.ground.μ[fun (ω : Ω) =>
          A.indicator (fun (_x : MindFormal.ActionSlot (Fin N)) => OfNat.ofNat 1) (E.supportRecord H' Bool.false l ω) |
          MeasurableSpace.comap enter inferInstance] =ᵐ[E.ground.μ]
        fun (ω : Ω) =>
        ∫ (r : X × MindFormal.ActionSlot (Fin N)),
          (DFunLike.coe (MindFormal.encounterKernel E.ground.μ next (E.supportRecord H' Bool.false l)) r.1).real
            A ∂DFunLike.coe (MindFormal.encounterKernel E.ground.μ enter (MindFormal.Transactions.record E next H k))
            (enter ω) :=
  @MindFormal.Transactions.next_acceptance_probability_own Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 X _inst_4 _inst_5 _inst_6 E enter next he hn retains H H' k l accept

/-- 17.10; ORDER L32. P: I is the equation instance, M2 an alternative gain function, u,q,s full
input/pulse/state and i,j the relation coordinate. This exact coefficient difference is the gain
difference times the entire prediction-plus-binding bracket. It is a same-state partial, not a
sign for a later noisy act. Named parameters and hypotheses: `N`, `n`, `T`, `Λ`, `_inst`, `J`,
`I`, `M2`, `u`, `q`, `s`. Existing source: gain_write_change. -/
@[clause "17.10" 10]
theorem result_17_10_gain_change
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

/-- 17.10; ORDER L32. P: E,omega,t specify any actual own-noise state and i the receiver. The
activity-weighted sum of complete relation drifts equals the printed prediction and binding
contribution with the actual gain. The result is an instantaneous coefficient identity with
every pool and writer live. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`,
`J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`, `t`, `i`. Existing source:
Transactions.structural_support_own. -/
@[clause "17.10" 11]
theorem result_17_10_structural_support
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ) (i : Fin N) :
    have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
      ∑ j : Fin N,
          G.x t j * MindFormal.assembledDrift G.data (G.input t) (G.pulse t) (DFunLike.coe G.state t) (Sum.inl (i, j)) =
        MindFormal.currentGain G.data (G.input t) (DFunLike.coe G.state t) *
          ((OfNat.ofNat 1 - G.data.β) * (G.e t i - ∑ l : Fin N, G.W t i l * G.x t l) * ∑ j : Fin N, G.p t j * G.x t j +
            G.data.β * G.x t i * (∑ j : Fin N, G.p t j * G.x t j - ∑ j : Fin N, G.W t i j * G.x t j)) :=
  @MindFormal.Transactions.structural_support_own Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω t i

/-- 17.10; ORDER L32. P: E is any own-noise experiment, omega its draw, t,s the compared times and i
the receiver. The exact unclipped normalized-share difference retains the full pool change;
positivity of both pools is derived. Clipping can erase a strict sign, and no direction of
continuing acceptance is claimed. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`,
`Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`, `t`, `s`, `i`. Existing source:
Transactions.share_change_own. -/
@[clause "17.10" 12]
theorem result_17_10_share_change
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (t s : ℝ) (i : Fin N) :
    have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
      G.J s i / E.supportPool ω s - G.J t i / E.supportPool ω t =
        (E.supportPool ω t * (G.J s i - G.J t i) - G.J t i * (E.supportPool ω s - E.supportPool ω t)) /
          (E.supportPool ω t * E.supportPool ω s) :=
  @MindFormal.Transactions.share_change_own Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω t s i

/-- 17.10; ORDER L32. P: I,A are an admitted equation instance and admission; u,q,s the complete
input/pulse/state and j the selected receiver. E: hu makes its input nonnegative and hq sets its
entering pulse to zero. Replacing that pulse by one gives the complete same-state onset
comparison, preserving the full positive pool and every other support; it does not hold a later
episode fixed. Named parameters and hypotheses: `N`, `n`, `T`, `Λ`, `_inst`, `J`, `_inst_1`,
`_inst_2`, `I`, `A`, `u`, `q`, `s`, `j`, `hu`, `hq`. Existing source: attention_pulse_change. -/
@[clause "17.10" 13]
theorem result_17_10_attention_onset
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

/-- 17.10; ORDER L32. P: E,omega,t fix any own-noise state and arrive,depart the two labels. E: hne
distinguishes them, harrive sets the arriving pulse to zero and hdepart sets the departing pulse
to one. Replacing those pulses raises the arriving share, lowers the departing share and gives
every unchanged row's exact total-pool contribution. It asserts no later path ordering. Named
parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`,
`_inst_3`, `E`, `ω`, `t`, `arrive`, `depart`, `hne`, `harrive`, `hdepart`. Existing source:
Transactions.pulse_handoff_own. -/
@[clause "17.10" 14]
theorem result_17_10_attention_handoff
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

/-- 17.10; ORDER L32. P: E,omega,t give the actual own-noise state and accept,refuse the output
labels. E: hd states the entry's read differentiability at both actual states. The actual
Frechet differentials, not supplied slope arrays, contract III to its kind/horizon sum with
every rate and full transformed residual retained. Activity, Ito and reflection terms are
separate contributions to a total score drift. Named parameters and hypotheses: `Ω`, `_inst`,
`N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`, `t`, `accept`, `refuse`,
`hd`. Existing source: Transactions.value_differential_own. -/
@[clause "17.10" 15]
theorem result_17_10_value_score
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ) (accept refuse : Fin N)
      (hd :
        ∀ i ∈ ({accept, refuse} : Set (Fin N)),
          DifferentiableAt ℝ (fun (z : ℝ × (Fin n → T → ℝ)) => MindFormal.physicalReadReal E.mind.reads.output z.1 z.2)
            ((E.supportHistory ω).x t i, (E.supportHistory ω).v t i)) :
    have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
      have D : (i : Fin N) → ℝ × (Fin n → T → ℝ) →L[ℝ] ℝ := MindFormal.Transactions.output_differential E ω t;
      (∀ i ∈ ({accept, refuse} : Set (Fin N)),
          HasFDerivAt (fun (z : ℝ × (Fin n → T → ℝ)) => MindFormal.physicalReadReal E.mind.reads.output z.1 z.2) (D i)
            (G.x t i, G.v t i)) ∧
        DFunLike.coe (D accept)
              (OfNat.ofNat 0, fun (b : Fin n) (a : T) =>
                MindFormal.assembledDrift G.data (G.input t) (G.pulse t) (DFunLike.coe G.state t)
                  (Sum.inr (Sum.inr (Sum.inl (accept, b, a))))) -
            DFunLike.coe (D refuse)
              (OfNat.ofNat 0, fun (b : Fin n) (a : T) =>
                MindFormal.assembledDrift G.data (G.input t) (G.pulse t) (DFunLike.coe G.state t)
                  (Sum.inr (Sum.inr (Sum.inl (refuse, b, a))))) =
          ∑ b : Fin n,
            ∑ a : T,
              G.data.η b * G.data.response (MindFormal.assembledResidual G.data (G.input t) (DFunLike.coe G.state t) a) b *
                (G.p t accept *
                    DFunLike.coe (D accept)
                      (OfNat.ofNat 0, fun (b' : Fin n) (a' : T) =>
                        if b' = b ∧ a' = a then OfNat.ofNat 1 else OfNat.ofNat 0) -
                  G.p t refuse *
                    DFunLike.coe (D refuse)
                      (OfNat.ofNat 0, fun (b' : Fin n) (a' : T) =>
                        if b' = b ∧ a' = a then OfNat.ofNat 1 else OfNat.ofNat 0)) :=
  @MindFormal.Transactions.value_differential_own Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω t accept refuse hd

/-- 17.10; ORDER L32. P: E,omega,t give any own-noise state, uprime an alternative delivery/input
and i,b,a the coordinate. The exact same-state III difference is presence times its own positive
kind rate times the full signed response difference after the primary-delivery vector changes.
It supplies no common cross-kind sign or later acceptance ordering. Named parameters and
hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`,
`t`, `u'`, `i`, `b`, `a`. Existing source: Transactions.delivery_contribution_own. -/
@[clause "17.10" 16]
theorem result_17_10_delivery_change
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

/-- 17.10; ORDER L32. P: E,F are complete own-noise experiments coupled on Omega, omega a draw, H
the horizon, k,l the actual search slots and accept the intended output. E: mask,bar keep the
compared output menu/bar, release equates actual releases, higher orders the accepting score and
lower orders every rival throughout the race; hit is the first experiment's actual accepting
event. The second search accepts no later. These are paragraph 4's whole-path comparison holds,
not conclusions silently assumed from an offer label. Named parameters and hypotheses: `Ω`,
`_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `F`, `ω`, `H`, `k`, `l`,
`accept`, `mask`, `bar`, `release`, `higher`, `lower`, `t`, `hit`. Existing source:
Transactions.acceptance_inclusion_own. -/
@[clause "17.10" 17]
theorem result_17_10_acceptance_inclusion
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E F : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (H : NNReal) (k l : ℕ) (accept : Fin N)
      (mask : E.mind.reads.outputs = F.mind.reads.outputs) (bar : E.mind.reads.actionBar = F.mind.reads.actionBar)
      (release :
        ((E.supportHistory ω).native H.toReal Bool.false).release k =
          ((F.supportHistory ω).native H.toReal Bool.false).release l)
      (higher :
        ∀ t ∈ Set.Icc (((E.supportHistory ω).native H.toReal Bool.false).release k) H.toReal,
          DFunLike.coe ((E.supportHistory ω).reads.scores Bool.false) (DFunLike.coe (E.supportHistory ω).realPath t)
              accept ≤
            DFunLike.coe ((F.supportHistory ω).reads.scores Bool.false) (DFunLike.coe (F.supportHistory ω).realPath t)
              accept)
      (lower :
        ∀ t ∈ Set.Icc (((E.supportHistory ω).native H.toReal Bool.false).release k) H.toReal,
          ∀ (j : Fin N),
            j ≠ accept →
              DFunLike.coe ((F.supportHistory ω).reads.scores Bool.false) (DFunLike.coe (F.supportHistory ω).realPath t) j ≤
                DFunLike.coe ((E.supportHistory ω).reads.scores Bool.false) (DFunLike.coe (E.supportHistory ω).realPath t)
                  j)
      {t : ℝ} (hit : (((E.supportHistory ω).native H.toReal Bool.false).search k).event = Option.some (t, accept)) :
    ∃ s ≤ t, (((F.supportHistory ω).native H.toReal Bool.false).search l).event = Option.some (s, accept) :=
  @MindFormal.Transactions.acceptance_inclusion_own Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E F ω H k l accept mask bar release higher lower t hit

/-- 17.10; ORDER L32. P: mu is any finite measure and A,B the two acceptance events. E: hA,hB are
measurability. The probability difference equals toward-switch mass minus away-switch mass, with
no coupling independence assumption. Named parameters and hypotheses: `Ω`, `_inst`, `μ`,
`_inst_extra_3`, `A`, `B`, `hA`, `hB`. Existing source: Transactions.acceptance_switch_mass. -/
@[clause "17.10" 18]
theorem result_17_10_switch_mass
    {Ω : Type u_1} [_inst : MeasurableSpace Ω]
      (μ : MeasureTheory.Measure Ω) [_inst_extra_3 : MeasureTheory.IsFiniteMeasure μ] {A B : Set Ω} (hA : MeasurableSet A)
      (hB : MeasurableSet B) :
    μ.real B - μ.real A = μ.real (B \ A) - μ.real (A \ B) :=
  @MindFormal.Transactions.acceptance_switch_mass Ω _inst μ _inst_extra_3 A B hA hB

/-- 17.10; ORDER L32. P: mu is a finite measure, A,B the compared events and toward,away,unresolved
the certificate masses. E: hA,hB are measurable, hp,hm lower-bound the certified switch sets and
rest bounds their total unresolved remainder. The two-sided signed probability interval includes
all failures; no event certificate is inferred from an offer label. Named parameters and
hypotheses: `Ω`, `_inst`, `μ`, `_inst_extra_3`, `A`, `B`, `hA`, `hB`, `toward`, `away`,
`unresolved`, `hp`, `hm`, `rest`. Existing source: Transactions.acceptance_switch_interval. -/
@[clause "17.10" 19]
theorem result_17_10_switch_interval
    {Ω : Type u_1} [_inst : MeasurableSpace Ω]
      (μ : MeasureTheory.Measure Ω) [_inst_extra_3 : MeasureTheory.IsFiniteMeasure μ] {A B : Set Ω} (hA : MeasurableSet A)
      (hB : MeasurableSet B) {toward away unresolved : ℝ} (hp : toward ≤ μ.real (B \ A)) (hm : away ≤ μ.real (A \ B))
      (rest : μ.real (B \ A) - toward + (μ.real (A \ B) - away) ≤ unresolved) :
    toward - away - unresolved ≤ μ.real B - μ.real A ∧ μ.real B - μ.real A ≤ toward - away + unresolved :=
  @MindFormal.Transactions.acceptance_switch_interval Ω _inst μ _inst_extra_3 A B hA hB toward away unresolved hp hm rest

/-- 17.10; ORDER L32. P: Context is any nonempty tested-history family and K any finite ordered
represented price grid; E,H,slot specify each complete own-noise experiment/window/search, with
accept/refuse their labels. A single deterministic cutoff exists iff all acceptance/refusal
masses sum to one, acceptance is binary, the acceptance curve is the same at every tested
history, and it is antitone. These four conditions are the equivalence's tests, not hypotheses;
deferral and third outputs remain distinct. Only the tested finite grid is asserted. Named
parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`,
`_inst_3`, `Context`, `_inst_extra_10`, `K`, `E`, `H`, `slot`, `accept`, `refuse`. Existing
source: Transactions.reservation_native_iff. -/
@[clause "17.10" 21]
theorem result_17_10_reservation_test
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] {Context : Type u_5}
      [_inst_extra_10 : Nonempty Context] {K : ℕ} (E : Context → Fin K → MindFormal.StateExperiment Ω N n T Λ J)
      (H : Context → Fin K → NNReal) (slot : Context → Fin K → ℕ) (accept refuse : Fin N) :
    have A : (h : Context) → (j : Fin K) → ℝ := fun (h : Context) (j : Fin K) =>
        (E h j).ground.μ.real {ω : Ω | ((E h j).supportRecord (H h j) Bool.false (slot h j) ω).2 = Sum.inl accept};
      have R : (h : Context) → (j : Fin K) → ℝ := fun (h : Context) (j : Fin K) =>
        (E h j).ground.μ.real {ω : Ω | ((E h j).supportRecord (H h j) Bool.false (slot h j) ω).2 = Sum.inl refuse};
      (∃ cut ≤ K,
          ∀ (h : Context) (j : Fin K),
            (A h j = if j.val < cut then OfNat.ofNat 1 else OfNat.ofNat 0) ∧
              R h j = if j.val < cut then OfNat.ofNat 0 else OfNat.ofNat 1) ↔
        (∀ (h : Context) (j : Fin K), A h j + R h j = OfNat.ofNat 1) ∧
          (∀ (h : Context) (j : Fin K), A h j = OfNat.ofNat 0 ∨ A h j = OfNat.ofNat 1) ∧
            (∀ (h h' : Context) (j : Fin K), A h j = A h' j) ∧ ∀ (h : Context), Antitone (A h) :=
  @MindFormal.Transactions.reservation_native_iff Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 Context _inst_extra_10 K E H slot accept refuse

/-- 17.10; ORDER L32. P: E,H,B,C,R are an own-noise experiment, horizon, OwnBox, LoadComparison and
OutputComparison; hH contains the horizon. E: accept,L,U,hL,hLU,hU,hw,before,qualifies,dominates
specify the enabled winner and complete first-window margin tests. The computed box bill bounds
the actual first accepting act in the time bracket. Narrower than TX1.10: B.world_mem and
C.world_mem quantify over every ChronologicalHistory and binary focus, beyond reachable
histories; R uses a fixed reference value bank rather than the complete evolving reference and
explicit mode/return discrepancy allowed by the entry. These stronger envelope/comparison
restrictions are primitive data here, not proof of the missing general certificate. Named
parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`,
`_inst_3`, `E`, `H`, `B`, `C`, `R`, `hH`, `accept`, `L`, `U`, `hL`, `hLU`, `hU`, `hw`, `before`,
`qualifies`, `dominates`. Existing source: Transactions.acceptance_certificate_own. -/
@[clause "17.10"]
theorem result_17_10_first_certificate
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ}
      {T : Type u_2} {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      {E : MindFormal.StateExperiment Ω N n T Λ J} {H : NNReal} {B : MindFormal.OwnBox E H}
      {C : MindFormal.LoadComparison B} (R : MindFormal.OutputComparison C) (hH : H ≤ E.horizon) (accept : Fin N) {L U : ℝ}
      (hL : OfNat.ofNat 0 ≤ L) (hLU : L ≤ U) (hU : U ≤ H.toReal) (hw : E.mind.reads.outputs accept = Bool.true)
      (before :
        ∀ t ∈ Set.Ico (OfNat.ofNat 0) L,
          ∀ (j : Fin N), E.mind.reads.outputs j = Bool.true → R.score t j + R.error t j < E.mind.reads.actionBar)
      (qualifies : E.mind.reads.actionBar ≤ R.score U accept - R.error U accept)
      (dominates :
        ∀ t ∈ Set.Icc L U,
          ∀ (j : Fin N),
            j ≠ accept →
              E.mind.reads.outputs j = Bool.true → R.score t j + R.error t j < R.score t accept - R.error t accept) :
    OfNat.ofNat 1 - B.errorProbability ≤
        E.ground.μ.real {ω : Ω | ∃ t ∈ Set.Icc L U, E.supportRecord H Bool.false (OfNat.ofNat 0) ω = (t, Sum.inl accept)} :=
  @MindFormal.Transactions.acceptance_certificate_own Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E H B C R hH accept L U hL hLU hU hw before qualifies dominates

end
end MindFormal


/-! ORDER L50: complete ownership, allocation, offering and experience clauses.
All new statements cite their proof modules; no earlier declaration is changed. -/
namespace MindFormal
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology
attribute [local instance] Classical.propDecidable
universe u_1 u_2 u_3 u_4 u_5 u_6 u_7 u_8 u_9 u_10 u_11 u_12 u_13 u_14 u_15 u_16

local instance L50_groundProbability {Ω : Type u_1} [MeasurableSpace Ω]
    {N n : ℕ} {T : Type u_2} {Λ : Type u_3} {J : Type u_4}
    [Fintype T] [Fintype Λ] [Fintype J] (E : StateExperiment Ω N n T Λ J) :
    IsProbabilityMeasure E.ground.μ := E.ground.probability

set_option maxHeartbeats 2000000 in
-- Elaborating every control in the complete dependent family requires this budget.
/-- 17.7; ORDER L50. Two full ownership histories retain all writes and original native response
slots. Complete reference/mode/bracket and local read/window controls derive both response
errors, their difference and positive actual switch mass when the reference difference clears
both bills. The affine score calibration is queried universally in the conclusion; no native
score certificate is assumed. Unmatched entering banks remain in the accounting. P (primitive
data, indices and instruments): `Ω`, `inst`, `N`, `n`, `T`, `Λ`, `J`, `inst_1`, `inst_2`,
`inst_3`, `E`, `H`, `y`, `g`, `v`, `defect`, `f`, `clearance`, `b`, `Q`, `L`, `entering`,
`mode`, `comparison`, `epsilon`, `cap`, `c`, `K`, `guardMod`, `scoreMod`, `lo`, `hi`,
`winner`, `ell`, `target`, `alternative`. E (standing admission and the entry's specified
holds/domain controls): `hH`, `hadapt`, `hg`, `hL`, `he`, `hm`, `hc`, `hQ`, `hb`, `hpos`,
`hcapm`, `hcap`, `budget`, `href`, `hrefdriver`, `hdefect`, `hstart`, `hmodes`, `hmode`,
`hlip`, `hclose`, `hyphys`, `hgm`, `hsm`, `guardLip`, `scoreLip`, `htimes`, `hreleases`,
`before`, `qualifies`, `dominates`, `measure_match`. U: none. Proof:
`MindFormal.Transactions.paired_full_native_writes`. Details: L50.md. -/
@[clause "17.7" 1]
theorem result_17_7_ownership_native
    {Ω : Type u_1} [inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2} {Λ : Type u_3} {J : Type u_4} [inst_1 : Fintype T]
      [inst_2 : Fintype Λ] [inst_3 : Fintype J] (E : (caseArg : Bool) → StateExperiment Ω N n T Λ J)
      {H : (caseArg : Bool) → NNReal} (hH : ∀ (caseArg : Bool), H caseArg ≤ (E caseArg).horizon)
      (y : (caseArg : Bool) → (a : Ω) → C(NNReal, MindState (Fin N) n T Λ))
      (hadapt :
        ∀ (caseArg : Bool),
          MeasureTheory.StronglyAdapted (E caseArg).ground.filtration fun (t : NNReal) (z : Ω) =>
            (y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t)
      (g : (caseArg : Bool) → (a : Ω) → (a : ℝ) → MindState (Fin N) n T Λ)
      (hg : ∀ (caseArg : Bool) (z : Ω), IntervalIntegrable (g caseArg z) MeasureTheory.volume 0 (↑(H caseArg) : ℝ))
      (v defect : (caseArg : Bool) → (a : Ω) → C((↑(HorizonTime (↑(H caseArg) : ℝ)) : Type), MindState (Fin N) n T Λ))
      (f :
        (caseArg : Bool) →
          (a : CoordinateIndex (Fin N) n T Λ) →
            (a : J) →
              ↥(MeasureTheory.Lp ℝ 2
                  (ItoFiltration.predMeasure (E caseArg).ground.filtration (E caseArg).ground.μ (E caseArg).horizon)))
      (clearance : (caseArg : Bool) → NNReal) (b Q : (caseArg : Bool) → (a : CoordinateIndex (Fin N) n T Λ) → ℝ)
      {L entering mode comparison epsilon : (caseArg : Bool) → ℝ} (hL : ∀ (caseArg : Bool), 0 ≤ L caseArg)
      (he : ∀ (caseArg : Bool), 0 ≤ entering caseArg) (hm : ∀ (caseArg : Bool), 0 ≤ mode caseArg)
      (hc : ∀ (caseArg : Bool), 0 ≤ comparison caseArg)
      (hQ : ∀ (caseArg : Bool) (c : CoordinateIndex (Fin N) n T Λ), 0 ≤ Q caseArg c)
      (hb : ∀ (caseArg : Bool) (c : CoordinateIndex (Fin N) n T Λ), 0 ≤ b caseArg c)
      (hpos : ∀ (caseArg : Bool) (c : CoordinateIndex (Fin N) n T Λ) (_a : Q caseArg c ≠ 0), 0 < b caseArg c)
      (cap : (caseArg : Bool) → Set Ω) (hcapm : ∀ (caseArg : Bool), MeasurableSet (cap caseArg))
      (hcap : ∀ (caseArg : Bool), 1 - epsilon caseArg ≤ (E caseArg).ground.μ.real (cap caseArg))
      (budget :
        ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (c : CoordinateIndex (Fin N) n T Λ),
          Transactions.comparisonBracket (E caseArg) (Transactions.coordinateRead c) (f caseArg c)
              (Transactions.comparisonExit (E caseArg) (y caseArg) (clearance caseArg)) (H caseArg) z ≤
            ENNReal.ofReal (Q caseArg c))
      (href :
        ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg),
          reflectedForcing (NNReal.coe_nonneg (H caseArg)) mindFloor (g caseArg z) (hg caseArg z)
              ((y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) 0) (v caseArg z) =
            Transactions.referenceRestriction (H caseArg) (y caseArg z))
      (hrefdriver :
        ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type))
          (c : CoordinateIndex (Fin N) n T Λ),
          (v caseArg z : (a : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type)) → MindState (Fin N) n T Λ) t c =
            ItoFiltration.itoVecCont (E caseArg).ground.brownian (E caseArg).horizon (f caseArg c)
                ⟨(↑t : ℝ), t.property.left⟩ z +
              (defect caseArg z : (a : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type)) → MindState (Fin N) n T Λ) t c)
      (hdefect :
        ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type)),
          ‖(defect caseArg z : (a : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type)) → MindState (Fin N) n T Λ) t‖ ≤
            comparison caseArg)
      (hstart :
        ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg),
          ‖(↑((E caseArg).supportHistory z).start : MindState (Fin N) n T Λ) -
                (y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) 0‖ ≤
            entering caseArg)
      (hmodes :
        ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg),
          IntervalIntegrable
            (fun (s : ℝ) =>
              ‖assembledDrift ((E caseArg).supportHistory z).data
                    ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledInput s)
                    ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledMode s)
                    ((ContinuousMap.IccExtend (NNReal.coe_nonneg (H caseArg))
                          (Transactions.referenceRestriction (H caseArg) (y caseArg z)) :
                        (a : ℝ) → MindState (Fin N) n T Λ)
                      s) -
                  g caseArg z s‖)
            MeasureTheory.volume 0 (↑(H caseArg) : ℝ))
      (hmode :
        ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type)),
          ∫ (s : ℝ) in 0..(↑t : ℝ),
              ‖assembledDrift ((E caseArg).supportHistory z).data
                    ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledInput s)
                    ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledMode s)
                    ((ContinuousMap.IccExtend (NNReal.coe_nonneg (H caseArg))
                          (Transactions.referenceRestriction (H caseArg) (y caseArg z)) :
                        (a : ℝ) → MindState (Fin N) n T Λ)
                      s) -
                  g caseArg z s‖ ≤
            mode caseArg)
      (hlip :
        ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type))
          (x : MindState (Fin N) n T Λ) (_a : PhysicalMindState x)
          (_a :
            ‖x -
                  (Transactions.referenceRestriction (H caseArg) (y caseArg z) :
                      (a : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type)) → MindState (Fin N) n T Λ)
                    t‖ ≤
              (↑(clearance caseArg) : ℝ)),
          ‖assembledDrift ((E caseArg).supportHistory z).data
                  ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledInput (↑t : ℝ))
                  ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledMode (↑t : ℝ)) x -
                assembledDrift ((E caseArg).supportHistory z).data
                  ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledInput (↑t : ℝ))
                  ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledMode (↑t : ℝ))
                  ((Transactions.referenceRestriction (H caseArg) (y caseArg z) :
                      (a : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type)) → MindState (Fin N) n T Λ)
                    t)‖ ≤
            L caseArg *
              ‖x -
                  (Transactions.referenceRestriction (H caseArg) (y caseArg z) :
                      (a : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type)) → MindState (Fin N) n T Λ)
                    t‖)
      (hclose :
        ∀ (caseArg : Bool),
          Transactions.transactionError (↑(H caseArg) : ℝ) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode caseArg)
              (comparison caseArg) <
            (↑(clearance caseArg) : ℝ))
      (hyphys :
        ∀ (caseArg : Bool) (z : Ω) (t : NNReal),
          PhysicalMindState ((y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t))
      (c : (caseArg : Bool) → Bool) (K : (caseArg : Bool) → ℕ) (guardMod scoreMod : (caseArg : Bool) → (a : Fin N) → ℝ)
      (hgm : ∀ (caseArg : Bool) (j : Fin N), 0 ≤ guardMod caseArg j)
      (hsm : ∀ (caseArg : Bool) (j : Fin N), 0 ≤ scoreMod caseArg j)
      (guardLip :
        ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 (↑(H caseArg) : ℝ))
          (x : PhysicalState N n T Λ)
          (_a :
            ‖(↑x : MindState (Fin N) n T Λ) - (y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal‖ ≤
              (↑(clearance caseArg) : ℝ))
          (j : Fin N),
          |(((E caseArg).supportHistory z).reads.guards (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ) x j -
                (((E caseArg).supportHistory z).reads.guards (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                  ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
            guardMod caseArg j *
              ‖(↑x : MindState (Fin N) n T Λ) - (y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal‖)
      (scoreLip :
        ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 (↑(H caseArg) : ℝ))
          (x : PhysicalState N n T Λ)
          (_a :
            ‖(↑x : MindState (Fin N) n T Λ) - (y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal‖ ≤
              (↑(clearance caseArg) : ℝ))
          (j : Fin N),
          |(((E caseArg).supportHistory z).reads.scores (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ) x j -
                (((E caseArg).supportHistory z).reads.scores (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                  ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
            scoreMod caseArg j *
              ‖(↑x : MindState (Fin N) n T Λ) - (y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal‖)
      (lo hi : (caseArg : Bool) → (a : Ω) → (a : ℕ) → ℝ) (winner : (caseArg : Bool) → (a : Ω) → (a : ℕ) → Fin N)
      (htimes :
        ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
          0 ≤ lo caseArg z k ∧ lo caseArg z k ≤ hi caseArg z k ∧ hi caseArg z k ≤ (↑(H caseArg) : ℝ))
      (hreleases :
        ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
          Transactions.windowRelease (hi caseArg z) (((E caseArg).supportHistory z).pause (c caseArg)) k ≤ hi caseArg z k)
      (before :
        ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg) (t : ℝ)
          (_a :
            t ∈
              Set.Ico (Transactions.windowRelease (lo caseArg z) (((E caseArg).supportHistory z).pause (c caseArg)) k)
                (lo caseArg z k))
          (j : Fin N),
          (((E caseArg).supportHistory z).reads.guards (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j +
              guardMod caseArg j *
                Transactions.transactionError (↑(H caseArg) : ℝ) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode caseArg)
                  (comparison caseArg) <
            0)
      (qualifies :
        ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
          guardMod caseArg (winner caseArg z k) *
              Transactions.transactionError (↑(H caseArg) : ℝ) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode caseArg)
                (comparison caseArg) ≤
            (((E caseArg).supportHistory z).reads.guards (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
              ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) (hi caseArg z k).toNNReal,
                hyphys caseArg z (hi caseArg z k).toNNReal⟩
              (winner caseArg z k))
      (dominates :
        ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg) (t : ℝ)
          (_a : t ∈ Set.Icc (lo caseArg z k) (hi caseArg z k)) (j : Fin N) (_a : j ≠ winner caseArg z k),
          guardMod caseArg (winner caseArg z k) *
                Transactions.transactionError (↑(H caseArg) : ℝ) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode caseArg)
                  (comparison caseArg) ≤
              (((E caseArg).supportHistory z).reads.guards (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal, hyphys caseArg z t.toNNReal⟩
                (winner caseArg z k) ∧
            (((E caseArg).supportHistory z).reads.scores (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                  ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j +
                scoreMod caseArg j *
                  Transactions.transactionError (↑(H caseArg) : ℝ) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode caseArg)
                    (comparison caseArg) <
              (((E caseArg).supportHistory z).reads.scores (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                  ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal, hyphys caseArg z t.toNNReal⟩
                  (winner caseArg z k) -
                scoreMod caseArg (winner caseArg z k) *
                  Transactions.transactionError (↑(H caseArg) : ℝ) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode caseArg)
                    (comparison caseArg))
      (ell : (a : T) → (a : Fin n) → ℝ) (target alternative : Fin N)
      (measure_match : (E true).ground.μ = (E false).ground.μ) :
    have prob := fun (o : Bool) =>
        (E o).ground.μ.real {z : Ω | ((E o).supportRecord (H o) (c o) (K o) z).2 = Sum.inl target};
      have reference := fun (o : Bool) => (E o).ground.μ.real {z : Ω | winner o z (K o) = target};
      have failure := fun (o : Bool) =>
        min 1 (epsilon o + ∑ j : CoordinateIndex (Fin N) n T Λ, Transactions.bracketPrice (b o j) (Q o j));
      (∀
          (_calibration :
            ∀ (o : Bool) (z : Ω) (x : PhysicalState N n T Λ) (j : Fin N),
              (((E o).supportHistory z).reads.scores (c o) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ) x j =
                mindActivity (↑x : MindState (Fin N) n T Λ) j +
                  ∑ a : T, ∑ d : Fin n, ell a d * mindValue (↑x : MindState (Fin N) n T Λ) j d a)
          (o : Bool) (z : Ω) (t : ℝ),
          Transactions.ownershipScore ((E o).supportHistory z) ell target alternative t =
            (((E o).supportHistory z).reads.scores (c o) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                ((((E o).supportHistory z).realPath : (a : ℝ) → PhysicalState N n T Λ) t) target -
              (((E o).supportHistory z).reads.scores (c o) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                ((((E o).supportHistory z).realPath : (a : ℝ) → PhysicalState N n T Λ) t) alternative) ∧
        (∀ (z : Ω) (t : ℝ) (_a : 0 ≤ t),
            Transactions.ownershipScore ((E true).supportHistory z) ell target alternative t -
                Transactions.ownershipScore ((E false).supportHistory z) ell target alternative t =
              ((E true).supportHistory z).x t target - ((E true).supportHistory z).x t alternative -
                      (((E false).supportHistory z).x t target - ((E false).supportHistory z).x t alternative) +
                    (Transactions.enteringContrast ((E true).supportHistory z) ell target alternative -
                      Transactions.enteringContrast ((E false).supportHistory z) ell target alternative) +
                  (Transactions.ownershipWrite ((E true).supportHistory z) ell target alternative t -
                    Transactions.ownershipWrite ((E false).supportHistory z) ell target alternative t) +
                (Transactions.ownershipNoise ((E true).supportHistory z) ell target alternative t -
                  Transactions.ownershipNoise ((E false).supportHistory z) ell target alternative t)) ∧
          (∀ (o : Bool) (a : (a : CoordinateIndex (Fin N) n T Λ) → ℝ)
              (_a_1 : ∀ (j : CoordinateIndex (Fin N) n T Λ) (_a_1 : mindFloor j = true), a j = 0) (z : Ω) (s t : ℝ)
              (_a_2 : 0 ≤ s) (_a_3 : s ≤ t),
              Transactions.linearValue ((E o).supportHistory z) a t -
                  Transactions.linearValue ((E o).supportHistory z) a s =
                (∫ (u : ℝ) in s..t, Transactions.linearDrift ((E o).supportHistory z) a u) +
                  ∑ j : CoordinateIndex (Fin N) n T Λ,
                    a j *
                      ((((E o).supportHistory z).driver : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal j -
                        (((E o).supportHistory z).driver : (a : NNReal) → MindState (Fin N) n T Λ) s.toNNReal j)) ∧
            (∀ (o : Bool), |prob o - reference o| ≤ failure o) ∧
              |prob true - prob false - (reference true - reference false)| ≤ failure true + failure false ∧
                ∀ (_a : failure true + failure false < reference true - reference false),
                  prob false < prob true ∧
                    0 <
                      (E false).ground.μ.real
                        {z : Ω |
                          ((E true).supportRecord (H true) (c true) (K true) z).2 = Sum.inl target ∧
                            ((E false).supportRecord (H false) (c false) (K false) z).2 ≠ Sum.inl target} :=
  @MindFormal.Transactions.paired_full_native_writes Ω inst N n T Λ J inst_1 inst_2 inst_3 E H hH y hadapt g hg v defect f clearance b Q L entering mode comparison epsilon hL he hm hc hQ hb hpos cap hcapm hcap budget href hrefdriver hdefect hstart hmodes hmode hlip hclose hyphys c K guardMod scoreMod hgm hsm guardLip scoreLip lo hi winner htimes hreleases before qualifies dominates ell target alternative measure_match

set_option maxHeartbeats 2000000 in
-- Elaborating every control in the complete dependent family requires this budget.
/-- 17.7; ORDER L50. TX2.1 on two complete physical histories: the score difference is final
activity support plus the unmatched entering vector, separately rated complete III writes and
the two original innovations. No equality of starts or coefficient hold is required. P
(primitive data, indices and instruments): `N`, `n`, `T`, `Λ`, `inst`, `inst_1`, `G`, `F`,
`ell`, `i`, `j`, `t`. E (standing admission and the entry's specified holds/domain controls):
`ht`. U: none. Proof: `MindFormal.Transactions.paired_ownership_accounting`. Details: L50.md. -/
@[clause "17.7" 2]
theorem result_17_7_paired_accounting
    {N n : ℕ} {T : Type u_1} {Λ : Type u_2} [inst : Fintype T] [inst_1 : Fintype Λ] (G F : PhysicalGlobalData N n T Λ)
      (ell : (a : T) → (a : Fin n) → ℝ) (i j : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    Transactions.ownershipScore G ell i j t - Transactions.ownershipScore F ell i j t =
        G.x t i - G.x t j - (F.x t i - F.x t j) +
              (Transactions.enteringContrast G ell i j - Transactions.enteringContrast F ell i j) +
            (Transactions.ownershipWrite G ell i j t - Transactions.ownershipWrite F ell i j t) +
          (Transactions.ownershipNoise G ell i j t - Transactions.ownershipNoise F ell i j t) :=
  @MindFormal.Transactions.paired_ownership_accounting N n T Λ inst inst_1 G F ell i j t ht

set_option maxHeartbeats 2000000 in
-- Elaborating every control in the complete dependent family requires this budget.
/-- 17.7; ORDER L50. TX2.2 constructs both affine zeros and derives the represented-grid native
release choices from qualification and full competitor exclusion. Their gap is the complete
signed support/forecast sum over the common positive acquired money slope. Only represented
prices are tested; no price outside that grid is called an observed crossing. P (primitive
data, indices and instruments): `A`, `inst`, `N`, `K`, `price`, `p0`, `dx`, `ell`, `forecast`,
`slope`, `guard`, `score`, `r`, `H`, `search`, `good`, `money`. E (standing admission and the
entry's specified holds/domain controls): `hs`, `hr`, `hg`, `hm`, `others`, `affine`. U: none.
Proof: `MindFormal.Transactions.paired_matched_price`. Details: L50.md. -/
@[clause "17.7" 3]
theorem result_17_7_matched_cutoffs
    {A : Type u_1} [inst : Fintype A] {N K : ℕ} (price : (a : Fin K) → ℝ) (p0 : ℝ) (dx : (a : Bool) → ℝ)
      (ell : (a : A) → ℝ) (forecast : (a : Bool) → (a : A) → ℝ) {slope : ℝ} (hs : 0 < slope)
      (guard score : (a : Bool) → (a : Fin K) → (a : ℝ) → (a : Fin N) → ℝ) (r H : (a : Bool) → (a : Fin K) → ℝ)
      (search : (o : Bool) → (k : Fin K) → NativeSearch (guard o k) (score o k) (r o k) (H o k)) (good money : Fin N)
      (hr : ∀ (o : Bool) (k : Fin K), r o k ≤ H o k) (hg : ∀ (o : Bool) (k : Fin K), 0 ≤ guard o k (r o k) good)
      (hm : ∀ (o : Bool) (k : Fin K), 0 ≤ guard o k (r o k) money)
      (others : ∀ (o : Bool) (k : Fin K) (j : Fin N) (_a : j ≠ good) (_a : j ≠ money), guard o k (r o k) j < 0)
      (affine :
        ∀ (o : Bool) (k : Fin K),
          score o k (r o k) good - score o k (r o k) money = dx o + ∑ a : A, ell a * forecast o a - slope * (price k - p0)) :
    have cutoff := fun (o : Bool) => Transactions.affinePriceZero p0 (dx o + ∑ a : A, ell a * forecast o a) slope;
      (∀ (o : Bool) (p : ℝ), dx o + ∑ a : A, ell a * forecast o a - slope * (p - p0) = 0 ↔ p = cutoff o) ∧
        (∀ (o : Bool) (k : Fin K),
            (search o k).event = some (r o k, good) ↔ price k < cutoff o ∨ price k = cutoff o ∧ good ≤ money) ∧
          cutoff true - cutoff false = (dx true - dx false + ∑ a : A, ell a * (forecast true a - forecast false a)) / slope :=
  @MindFormal.Transactions.paired_matched_price A inst N K price p0 dx ell forecast slope hs guard score r H search good money hr hg hm others affine

set_option maxHeartbeats 2000000 in
-- Elaborating every control in the complete dependent family requires this budget.
/-- 17.7; ORDER L50. The constructed matched affine gap is positive, zero or negative exactly with
its complete signed support/forecast sum, for a common strictly positive money slope. The
native interpretation is supplied by the separately tagged matched-cutoffs theorem. P
(primitive data, indices and instruments): `A`, `inst`, `p0`, `dxOwn`, `dxNon`, `ell`,
`owned`, `nonowned`, `slope`. E (standing admission and the entry's specified holds/domain
controls): `hs`. U: none. Proof: `MindFormal.Transactions.matched_price_sign`. Details:
L50.md. -/
@[clause "17.7" 4]
theorem result_17_7_cutoff_sign
    {A : Type u_1} [inst : Fintype A] (p0 dxOwn dxNon : ℝ) (ell owned nonowned : (a : A) → ℝ) {slope : ℝ}
      (hs : 0 < slope) :
    have gap :=
        Transactions.affinePriceZero p0 (dxOwn + ∑ a : A, ell a * owned a) slope -
          Transactions.affinePriceZero p0 (dxNon + ∑ a : A, ell a * nonowned a) slope;
      have signed := dxOwn - dxNon + ∑ a : A, ell a * (owned a - nonowned a);
      (0 < gap ↔ 0 < signed) ∧ (gap = 0 ↔ signed = 0) ∧ (gap < 0 ↔ signed < 0) :=
  @MindFormal.Transactions.matched_price_sign A inst p0 dxOwn dxNon ell owned nonowned slope hs

set_option maxHeartbeats 2000000 in
-- Elaborating every control in the complete dependent family requires this budget.
/-- 17.7; ORDER L50. TX2.3 solves the expressly held ownership presence, identity response and
fixed delivery comparison from its entering bank. Every value kind and horizon keeps its own
exponential. These holds describe the comparison, and are not imposed on the moving native
histories. P (primitive data, indices and instruments): `N`, `n`, `T`, `Λ`, `J`, `inst`,
`inst_1`, `inst_2`, `I`, `a`, `own`, `non`, `good`, `b`, `chi`, `K`, `t`. E (standing
admission and the entry's specified holds/domain controls): `A`, `hk`, `hchi`, `ht`, `hC`,
`hD`, `hK`, `blank`, `matched`. U: none. Proof:
`MindFormal.Transactions.ownership_held_forecasts`. Details: L50.md. -/
@[clause "17.7" 5]
theorem result_17_7_held_forecasts
    {N n : ℕ} {T : Type u_1} {Λ : Type u_2} {J : Type u_3} [inst : Fintype T] [inst_1 : Fintype Λ] [inst_2 : Fintype J]
      {I : EquationInstance N n T Λ J} (A : InstanceAdmission I) (a : T) (own non : ValueComparison I a)
      (hk : ∀ (z : (a : Fin n) → ℝ), I.response z = z) (good : Fin N) (b : Fin n) {chi K t : ℝ} (hchi : 0 < chi)
      (ht : 0 ≤ t)
      (hC :
        ∀ (w : ℝ) (_a_1 : w ∈ Set.Icc 0 t) (j : Fin N), I.presence (mindTrace (own.path w) j) = if j = good then chi else 0)
      (hD : ∀ (w : ℝ) (_a_1 : w ∈ Set.Icc 0 t) (j : Fin N), assembledPresenceRate I.drift (own.path w) j = 0)
      (hK : ∀ (w : ℝ) (_a_1 : w ∈ Set.Icc 0 t), I.drift.reward (own.input w) b = K)
      (blank : ∀ (w : ℝ) (_a_1 : w ∈ Set.Icc 0 t) (j : Fin N), I.presence (mindTrace (non.path w) j) = 0)
      (matched : ∀ (j : Fin N), mindValue (own.path 0) j b a = mindValue (non.path 0) j b a) :
    mindValue (own.path t) good b a - mindValue (non.path t) good b a =
          (I.τ a * K / chi - mindValue (own.path 0) good b a) * (1 - Real.exp (-(I.η b * chi ^ 2 / I.τ a) * t)) ∧
        ∀ (j : Fin N) (_a_1 : j ≠ good), mindValue (own.path t) j b a - mindValue (non.path t) j b a = 0 :=
  @MindFormal.Transactions.ownership_held_forecasts N n T Λ J inst inst_1 inst_2 I A a own non hk good b chi K t hchi ht hC hD hK blank matched

set_option maxHeartbeats 2000000 in
-- Elaborating every control in the complete dependent family requires this budget.
/-- 17.7; ORDER L50. The complete held II row is constructed with both prediction and binding
writers and the explicit nonconstant gain clock computed from all exponentially changing
surprises. Its initial row and differential equation are proved; neither derivative is
supplied. P (primitive data, indices and instruments): `N`, `n`, `T`, `Λ`, `J`, `inst`,
`inst_1`, `inst_2`, `I`, `p`, `x`, `W0`, `xi`, `ei`, `shortfall`, `t`. E (standing admission
and the entry's specified holds/domain controls): `A`, `hS`, `hd`. U: none. Proof:
`MindFormal.Transactions.ownership_relation_solution`. Details: L50.md. -/
@[clause "17.7" 6]
theorem result_17_7_relation_solution
    {N n : ℕ} {T : Type u_1} {Λ : Type u_2} {J : Type u_3} [inst : Fintype T] [inst_1 : Fintype Λ] [inst_2 : Fintype J]
      {I : EquationInstance N n T Λ J} (A : InstanceAdmission I) (p x W0 : (a : Fin N) → ℝ) (xi ei : ℝ)
      (shortfall : (a : T) → (a : Fin n) → ℝ) (t : ℝ) (hS : 0 < ∑ l : Fin N, p l * x l)
      (hd : 0 < I.β * xi + (1 - I.β) * ∑ l : Fin N, p l * x l) :
    have Z := Transactions.ownershipGainClock I (∑ l : Fin N, p l * x l) shortfall;
      have W := Transactions.heldRelationRow p x W0 I.β xi ei Z;
      W 0 = W0 ∧
        ∀ (j : Fin N),
          HasDerivAt (fun (s : ℝ) => W s j)
            ((I.gain fun (a : T) (b : Fin n) =>
                |Transactions.heldSurprise I.η I.τ (∑ l : Fin N, p l * x l) shortfall t a b|) *
              (((1 - I.β) * ei + I.β * xi) * p j - ((1 - I.β) * p j * ∑ l : Fin N, x l * W t l + I.β * xi * W t j)))
            t :=
  @MindFormal.Transactions.ownership_relation_solution N n T Λ J inst inst_1 inst_2 I A p x W0 xi ei shortfall t hS hd

set_option maxHeartbeats 2000000 in
-- Elaborating every control in the complete dependent family requires this budget.
/-- 17.7; ORDER L50. TX2.4 evaluates all four good/money block entries of the complete held-row
solution, including the absent receiver and constant absent self-link. The clock argument is
the explicit clock of the relation-solution theorem; this evaluation makes no claim that a
native row is held. P (primitive data, indices and instruments): `N`, `good`, `money`, `W0`,
`clock`, `beta`, `chi`, `e`, `diag`, `off`, `t`. E (standing admission and the entry's
specified holds/domain controls): `hne`, `hc`, `hb`, `hb1`, `hgg`, `hgm`, `hmg`, `hmm`. U:
none. Proof: `MindFormal.Transactions.ownership_four_rows`. Details: L50.md. -/
@[clause "17.7" 6]
theorem result_17_7_ownership_rows
    {N : ℕ} (good money : Fin N) (hne : good ≠ money) (W0 : (a a : Fin N) → ℝ) (clock : (a : ℝ) → ℝ)
      {beta chi e diag off t : ℝ} (hc : 0 < chi) (hb : 0 < beta) (hb1 : beta < 1) (hgg : W0 good good = diag)
      (hgm : W0 good money = off) (hmg : W0 money good = off) (hmm : W0 money money = diag) :
    have p := fun (j : Fin N) => if j = good then chi else 0;
      have Wg := Transactions.heldRelationRow p p (W0 good) beta chi e clock t;
      have Wm := Transactions.heldRelationRow p p (W0 money) beta 0 0 clock t;
      have winf := ((1 - beta) * e + beta * chi) / ((1 - beta) * chi + beta);
      Wg good = winf + (diag - winf) * Real.exp (-((1 - beta) * chi ^ 2 + beta * chi) * clock t) ∧
        Wg money = off * Real.exp (-beta * chi * clock t) ∧
          Wm good = off * Real.exp (-(1 - beta) * chi ^ 2 * clock t) ∧ Wm money = diag :=
  @MindFormal.Transactions.ownership_four_rows N good money hne W0 clock beta chi e diag off t hc hb hb1 hgg hgm hmg hmm

set_option maxHeartbeats 2000000 in
-- Elaborating every control in the complete dependent family requires this budget.
/-- 17.7; ORDER L50. The matched held-query active branches give the exact good-minus-money
structural read at the complete normalization pool. Every positive-raw row remains in that
pool. This structural contribution is separate from the delivered III forecast, with the
stable query equation and active branch as the entry's named holds. P (primitive data, indices
and instruments): `N`, `W`, `drive`, `x`, `good`, `money`, `sigma`, `g`. E (standing admission
and the entry's specified holds/domain controls): `hne`, `hsigma`, `hg`, `hdrive`, `hgood`,
`hmoney`, `inactive`, `query`, `hdet`. U: none. Proof:
`MindFormal.Transactions.complete_pool_ownership_query`. Details: L50.md. -/
@[clause "17.7" 6]
theorem result_17_7_complete_pool_query
    {N : ℕ} (W : (a a : Fin N) → ℝ) (drive x : (a : Fin N) → ℝ) (good money : Fin N) (hne : good ≠ money) {sigma g : ℝ}
      (hsigma : 0 < sigma) (hg : 0 < g) (hdrive : drive money = drive good) (hgood : 0 < x good) (hmoney : 0 < x money)
      (inactive : ∀ (j : Fin N) (_a : j ≠ good) (_a : j ≠ money), x j = 0)
      (query :
        ∀ (i : Fin N), x i = normalizedTarget sigma g (fun (j : Fin N) => max (drive j + ∑ k : Fin N, W j k * x k) 0) i)
      (hdet :
        have P := pool sigma fun (j : Fin N) => max (drive j + ∑ k : Fin N, W j k * x k) 0;
        (P - W good good) * (P - W money money) - W good money * W money good ≠ 0) :
    have P := pool sigma fun (j : Fin N) => max (drive j + ∑ k : Fin N, W j k * x k) 0;
      x good - x money =
        (drive good - g * P) * (W good good - W money money + W good money - W money good) /
          ((P - W good good) * (P - W money money) - W good money * W money good) :=
  @MindFormal.Transactions.complete_pool_ownership_query N W drive x good money hne sigma g hsigma hg hdrive hgood hmoney inactive query hdet

set_option maxHeartbeats 2000000 in
-- Elaborating every control in the complete dependent family requires this budget.
/-- 17.8; ORDER L50. On two complete original experiments the fixed linear judging contrast has
its full interval writer/innovation decomposition. The same full moving-state tube and native
window controls derive the actual behavioral comparison and its two failure bills. Starts need
not match; no gain, value, attention, act or state-dependent loading is frozen. P (primitive
data, indices and instruments): `Ω`, `inst`, `N`, `n`, `T`, `Λ`, `J`, `inst_1`, `inst_2`,
`inst_3`, `E`, `H`, `y`, `g`, `v`, `defect`, `f`, `clearance`, `b`, `Q`, `L`, `entering`,
`mode`, `comparison`, `epsilon`, `cap`, `c`, `K`, `guardMod`, `scoreMod`, `lo`, `hi`,
`winner`, `ell`, `target`, `alternative`. E (standing admission and the entry's specified
holds/domain controls): `hH`, `hadapt`, `hg`, `hL`, `he`, `hm`, `hc`, `hQ`, `hb`, `hpos`,
`hcapm`, `hcap`, `budget`, `href`, `hrefdriver`, `hdefect`, `hstart`, `hmodes`, `hmode`,
`hlip`, `hclose`, `hyphys`, `hgm`, `hsm`, `guardLip`, `scoreLip`, `htimes`, `hreleases`,
`before`, `qualifies`, `dominates`, `measure_match`. U: none. Proof:
`MindFormal.Transactions.paired_full_native_writes`. Details: L50.md. -/
@[clause "17.8" 1]
theorem result_17_8_allocation_native
    {Ω : Type u_1} [inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2} {Λ : Type u_3} {J : Type u_4} [inst_1 : Fintype T]
      [inst_2 : Fintype Λ] [inst_3 : Fintype J] (E : (caseArg : Bool) → StateExperiment Ω N n T Λ J)
      {H : (caseArg : Bool) → NNReal} (hH : ∀ (caseArg : Bool), H caseArg ≤ (E caseArg).horizon)
      (y : (caseArg : Bool) → (a : Ω) → C(NNReal, MindState (Fin N) n T Λ))
      (hadapt :
        ∀ (caseArg : Bool),
          MeasureTheory.StronglyAdapted (E caseArg).ground.filtration fun (t : NNReal) (z : Ω) =>
            (y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t)
      (g : (caseArg : Bool) → (a : Ω) → (a : ℝ) → MindState (Fin N) n T Λ)
      (hg : ∀ (caseArg : Bool) (z : Ω), IntervalIntegrable (g caseArg z) MeasureTheory.volume 0 (↑(H caseArg) : ℝ))
      (v defect : (caseArg : Bool) → (a : Ω) → C((↑(HorizonTime (↑(H caseArg) : ℝ)) : Type), MindState (Fin N) n T Λ))
      (f :
        (caseArg : Bool) →
          (a : CoordinateIndex (Fin N) n T Λ) →
            (a : J) →
              ↥(MeasureTheory.Lp ℝ 2
                  (ItoFiltration.predMeasure (E caseArg).ground.filtration (E caseArg).ground.μ (E caseArg).horizon)))
      (clearance : (caseArg : Bool) → NNReal) (b Q : (caseArg : Bool) → (a : CoordinateIndex (Fin N) n T Λ) → ℝ)
      {L entering mode comparison epsilon : (caseArg : Bool) → ℝ} (hL : ∀ (caseArg : Bool), 0 ≤ L caseArg)
      (he : ∀ (caseArg : Bool), 0 ≤ entering caseArg) (hm : ∀ (caseArg : Bool), 0 ≤ mode caseArg)
      (hc : ∀ (caseArg : Bool), 0 ≤ comparison caseArg)
      (hQ : ∀ (caseArg : Bool) (c : CoordinateIndex (Fin N) n T Λ), 0 ≤ Q caseArg c)
      (hb : ∀ (caseArg : Bool) (c : CoordinateIndex (Fin N) n T Λ), 0 ≤ b caseArg c)
      (hpos : ∀ (caseArg : Bool) (c : CoordinateIndex (Fin N) n T Λ) (_a : Q caseArg c ≠ 0), 0 < b caseArg c)
      (cap : (caseArg : Bool) → Set Ω) (hcapm : ∀ (caseArg : Bool), MeasurableSet (cap caseArg))
      (hcap : ∀ (caseArg : Bool), 1 - epsilon caseArg ≤ (E caseArg).ground.μ.real (cap caseArg))
      (budget :
        ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (c : CoordinateIndex (Fin N) n T Λ),
          Transactions.comparisonBracket (E caseArg) (Transactions.coordinateRead c) (f caseArg c)
              (Transactions.comparisonExit (E caseArg) (y caseArg) (clearance caseArg)) (H caseArg) z ≤
            ENNReal.ofReal (Q caseArg c))
      (href :
        ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg),
          reflectedForcing (NNReal.coe_nonneg (H caseArg)) mindFloor (g caseArg z) (hg caseArg z)
              ((y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) 0) (v caseArg z) =
            Transactions.referenceRestriction (H caseArg) (y caseArg z))
      (hrefdriver :
        ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type))
          (c : CoordinateIndex (Fin N) n T Λ),
          (v caseArg z : (a : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type)) → MindState (Fin N) n T Λ) t c =
            ItoFiltration.itoVecCont (E caseArg).ground.brownian (E caseArg).horizon (f caseArg c)
                ⟨(↑t : ℝ), t.property.left⟩ z +
              (defect caseArg z : (a : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type)) → MindState (Fin N) n T Λ) t c)
      (hdefect :
        ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type)),
          ‖(defect caseArg z : (a : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type)) → MindState (Fin N) n T Λ) t‖ ≤
            comparison caseArg)
      (hstart :
        ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg),
          ‖(↑((E caseArg).supportHistory z).start : MindState (Fin N) n T Λ) -
                (y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) 0‖ ≤
            entering caseArg)
      (hmodes :
        ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg),
          IntervalIntegrable
            (fun (s : ℝ) =>
              ‖assembledDrift ((E caseArg).supportHistory z).data
                    ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledInput s)
                    ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledMode s)
                    ((ContinuousMap.IccExtend (NNReal.coe_nonneg (H caseArg))
                          (Transactions.referenceRestriction (H caseArg) (y caseArg z)) :
                        (a : ℝ) → MindState (Fin N) n T Λ)
                      s) -
                  g caseArg z s‖)
            MeasureTheory.volume 0 (↑(H caseArg) : ℝ))
      (hmode :
        ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type)),
          ∫ (s : ℝ) in 0..(↑t : ℝ),
              ‖assembledDrift ((E caseArg).supportHistory z).data
                    ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledInput s)
                    ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledMode s)
                    ((ContinuousMap.IccExtend (NNReal.coe_nonneg (H caseArg))
                          (Transactions.referenceRestriction (H caseArg) (y caseArg z)) :
                        (a : ℝ) → MindState (Fin N) n T Λ)
                      s) -
                  g caseArg z s‖ ≤
            mode caseArg)
      (hlip :
        ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type))
          (x : MindState (Fin N) n T Λ) (_a : PhysicalMindState x)
          (_a :
            ‖x -
                  (Transactions.referenceRestriction (H caseArg) (y caseArg z) :
                      (a : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type)) → MindState (Fin N) n T Λ)
                    t‖ ≤
              (↑(clearance caseArg) : ℝ)),
          ‖assembledDrift ((E caseArg).supportHistory z).data
                  ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledInput (↑t : ℝ))
                  ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledMode (↑t : ℝ)) x -
                assembledDrift ((E caseArg).supportHistory z).data
                  ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledInput (↑t : ℝ))
                  ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledMode (↑t : ℝ))
                  ((Transactions.referenceRestriction (H caseArg) (y caseArg z) :
                      (a : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type)) → MindState (Fin N) n T Λ)
                    t)‖ ≤
            L caseArg *
              ‖x -
                  (Transactions.referenceRestriction (H caseArg) (y caseArg z) :
                      (a : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type)) → MindState (Fin N) n T Λ)
                    t‖)
      (hclose :
        ∀ (caseArg : Bool),
          Transactions.transactionError (↑(H caseArg) : ℝ) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode caseArg)
              (comparison caseArg) <
            (↑(clearance caseArg) : ℝ))
      (hyphys :
        ∀ (caseArg : Bool) (z : Ω) (t : NNReal),
          PhysicalMindState ((y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t))
      (c : (caseArg : Bool) → Bool) (K : (caseArg : Bool) → ℕ) (guardMod scoreMod : (caseArg : Bool) → (a : Fin N) → ℝ)
      (hgm : ∀ (caseArg : Bool) (j : Fin N), 0 ≤ guardMod caseArg j)
      (hsm : ∀ (caseArg : Bool) (j : Fin N), 0 ≤ scoreMod caseArg j)
      (guardLip :
        ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 (↑(H caseArg) : ℝ))
          (x : PhysicalState N n T Λ)
          (_a :
            ‖(↑x : MindState (Fin N) n T Λ) - (y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal‖ ≤
              (↑(clearance caseArg) : ℝ))
          (j : Fin N),
          |(((E caseArg).supportHistory z).reads.guards (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ) x j -
                (((E caseArg).supportHistory z).reads.guards (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                  ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
            guardMod caseArg j *
              ‖(↑x : MindState (Fin N) n T Λ) - (y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal‖)
      (scoreLip :
        ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 (↑(H caseArg) : ℝ))
          (x : PhysicalState N n T Λ)
          (_a :
            ‖(↑x : MindState (Fin N) n T Λ) - (y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal‖ ≤
              (↑(clearance caseArg) : ℝ))
          (j : Fin N),
          |(((E caseArg).supportHistory z).reads.scores (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ) x j -
                (((E caseArg).supportHistory z).reads.scores (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                  ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
            scoreMod caseArg j *
              ‖(↑x : MindState (Fin N) n T Λ) - (y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal‖)
      (lo hi : (caseArg : Bool) → (a : Ω) → (a : ℕ) → ℝ) (winner : (caseArg : Bool) → (a : Ω) → (a : ℕ) → Fin N)
      (htimes :
        ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
          0 ≤ lo caseArg z k ∧ lo caseArg z k ≤ hi caseArg z k ∧ hi caseArg z k ≤ (↑(H caseArg) : ℝ))
      (hreleases :
        ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
          Transactions.windowRelease (hi caseArg z) (((E caseArg).supportHistory z).pause (c caseArg)) k ≤ hi caseArg z k)
      (before :
        ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg) (t : ℝ)
          (_a :
            t ∈
              Set.Ico (Transactions.windowRelease (lo caseArg z) (((E caseArg).supportHistory z).pause (c caseArg)) k)
                (lo caseArg z k))
          (j : Fin N),
          (((E caseArg).supportHistory z).reads.guards (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j +
              guardMod caseArg j *
                Transactions.transactionError (↑(H caseArg) : ℝ) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode caseArg)
                  (comparison caseArg) <
            0)
      (qualifies :
        ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
          guardMod caseArg (winner caseArg z k) *
              Transactions.transactionError (↑(H caseArg) : ℝ) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode caseArg)
                (comparison caseArg) ≤
            (((E caseArg).supportHistory z).reads.guards (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
              ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) (hi caseArg z k).toNNReal,
                hyphys caseArg z (hi caseArg z k).toNNReal⟩
              (winner caseArg z k))
      (dominates :
        ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg) (t : ℝ)
          (_a : t ∈ Set.Icc (lo caseArg z k) (hi caseArg z k)) (j : Fin N) (_a : j ≠ winner caseArg z k),
          guardMod caseArg (winner caseArg z k) *
                Transactions.transactionError (↑(H caseArg) : ℝ) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode caseArg)
                  (comparison caseArg) ≤
              (((E caseArg).supportHistory z).reads.guards (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal, hyphys caseArg z t.toNNReal⟩
                (winner caseArg z k) ∧
            (((E caseArg).supportHistory z).reads.scores (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                  ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j +
                scoreMod caseArg j *
                  Transactions.transactionError (↑(H caseArg) : ℝ) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode caseArg)
                    (comparison caseArg) <
              (((E caseArg).supportHistory z).reads.scores (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                  ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal, hyphys caseArg z t.toNNReal⟩
                  (winner caseArg z k) -
                scoreMod caseArg (winner caseArg z k) *
                  Transactions.transactionError (↑(H caseArg) : ℝ) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode caseArg)
                    (comparison caseArg))
      (ell : (a : T) → (a : Fin n) → ℝ) (target alternative : Fin N)
      (measure_match : (E true).ground.μ = (E false).ground.μ) :
    have prob := fun (o : Bool) =>
        (E o).ground.μ.real {z : Ω | ((E o).supportRecord (H o) (c o) (K o) z).2 = Sum.inl target};
      have reference := fun (o : Bool) => (E o).ground.μ.real {z : Ω | winner o z (K o) = target};
      have failure := fun (o : Bool) =>
        min 1 (epsilon o + ∑ j : CoordinateIndex (Fin N) n T Λ, Transactions.bracketPrice (b o j) (Q o j));
      (∀
          (_calibration :
            ∀ (o : Bool) (z : Ω) (x : PhysicalState N n T Λ) (j : Fin N),
              (((E o).supportHistory z).reads.scores (c o) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ) x j =
                mindActivity (↑x : MindState (Fin N) n T Λ) j +
                  ∑ a : T, ∑ d : Fin n, ell a d * mindValue (↑x : MindState (Fin N) n T Λ) j d a)
          (o : Bool) (z : Ω) (t : ℝ),
          Transactions.ownershipScore ((E o).supportHistory z) ell target alternative t =
            (((E o).supportHistory z).reads.scores (c o) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                ((((E o).supportHistory z).realPath : (a : ℝ) → PhysicalState N n T Λ) t) target -
              (((E o).supportHistory z).reads.scores (c o) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                ((((E o).supportHistory z).realPath : (a : ℝ) → PhysicalState N n T Λ) t) alternative) ∧
        (∀ (z : Ω) (t : ℝ) (_a : 0 ≤ t),
            Transactions.ownershipScore ((E true).supportHistory z) ell target alternative t -
                Transactions.ownershipScore ((E false).supportHistory z) ell target alternative t =
              ((E true).supportHistory z).x t target - ((E true).supportHistory z).x t alternative -
                      (((E false).supportHistory z).x t target - ((E false).supportHistory z).x t alternative) +
                    (Transactions.enteringContrast ((E true).supportHistory z) ell target alternative -
                      Transactions.enteringContrast ((E false).supportHistory z) ell target alternative) +
                  (Transactions.ownershipWrite ((E true).supportHistory z) ell target alternative t -
                    Transactions.ownershipWrite ((E false).supportHistory z) ell target alternative t) +
                (Transactions.ownershipNoise ((E true).supportHistory z) ell target alternative t -
                  Transactions.ownershipNoise ((E false).supportHistory z) ell target alternative t)) ∧
          (∀ (o : Bool) (a : (a : CoordinateIndex (Fin N) n T Λ) → ℝ)
              (_a_1 : ∀ (j : CoordinateIndex (Fin N) n T Λ) (_a_1 : mindFloor j = true), a j = 0) (z : Ω) (s t : ℝ)
              (_a_2 : 0 ≤ s) (_a_3 : s ≤ t),
              Transactions.linearValue ((E o).supportHistory z) a t -
                  Transactions.linearValue ((E o).supportHistory z) a s =
                (∫ (u : ℝ) in s..t, Transactions.linearDrift ((E o).supportHistory z) a u) +
                  ∑ j : CoordinateIndex (Fin N) n T Λ,
                    a j *
                      ((((E o).supportHistory z).driver : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal j -
                        (((E o).supportHistory z).driver : (a : NNReal) → MindState (Fin N) n T Λ) s.toNNReal j)) ∧
            (∀ (o : Bool), |prob o - reference o| ≤ failure o) ∧
              |prob true - prob false - (reference true - reference false)| ≤ failure true + failure false ∧
                ∀ (_a : failure true + failure false < reference true - reference false),
                  prob false < prob true ∧
                    0 <
                      (E false).ground.μ.real
                        {z : Ω |
                          ((E true).supportRecord (H true) (c true) (K true) z).2 = Sum.inl target ∧
                            ((E false).supportRecord (H false) (c false) (K false) z).2 ≠ Sum.inl target} :=
  @MindFormal.Transactions.paired_full_native_writes Ω inst N n T Λ J inst_1 inst_2 inst_3 E H hH y hadapt g hg v defect f clearance b Q L entering mode comparison epsilon hL he hm hc hQ hb hpos cap hcapm hcap budget href hrefdriver hdefect hstart hmodes hmode hlip hclose hyphys c K guardMod scoreMod hgm hsm guardLip scoreLip lo hi winner htimes hreleases before qualifies dominates ell target alternative measure_match

set_option maxHeartbeats 2000000 in
-- Elaborating every control in the complete dependent family requires this budget.
/-- 17.8; ORDER L50. For every original state-dependent-noise experiment, a fixed finite value
contrast is almost surely constant on the whole interval iff its complete drift is zero almost
everywhere and its summed own-noise loading is zero almost everywhere for each Brownian
source. Summation precedes squaring, so correlated cancellations are retained. P (primitive
data, indices and instruments): `Ω`, `inst`, `N`, `n`, `T`, `Λ`, `J`, `inst_1`, `inst_2`,
`inst_3`, `E`, `a`, `H`. E (standing admission and the entry's specified holds/domain
controls): `ha`, `hH`. U: none. Proof: `MindFormal.Transactions.linear_const_iff`. Details:
L50.md. -/
@[clause "17.8" 2]
theorem result_17_8_contrast_constancy
    {Ω : Type u_1} [inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2} {Λ : Type u_3} {J : Type u_4} [inst_1 : Fintype T]
      [inst_2 : Fintype Λ] [inst_3 : Fintype J] (E : StateExperiment Ω N n T Λ J)
      (a : (a : CoordinateIndex (Fin N) n T Λ) → ℝ)
      (ha : ∀ (c : CoordinateIndex (Fin N) n T Λ) (_a_1 : mindFloor c = true), a c = 0) {H : NNReal} (hH : H ≤ E.horizon) :
    (∀ᵐ (z : Ω) ∂E.ground.μ,
          ∀ (s : ℝ) (_a_1 : s ∈ Set.Icc 0 (↑H : ℝ)),
            Transactions.linearValue (E.supportHistory z) a s = Transactions.linearValue (E.supportHistory z) a 0) ↔
        ∀ᵐ (z : Ω) ∂E.ground.μ,
          (∀ᵐ (s : ℝ), ∀ (_a_1 : s ∈ Set.Ioo 0 (↑H : ℝ)), Transactions.linearDrift (E.supportHistory z) a s = 0) ∧
            ∀ᵐ (s : NNReal) ∂MathFin.ItoIntegralCLM.timeMeasure_T H,
              ∀ (j : J), ∑ c : CoordinateIndex (Fin N) n T Λ, a c * E.ownLoading z (↑s : ℝ) c j = 0 :=
  @MindFormal.Transactions.linear_const_iff Ω inst N n T Λ J inst_1 inst_2 inst_3 E a ha H hH

set_option maxHeartbeats 2000000 in
-- Elaborating every control in the complete dependent family requires this budget.
/-- 17.8; ORDER L50. TX3.2 for a finite contrast battery at a chosen stopping time: the
accumulated stopped bracket and common cap failure derive the exact clipped union-bound
probability. On that event the complete negative variation plus allowance preserves the sign
up to the stop; sufficient opposite drift gives strict reversal. A zero bracket permits zero
allowance and pays zero tail; no independence is assumed. P (primitive data, indices and
instruments): `Ω`, `inst`, `N`, `n`, `T`, `Λ`, `J`, `inst_1`, `inst_2`, `inst_3`, `E`, `K`,
`inst_4`, `a`, `τ`, `H`, `allowance`, `Q`, `cap`, `epsilon`. E (standing admission and the
entry's specified holds/domain controls): `ha`, `hτ`, `hH`, `hQ`, `hallow`, `hpos`, `hm`,
`hcap`, `budget`. U: none. Proof: `MindFormal.Transactions.stopped_finite_contrast_margin`.
Details: L50.md. -/
@[clause "17.8" 3]
theorem result_17_8_finite_stopped_margin
    {Ω : Type u_1} [inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2} {Λ : Type u_3} {J : Type u_4} [inst_1 : Fintype T]
      [inst_2 : Fintype Λ] [inst_3 : Fintype J] (E : StateExperiment Ω N n T Λ J) {K : Type u_5} [inst_4 : Fintype K]
      (a : (a : K) → (a : CoordinateIndex (Fin N) n T Λ) → ℝ)
      (ha : ∀ (k : K) (c : CoordinateIndex (Fin N) n T Λ) (_a_1 : mindFloor c = true), a k c = 0)
      (τ : (a : Ω) → WithTop NNReal) (hτ : MeasureTheory.IsStoppingTime E.ground.filtration τ) {H : NNReal}
      (hH : H ≤ E.horizon) (allowance Q : (a : K) → ℝ) (hQ : ∀ (k : K), 0 ≤ Q k) (hallow : ∀ (k : K), 0 ≤ allowance k)
      (hpos : ∀ (k : K) (_a : Q k ≠ 0), 0 < allowance k) (cap : Set Ω) (hm : MeasurableSet cap) {epsilon : ℝ}
      (hcap : 1 - epsilon ≤ E.ground.μ.real cap)
      (budget : ∀ (z : Ω) (_a_1 : z ∈ cap) (k : K), Transactions.comparisonBracket E (a k) 0 τ H z ≤ ENNReal.ofReal (Q k)) :
    ∃ (good : Set Ω),
        MeasurableSet good ∧
          good ⊆ cap ∧
            max 0 (1 - epsilon - ∑ k : K, Transactions.bracketPrice (allowance k) (Q k)) ≤ E.ground.μ.real good ∧
              ∀ (z : Ω) (_a_1 : z ∈ good) (k : K),
                (∀ (V : ℝ)
                    (_a_2 :
                      ∫ (s : ℝ) in 0..(↑(ItoFiltration.stopTime (τ z) H) : ℝ),
                          max (-Transactions.linearDrift (E.supportHistory z) (a k) s) 0 ≤
                        V)
                    (_a_3 : V + allowance k < Transactions.linearValue (E.supportHistory z) (a k) 0) (t : NNReal)
                    (_a_4 : t ≤ H),
                    0 < Transactions.linearValue (E.supportHistory z) (a k) (↑(ItoFiltration.stopTime (τ z) t) : ℝ)) ∧
                  ∀ (chi : ℝ) (_a_2 : 0 < chi)
                    (_a_3 :
                      ∫ (s : ℝ) in 0..(↑(ItoFiltration.stopTime (τ z) H) : ℝ),
                          Transactions.linearDrift (E.supportHistory z) (a k) s ≤
                        -Transactions.linearValue (E.supportHistory z) (a k) 0 - allowance k - chi),
                    Transactions.linearValue (E.supportHistory z) (a k) (↑(ItoFiltration.stopTime (τ z) H) : ℝ) < 0 :=
  @MindFormal.Transactions.stopped_finite_contrast_margin Ω inst N n T Λ J inst_1 inst_2 inst_3 E K inst_4 a ha τ hτ H hH allowance Q hQ hallow hpos cap hm epsilon hcap budget

set_option maxHeartbeats 2000000 in
-- Elaborating every control in the complete dependent family requires this budget.
/-- 17.8; ORDER L50. TX3.3's held-pattern mean is calculated from the separately rated held III
maps, including the projection shortfall and the orthogonal entering bank. Each kind/horizon
index has its own eta and tau; these are arbitrary finite families, not one merged rate. P
(primitive data, indices and instruments): `N`, `A`, `inst`, `F`, `ell`, `v0`, `eta`, `tau`,
`delivery`, `h`. E (standing admission and the entry's specified holds/domain controls): none.
U: none. Proof: `MindFormal.Transactions.allocation_mean_formula`. Details: L50.md. -/
@[clause "17.8" 4]
theorem result_17_8_allocation_mean
    {N : ℕ} {A : Type u_1} [inst : Fintype A] (F : (a : Fin N) → ℝ) (ell v0 : (a : A) → (a : Fin N) → ℝ)
      (eta tau delivery : (a : A) → ℝ) (h : ℝ) :
    Transactions.allocationMean F ell v0 eta tau delivery h =
        ∑ a : A, ∑ i : Fin N, ell a i * v0 a i +
          ∑ a : A,
            ((∑ i : Fin N, ell a i * F i) / ∑ i : Fin N, F i ^ 2) * (tau a * delivery a - ∑ i : Fin N, F i * v0 a i) *
              (1 - Real.exp (-((eta a * ∑ i : Fin N, F i ^ 2) / tau a) * h)) :=
  @MindFormal.Transactions.allocation_mean_formula N A inst F ell v0 eta tau delivery h

set_option maxHeartbeats 2000000 in
-- Elaborating every control in the complete dependent family requires this budget.
/-- 17.8; ORDER L50. TX3.3 derives the Gaussian law, mean, variance and positive-sign chance from
the original joint Brownian basis and deterministic held loading construction. Its variance
retains the perpendicular h term and each projection filter. The zero-variance case is the
deterministic sign. The presence, response, delivery and noise coefficients are held only in
this named comparison. P (primitive data, indices and instruments): `N`, `Ω`, `A`, `inst`,
`inst_1`, `mu`, `filtration`, `B`, `H`, `F`, `ell`, `v0`, `eta`, `tau`, `delivery`, `sigma`. E
(standing admission and the entry's specified holds/domain controls): `inst_2`, `hB`, `hS`,
`hg`. U: none. Proof: `MindFormal.Transactions.gaussian_allocation_read`. Details: L50.md. -/
@[clause "17.8" 4]
theorem result_17_8_allocation_gaussian
    {N : ℕ} {Ω : Type u_1} {A : Type u_2} [inst : MeasurableSpace Ω] [inst_1 : Fintype A] {mu : MeasureTheory.Measure Ω}
      [inst_2 : MeasureTheory.IsProbabilityMeasure mu] {filtration : MeasureTheory.Filtration NNReal inferInstance}
      {B : (a : A × Fin N) → (a : NNReal) → (a : Ω) → ℝ} (hB : BrownianFiltration mu filtration B) (H : NNReal)
      (F : (a : Fin N) → ℝ) (ell v0 : (a : A) → (a : Fin N) → ℝ) (eta tau delivery sigma : (a : A) → ℝ)
      (hS : ∑ i : Fin N, F i ^ 2 ≠ 0) (hg : ∀ (a : A), 0 < (eta a * ∑ i : Fin N, F i ^ 2) / tau a) :
    have P := fun (a : A) => (Transactions.patternProjection F : (a : (a : Fin N) → ℝ) → (a : Fin N) → ℝ) (ell a);
      have Q := fun (a : A) => ell a - P a;
      have f := fun (p : A × Fin N) => Transactions.allocationLoading (hg p.1) H (sigma p.1) (P p.1) (Q p.1) p.2;
      have m := Transactions.allocationMean F ell v0 eta tau delivery (↑H : ℝ);
      have V :=
        ∑ a : A,
          sigma a ^ 2 *
            ((↑H : ℝ) * ∑ i : Fin N, Q a i ^ 2 +
              (1 - Real.exp (-2 * ((eta a * ∑ i : Fin N, F i ^ 2) / tau a) * (↑H : ℝ))) /
                  (2 * ((eta a * ∑ i : Fin N, F i ^ 2) / tau a)) *
                ∑ i : Fin N, P a i ^ 2);
      have X := fun (z : Ω) =>
        m +
          (↑(↑(ItoFiltration.itoVec hB H fun (p : A × Fin N) =>
                      (ItoFiltration.deterministicLp H :
                          (a : ↥(MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioc 0 (↑H : ℝ))))) →
                            ↥(MeasureTheory.Lp ℝ 2 (ItoFiltration.predMeasure filtration mu H)))
                        (f p)) :
                  Ω →ₘ[mu] ℝ) :
              (a : Ω) → ℝ)
            z;
      ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal m V.toNNReal) mu ∧
        ∫ (z : Ω), X z ∂mu = m ∧
          ProbabilityTheory.variance X mu = V ∧
            (∀ (_a : 0 < V), mu.real {z : Ω | 0 < X z} = Transactions.normalCDF (m / √V)) ∧
              ∀ (_a : V = 0), mu.real {z : Ω | 0 < X z} = if 0 < m then 1 else 0 :=
  @MindFormal.Transactions.gaussian_allocation_read N Ω A inst inst_1 mu inst_2 filtration B hB H F ell v0 eta tau delivery sigma hS hg

set_option maxHeartbeats 2000000 in
-- Elaborating every control in the complete dependent family requires this budget.
/-- 17.8; ORDER L50. The optional entering Gaussian adds its propagated covariance. Measurability
at time zero and a Gaussian entering law are the corner's specified entering distribution;
independence of future Brownian increments, and therefore the sum law and variance, are
derived. The entering bank may have arbitrary admitted cross-element covariance. P (primitive
data, indices and instruments): `N`, `Ω`, `A`, `inst`, `inst_1`, `mu`, `filtration`, `B`, `H`,
`F`, `ell`, `eta`, `tau`, `sigma`, `v0`, `deliveredMean`. E (standing admission and the
entry's specified holds/domain controls): `inst_2`, `hB`, `hS`, `hg`, `h0`, `hgauss`. U: none.
Proof: `MindFormal.Transactions.gaussian_allocation_initial`. Details: L50.md. -/
@[clause "17.8" 4]
theorem result_17_8_allocation_initial_gaussian
    {N : ℕ} {Ω : Type u_1} {A : Type u_2} [inst : MeasurableSpace Ω] [inst_1 : Fintype A] {mu : MeasureTheory.Measure Ω}
      [inst_2 : MeasureTheory.IsProbabilityMeasure mu] {filtration : MeasureTheory.Filtration NNReal inferInstance}
      {B : (a : A × Fin N) → (a : NNReal) → (a : Ω) → ℝ} (hB : BrownianFiltration mu filtration B) (H : NNReal)
      (F : (a : Fin N) → ℝ) (ell : (a : A) → (a : Fin N) → ℝ) (eta tau sigma : (a : A) → ℝ) (hS : ∑ i : Fin N, F i ^ 2 ≠ 0)
      (hg : ∀ (a : A), 0 < (eta a * ∑ i : Fin N, F i ^ 2) / tau a) (v0 : (a : Ω) → (a : A × Fin N) → ℝ) (h0 : Measurable[filtration 0] v0)
      (hgauss : ProbabilityTheory.HasGaussianLaw v0 mu) (deliveredMean : ℝ) :
    have P := fun (a : A) => (Transactions.patternProjection F : (a : (a : Fin N) → ℝ) → (a : Fin N) → ℝ) (ell a);
      have Q := fun (a : A) => ell a - P a;
      have f := fun (p : A × Fin N) => Transactions.allocationLoading (hg p.1) H (sigma p.1) (P p.1) (Q p.1) p.2;
      have Z := (⇑(Transactions.allocationEnteringRead F ell eta tau (↑H : ℝ)) : (a : (a : A × Fin N) → ℝ) → ℝ) ∘ v0;
      have V :=
        ∑ a : A,
          sigma a ^ 2 *
            ((↑H : ℝ) * ∑ i : Fin N, Q a i ^ 2 +
              (1 - Real.exp (-2 * ((eta a * ∑ i : Fin N, F i ^ 2) / tau a) * (↑H : ℝ))) /
                  (2 * ((eta a * ∑ i : Fin N, F i ^ 2) / tau a)) *
                ∑ i : Fin N, P a i ^ 2);
      have X := fun (z : Ω) =>
        deliveredMean + Z z +
          (↑(↑(ItoFiltration.itoVec hB H fun (p : A × Fin N) =>
                      (ItoFiltration.deterministicLp H :
                          (a : ↥(MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioc 0 (↑H : ℝ))))) →
                            ↥(MeasureTheory.Lp ℝ 2 (ItoFiltration.predMeasure filtration mu H)))
                        (f p)) :
                  Ω →ₘ[mu] ℝ) :
              (a : Ω) → ℝ)
            z;
      ProbabilityTheory.IndepFun Z
          (↑(↑(ItoFiltration.itoVec hB H fun (p : A × Fin N) =>
                    (ItoFiltration.deterministicLp H :
                        (a : ↥(MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioc 0 (↑H : ℝ))))) →
                          ↥(MeasureTheory.Lp ℝ 2 (ItoFiltration.predMeasure filtration mu H)))
                      (f p)) :
                Ω →ₘ[mu] ℝ) :
            (a : Ω) → ℝ)
          mu ∧
        ProbabilityTheory.HasLaw X
            (ProbabilityTheory.gaussianReal (deliveredMean + ∫ (z : Ω), Z z ∂mu)
              ((ProbabilityTheory.variance Z mu).toNNReal + V.toNNReal))
            mu ∧
          ProbabilityTheory.variance X mu = ProbabilityTheory.variance Z mu + V :=
  @MindFormal.Transactions.gaussian_allocation_initial N Ω A inst inst_1 mu inst_2 filtration B hB H F ell eta tau sigma hS hg v0 h0 hgauss deliveredMean

set_option maxHeartbeats 2000000 in
-- Elaborating every control in the complete dependent family requires this budget.
/-- 17.8; ORDER L50. The exact ordered affine-map difference includes the projector commutator and
both delivery translations. These are the held comparison's maps, with no symmetry or equality
of their coefficients imposed. P (primitive data, indices and instruments): `N`, `P1`, `P2`,
`chi1`, `chi2`, `j1`, `j2`, `v`. E (standing admission and the entry's specified holds/domain
controls): none. U: none. Proof: `MindFormal.Transactions.ordered_affine_maps`. Details:
L50.md. -/
@[clause "17.8" 5]
theorem result_17_8_ordered_affine
    {N : ℕ} (P1 P2 : Module.End ℝ ((a : Fin N) → ℝ)) (chi1 chi2 : ℝ) (j1 j2 v : (a : Fin N) → ℝ) :
    v - chi1 • (P1 : (a : (a : Fin N) → ℝ) → (a : Fin N) → ℝ) v + j1 -
              chi2 •
                (P2 : (a : (a : Fin N) → ℝ) → (a : Fin N) → ℝ)
                  (v - chi1 • (P1 : (a : (a : Fin N) → ℝ) → (a : Fin N) → ℝ) v + j1) +
            j2 -
          (v - chi2 • (P2 : (a : (a : Fin N) → ℝ) → (a : Fin N) → ℝ) v + j2 -
              chi1 •
                (P1 : (a : (a : Fin N) → ℝ) → (a : Fin N) → ℝ)
                  (v - chi2 • (P2 : (a : (a : Fin N) → ℝ) → (a : Fin N) → ℝ) v + j2) +
            j1) =
        (chi1 * chi2) •
            ((P2 : (a : (a : Fin N) → ℝ) → (a : Fin N) → ℝ) ((P1 : (a : (a : Fin N) → ℝ) → (a : Fin N) → ℝ) v) -
              (P1 : (a : (a : Fin N) → ℝ) → (a : Fin N) → ℝ) ((P2 : (a : (a : Fin N) → ℝ) → (a : Fin N) → ℝ) v)) +
          (j1 - chi2 • (P2 : (a : (a : Fin N) → ℝ) → (a : Fin N) → ℝ) j1 + j2 -
              (j2 - chi1 • (P1 : (a : (a : Fin N) → ℝ) → (a : Fin N) → ℝ) j2) -
            j1) :=
  @MindFormal.Transactions.ordered_affine_maps N P1 P2 chi1 chi2 j1 j2 v

set_option maxHeartbeats 2000000 in
-- Elaborating every control in the complete dependent family requires this budget.
/-- 17.8; ORDER L50. TX3.4 for the actual held III maps with zero delivery in this named corner.
The two exposure factors retain arbitrary eta and tau, so the theorem applies separately to
every unequal kind/horizon rate. No such hold is imposed on a native allocation. P (primitive
data, indices and instruments): `N`, `F1`, `F2`, `v`, `eta`, `tau`, `h1`, `h2`. E (standing
admission and the entry's specified holds/domain controls): none. U: none. Proof:
`MindFormal.Transactions.held_exposure_order`. Details: L50.md. -/
@[clause "17.8" 5]
theorem result_17_8_held_exposure_order
    {N : ℕ} (F1 F2 v : (a : Fin N) → ℝ) (eta tau h1 h2 : ℝ) :
    Transactions.heldValueMap F2 eta tau 0 h2 (Transactions.heldValueMap F1 eta tau 0 h1 v) -
          Transactions.heldValueMap F1 eta tau 0 h1 (Transactions.heldValueMap F2 eta tau 0 h2 v) =
        ((1 - Real.exp (-((eta * ∑ j : Fin N, F1 j ^ 2) / tau) * h1)) *
            (1 - Real.exp (-((eta * ∑ j : Fin N, F2 j ^ 2) / tau) * h2))) •
          ((Transactions.patternProjection F2 : (a : (a : Fin N) → ℝ) → (a : Fin N) → ℝ)
              ((Transactions.patternProjection F1 : (a : (a : Fin N) → ℝ) → (a : Fin N) → ℝ) v) -
            (Transactions.patternProjection F1 : (a : (a : Fin N) → ℝ) → (a : Fin N) → ℝ)
              ((Transactions.patternProjection F2 : (a : (a : Fin N) → ℝ) → (a : Fin N) → ℝ) v)) :=
  @MindFormal.Transactions.held_exposure_order N F1 F2 v eta tau h1 h2

set_option maxHeartbeats 2000000 in
-- Elaborating every control in the complete dependent family requires this budget.
/-- 17.8; ORDER L50. The source's directions (c,0) and (c,c), for any nonzero scale, have the
nonzero commutator (0,1/2) on (1,0). Scaling below admitted presence levels leaves the
projectors unchanged. This is the exact source algebra, not a constructed native behavioral
counterexample. P (primitive data, indices and instruments): `c`. E (standing admission and
the entry's specified holds/domain controls): `hc`. U: none. Proof:
`MindFormal.Transactions.two_pattern_commutator`. Details: L50.md. -/
@[clause "17.8" 5]
theorem result_17_8_noncommuting_patterns
    {c : ℝ} (hc : c ≠ 0) :
    have F1 := ![c, 0];
      have F2 := ![c, c];
      (Transactions.patternProjection F2 : (a : (a : Fin 2) → ℝ) → (a : Fin 2) → ℝ)
            ((Transactions.patternProjection F1 : (a : (a : Fin 2) → ℝ) → (a : Fin 2) → ℝ) ![1, 0]) -
          (Transactions.patternProjection F1 : (a : (a : Fin 2) → ℝ) → (a : Fin 2) → ℝ)
            ((Transactions.patternProjection F2 : (a : (a : Fin 2) → ℝ) → (a : Fin 2) → ℝ) ![1, 0]) =
        ![0, 1 / 2] :=
  @MindFormal.Transactions.two_pattern_commutator c hc

set_option maxHeartbeats 2000000 in
-- Elaborating every control in the complete dependent family requires this budget.
/-- 17.11; ORDER L50. The complete paired ownership accounting is coupled to both original native
response histories through verified full-state reference and finite window controls. The two
error bills and positive actual switching mass are derived. A reference keeping-probability
increase larger than both bills implies strictly more actual keeping; legal ownership alone
supplies none of these margins. P (primitive data, indices and instruments): `Ω`, `inst`, `N`,
`n`, `T`, `Λ`, `J`, `inst_1`, `inst_2`, `inst_3`, `E`, `H`, `y`, `g`, `v`, `defect`, `f`,
`clearance`, `b`, `Q`, `L`, `entering`, `mode`, `comparison`, `epsilon`, `cap`, `c`, `K`,
`guardMod`, `scoreMod`, `lo`, `hi`, `winner`, `ell`, `target`, `alternative`. E (standing
admission and the entry's specified holds/domain controls): `hH`, `hadapt`, `hg`, `hL`, `he`,
`hm`, `hc`, `hQ`, `hb`, `hpos`, `hcapm`, `hcap`, `budget`, `href`, `hrefdriver`, `hdefect`,
`hstart`, `hmodes`, `hmode`, `hlip`, `hclose`, `hyphys`, `hgm`, `hsm`, `guardLip`, `scoreLip`,
`htimes`, `hreleases`, `before`, `qualifies`, `dominates`, `measure_match`. U: none. Proof:
`MindFormal.Transactions.paired_full_native_writes`. Details: L50.md. -/
@[clause "17.11" 1]
theorem result_17_11_keeping_native
    {Ω : Type u_1} [inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2} {Λ : Type u_3} {J : Type u_4} [inst_1 : Fintype T]
      [inst_2 : Fintype Λ] [inst_3 : Fintype J] (E : (caseArg : Bool) → StateExperiment Ω N n T Λ J)
      {H : (caseArg : Bool) → NNReal} (hH : ∀ (caseArg : Bool), H caseArg ≤ (E caseArg).horizon)
      (y : (caseArg : Bool) → (a : Ω) → C(NNReal, MindState (Fin N) n T Λ))
      (hadapt :
        ∀ (caseArg : Bool),
          MeasureTheory.StronglyAdapted (E caseArg).ground.filtration fun (t : NNReal) (z : Ω) =>
            (y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t)
      (g : (caseArg : Bool) → (a : Ω) → (a : ℝ) → MindState (Fin N) n T Λ)
      (hg : ∀ (caseArg : Bool) (z : Ω), IntervalIntegrable (g caseArg z) MeasureTheory.volume 0 (↑(H caseArg) : ℝ))
      (v defect : (caseArg : Bool) → (a : Ω) → C((↑(HorizonTime (↑(H caseArg) : ℝ)) : Type), MindState (Fin N) n T Λ))
      (f :
        (caseArg : Bool) →
          (a : CoordinateIndex (Fin N) n T Λ) →
            (a : J) →
              ↥(MeasureTheory.Lp ℝ 2
                  (ItoFiltration.predMeasure (E caseArg).ground.filtration (E caseArg).ground.μ (E caseArg).horizon)))
      (clearance : (caseArg : Bool) → NNReal) (b Q : (caseArg : Bool) → (a : CoordinateIndex (Fin N) n T Λ) → ℝ)
      {L entering mode comparison epsilon : (caseArg : Bool) → ℝ} (hL : ∀ (caseArg : Bool), 0 ≤ L caseArg)
      (he : ∀ (caseArg : Bool), 0 ≤ entering caseArg) (hm : ∀ (caseArg : Bool), 0 ≤ mode caseArg)
      (hc : ∀ (caseArg : Bool), 0 ≤ comparison caseArg)
      (hQ : ∀ (caseArg : Bool) (c : CoordinateIndex (Fin N) n T Λ), 0 ≤ Q caseArg c)
      (hb : ∀ (caseArg : Bool) (c : CoordinateIndex (Fin N) n T Λ), 0 ≤ b caseArg c)
      (hpos : ∀ (caseArg : Bool) (c : CoordinateIndex (Fin N) n T Λ) (_a : Q caseArg c ≠ 0), 0 < b caseArg c)
      (cap : (caseArg : Bool) → Set Ω) (hcapm : ∀ (caseArg : Bool), MeasurableSet (cap caseArg))
      (hcap : ∀ (caseArg : Bool), 1 - epsilon caseArg ≤ (E caseArg).ground.μ.real (cap caseArg))
      (budget :
        ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (c : CoordinateIndex (Fin N) n T Λ),
          Transactions.comparisonBracket (E caseArg) (Transactions.coordinateRead c) (f caseArg c)
              (Transactions.comparisonExit (E caseArg) (y caseArg) (clearance caseArg)) (H caseArg) z ≤
            ENNReal.ofReal (Q caseArg c))
      (href :
        ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg),
          reflectedForcing (NNReal.coe_nonneg (H caseArg)) mindFloor (g caseArg z) (hg caseArg z)
              ((y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) 0) (v caseArg z) =
            Transactions.referenceRestriction (H caseArg) (y caseArg z))
      (hrefdriver :
        ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type))
          (c : CoordinateIndex (Fin N) n T Λ),
          (v caseArg z : (a : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type)) → MindState (Fin N) n T Λ) t c =
            ItoFiltration.itoVecCont (E caseArg).ground.brownian (E caseArg).horizon (f caseArg c)
                ⟨(↑t : ℝ), t.property.left⟩ z +
              (defect caseArg z : (a : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type)) → MindState (Fin N) n T Λ) t c)
      (hdefect :
        ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type)),
          ‖(defect caseArg z : (a : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type)) → MindState (Fin N) n T Λ) t‖ ≤
            comparison caseArg)
      (hstart :
        ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg),
          ‖(↑((E caseArg).supportHistory z).start : MindState (Fin N) n T Λ) -
                (y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) 0‖ ≤
            entering caseArg)
      (hmodes :
        ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg),
          IntervalIntegrable
            (fun (s : ℝ) =>
              ‖assembledDrift ((E caseArg).supportHistory z).data
                    ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledInput s)
                    ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledMode s)
                    ((ContinuousMap.IccExtend (NNReal.coe_nonneg (H caseArg))
                          (Transactions.referenceRestriction (H caseArg) (y caseArg z)) :
                        (a : ℝ) → MindState (Fin N) n T Λ)
                      s) -
                  g caseArg z s‖)
            MeasureTheory.volume 0 (↑(H caseArg) : ℝ))
      (hmode :
        ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type)),
          ∫ (s : ℝ) in 0..(↑t : ℝ),
              ‖assembledDrift ((E caseArg).supportHistory z).data
                    ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledInput s)
                    ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledMode s)
                    ((ContinuousMap.IccExtend (NNReal.coe_nonneg (H caseArg))
                          (Transactions.referenceRestriction (H caseArg) (y caseArg z)) :
                        (a : ℝ) → MindState (Fin N) n T Λ)
                      s) -
                  g caseArg z s‖ ≤
            mode caseArg)
      (hlip :
        ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type))
          (x : MindState (Fin N) n T Λ) (_a : PhysicalMindState x)
          (_a :
            ‖x -
                  (Transactions.referenceRestriction (H caseArg) (y caseArg z) :
                      (a : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type)) → MindState (Fin N) n T Λ)
                    t‖ ≤
              (↑(clearance caseArg) : ℝ)),
          ‖assembledDrift ((E caseArg).supportHistory z).data
                  ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledInput (↑t : ℝ))
                  ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledMode (↑t : ℝ)) x -
                assembledDrift ((E caseArg).supportHistory z).data
                  ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledInput (↑t : ℝ))
                  ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledMode (↑t : ℝ))
                  ((Transactions.referenceRestriction (H caseArg) (y caseArg z) :
                      (a : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type)) → MindState (Fin N) n T Λ)
                    t)‖ ≤
            L caseArg *
              ‖x -
                  (Transactions.referenceRestriction (H caseArg) (y caseArg z) :
                      (a : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type)) → MindState (Fin N) n T Λ)
                    t‖)
      (hclose :
        ∀ (caseArg : Bool),
          Transactions.transactionError (↑(H caseArg) : ℝ) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode caseArg)
              (comparison caseArg) <
            (↑(clearance caseArg) : ℝ))
      (hyphys :
        ∀ (caseArg : Bool) (z : Ω) (t : NNReal),
          PhysicalMindState ((y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t))
      (c : (caseArg : Bool) → Bool) (K : (caseArg : Bool) → ℕ) (guardMod scoreMod : (caseArg : Bool) → (a : Fin N) → ℝ)
      (hgm : ∀ (caseArg : Bool) (j : Fin N), 0 ≤ guardMod caseArg j)
      (hsm : ∀ (caseArg : Bool) (j : Fin N), 0 ≤ scoreMod caseArg j)
      (guardLip :
        ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 (↑(H caseArg) : ℝ))
          (x : PhysicalState N n T Λ)
          (_a :
            ‖(↑x : MindState (Fin N) n T Λ) - (y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal‖ ≤
              (↑(clearance caseArg) : ℝ))
          (j : Fin N),
          |(((E caseArg).supportHistory z).reads.guards (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ) x j -
                (((E caseArg).supportHistory z).reads.guards (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                  ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
            guardMod caseArg j *
              ‖(↑x : MindState (Fin N) n T Λ) - (y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal‖)
      (scoreLip :
        ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 (↑(H caseArg) : ℝ))
          (x : PhysicalState N n T Λ)
          (_a :
            ‖(↑x : MindState (Fin N) n T Λ) - (y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal‖ ≤
              (↑(clearance caseArg) : ℝ))
          (j : Fin N),
          |(((E caseArg).supportHistory z).reads.scores (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ) x j -
                (((E caseArg).supportHistory z).reads.scores (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                  ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
            scoreMod caseArg j *
              ‖(↑x : MindState (Fin N) n T Λ) - (y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal‖)
      (lo hi : (caseArg : Bool) → (a : Ω) → (a : ℕ) → ℝ) (winner : (caseArg : Bool) → (a : Ω) → (a : ℕ) → Fin N)
      (htimes :
        ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
          0 ≤ lo caseArg z k ∧ lo caseArg z k ≤ hi caseArg z k ∧ hi caseArg z k ≤ (↑(H caseArg) : ℝ))
      (hreleases :
        ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
          Transactions.windowRelease (hi caseArg z) (((E caseArg).supportHistory z).pause (c caseArg)) k ≤ hi caseArg z k)
      (before :
        ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg) (t : ℝ)
          (_a :
            t ∈
              Set.Ico (Transactions.windowRelease (lo caseArg z) (((E caseArg).supportHistory z).pause (c caseArg)) k)
                (lo caseArg z k))
          (j : Fin N),
          (((E caseArg).supportHistory z).reads.guards (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j +
              guardMod caseArg j *
                Transactions.transactionError (↑(H caseArg) : ℝ) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode caseArg)
                  (comparison caseArg) <
            0)
      (qualifies :
        ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
          guardMod caseArg (winner caseArg z k) *
              Transactions.transactionError (↑(H caseArg) : ℝ) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode caseArg)
                (comparison caseArg) ≤
            (((E caseArg).supportHistory z).reads.guards (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
              ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) (hi caseArg z k).toNNReal,
                hyphys caseArg z (hi caseArg z k).toNNReal⟩
              (winner caseArg z k))
      (dominates :
        ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg) (t : ℝ)
          (_a : t ∈ Set.Icc (lo caseArg z k) (hi caseArg z k)) (j : Fin N) (_a : j ≠ winner caseArg z k),
          guardMod caseArg (winner caseArg z k) *
                Transactions.transactionError (↑(H caseArg) : ℝ) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode caseArg)
                  (comparison caseArg) ≤
              (((E caseArg).supportHistory z).reads.guards (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal, hyphys caseArg z t.toNNReal⟩
                (winner caseArg z k) ∧
            (((E caseArg).supportHistory z).reads.scores (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                  ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j +
                scoreMod caseArg j *
                  Transactions.transactionError (↑(H caseArg) : ℝ) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode caseArg)
                    (comparison caseArg) <
              (((E caseArg).supportHistory z).reads.scores (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                  ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal, hyphys caseArg z t.toNNReal⟩
                  (winner caseArg z k) -
                scoreMod caseArg (winner caseArg z k) *
                  Transactions.transactionError (↑(H caseArg) : ℝ) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode caseArg)
                    (comparison caseArg))
      (ell : (a : T) → (a : Fin n) → ℝ) (target alternative : Fin N)
      (measure_match : (E true).ground.μ = (E false).ground.μ) :
    have prob := fun (o : Bool) =>
        (E o).ground.μ.real {z : Ω | ((E o).supportRecord (H o) (c o) (K o) z).2 = Sum.inl target};
      have reference := fun (o : Bool) => (E o).ground.μ.real {z : Ω | winner o z (K o) = target};
      have failure := fun (o : Bool) =>
        min 1 (epsilon o + ∑ j : CoordinateIndex (Fin N) n T Λ, Transactions.bracketPrice (b o j) (Q o j));
      (∀
          (_calibration :
            ∀ (o : Bool) (z : Ω) (x : PhysicalState N n T Λ) (j : Fin N),
              (((E o).supportHistory z).reads.scores (c o) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ) x j =
                mindActivity (↑x : MindState (Fin N) n T Λ) j +
                  ∑ a : T, ∑ d : Fin n, ell a d * mindValue (↑x : MindState (Fin N) n T Λ) j d a)
          (o : Bool) (z : Ω) (t : ℝ),
          Transactions.ownershipScore ((E o).supportHistory z) ell target alternative t =
            (((E o).supportHistory z).reads.scores (c o) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                ((((E o).supportHistory z).realPath : (a : ℝ) → PhysicalState N n T Λ) t) target -
              (((E o).supportHistory z).reads.scores (c o) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                ((((E o).supportHistory z).realPath : (a : ℝ) → PhysicalState N n T Λ) t) alternative) ∧
        (∀ (z : Ω) (t : ℝ) (_a : 0 ≤ t),
            Transactions.ownershipScore ((E true).supportHistory z) ell target alternative t -
                Transactions.ownershipScore ((E false).supportHistory z) ell target alternative t =
              ((E true).supportHistory z).x t target - ((E true).supportHistory z).x t alternative -
                      (((E false).supportHistory z).x t target - ((E false).supportHistory z).x t alternative) +
                    (Transactions.enteringContrast ((E true).supportHistory z) ell target alternative -
                      Transactions.enteringContrast ((E false).supportHistory z) ell target alternative) +
                  (Transactions.ownershipWrite ((E true).supportHistory z) ell target alternative t -
                    Transactions.ownershipWrite ((E false).supportHistory z) ell target alternative t) +
                (Transactions.ownershipNoise ((E true).supportHistory z) ell target alternative t -
                  Transactions.ownershipNoise ((E false).supportHistory z) ell target alternative t)) ∧
          (∀ (o : Bool) (a : (a : CoordinateIndex (Fin N) n T Λ) → ℝ)
              (_a_1 : ∀ (j : CoordinateIndex (Fin N) n T Λ) (_a_1 : mindFloor j = true), a j = 0) (z : Ω) (s t : ℝ)
              (_a_2 : 0 ≤ s) (_a_3 : s ≤ t),
              Transactions.linearValue ((E o).supportHistory z) a t -
                  Transactions.linearValue ((E o).supportHistory z) a s =
                (∫ (u : ℝ) in s..t, Transactions.linearDrift ((E o).supportHistory z) a u) +
                  ∑ j : CoordinateIndex (Fin N) n T Λ,
                    a j *
                      ((((E o).supportHistory z).driver : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal j -
                        (((E o).supportHistory z).driver : (a : NNReal) → MindState (Fin N) n T Λ) s.toNNReal j)) ∧
            (∀ (o : Bool), |prob o - reference o| ≤ failure o) ∧
              |prob true - prob false - (reference true - reference false)| ≤ failure true + failure false ∧
                ∀ (_a : failure true + failure false < reference true - reference false),
                  prob false < prob true ∧
                    0 <
                      (E false).ground.μ.real
                        {z : Ω |
                          ((E true).supportRecord (H true) (c true) (K true) z).2 = Sum.inl target ∧
                            ((E false).supportRecord (H false) (c false) (K false) z).2 ≠ Sum.inl target} :=
  @MindFormal.Transactions.paired_full_native_writes Ω inst N n T Λ J inst_1 inst_2 inst_3 E H hH y hadapt g hg v defect f clearance b Q L entering mode comparison epsilon hL he hm hc hQ hb hpos cap hcapm hcap budget href hrefdriver hdefect hstart hmodes hmode hlip hclose hyphys c K guardMod scoreMod hgm hsm guardLip scoreLip lo hi winner htimes hreleases before qualifies dominates ell target alternative measure_match

set_option maxHeartbeats 2000000 in
-- Elaborating every control in the complete dependent family requires this budget.
/-- 17.11; ORDER L50. Both ownership histories and every represented price retain the full
original state-dependent-noise experiment. Complete comparison, mode, bracket, qualification,
rival and release controls derive the actual probability bounds and the exact Gaussian median-
crossing radii. Actual crossings are questions bounded in the conclusion, not assumed to
exist; with no crossing only probability bounds are reported. Reported grid brackets add their
two widths. A gap clearing both bands has the predicted strict sign. P (primitive data,
indices and instruments): `Ω`, `inst`, `N`, `n`, `T`, `Λ`, `J`, `inst_1`, `inst_2`, `inst_3`,
`grid`, `E`, `H`, `y`, `g`, `v`, `defect`, `f`, `clearance`, `b`, `Q`, `L`, `entering`,
`mode`, `comparison`, `epsilon`, `cap`, `c`, `query`, `guardMod`, `scoreMod`, `lo`, `hi`,
`winner`, `release`, `good`, `money`, `fdet`, `mean`, `p0`, `slope`, `dx`, `ell`, `forecast`,
`spread`. E (standing admission and the entry's specified holds/domain controls): `hH`,
`hadapt`, `hg`, `hL`, `he`, `hm`, `hc`, `hQ`, `hb`, `hpos`, `hcapm`, `hcap`, `budget`, `href`,
`hrefdriver`, `hdefect`, `hstart`, `hmodes`, `hmode`, `hlip`, `hclose`, `hyphys`, `hgm`,
`hsm`, `guardLip`, `scoreLip`, `htimes`, `hreleases`, `before`, `qualifies`, `dominates`,
`hne`, `initial`, `after`, `qGuard`, `qOthers`, `hvariance`, `read_at_release`, `hs`, `hv`,
`hspread`, `hmean`, `failure_half`. U: none. Proof:
`MindFormal.Transactions.NativePriceBands`. Details: L50.md. This entry-only partial certificate uses exact one-half grid points; L55 supplies actual crossing brackets and both widths. -/
@[clause "17.11"]
theorem result_17_11_native_price_bands
    {Ω : Type u_1} [inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2} {Λ : Type u_3} {J : Type u_4} [inst_1 : Fintype T]
      [inst_2 : Fintype Λ] [inst_3 : Fintype J] (grid : Finset ℝ)
      (E : (caseArg : Bool × ↥grid) → StateExperiment Ω N n T Λ J) {H : (caseArg : Bool × ↥grid) → NNReal}
      (hH : ∀ (caseArg : Bool × ↥grid), H caseArg ≤ (E caseArg).horizon)
      (y : (caseArg : Bool × ↥grid) → (a : Ω) → C(NNReal, MindState (Fin N) n T Λ))
      (hadapt :
        ∀ (caseArg : Bool × ↥grid),
          MeasureTheory.StronglyAdapted (E caseArg).ground.filtration fun (t : NNReal) (z : Ω) =>
            (y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t)
      (g : (caseArg : Bool × ↥grid) → (a : Ω) → (a : ℝ) → MindState (Fin N) n T Λ)
      (hg : ∀ (caseArg : Bool × ↥grid) (z : Ω), IntervalIntegrable (g caseArg z) MeasureTheory.volume 0 (↑(H caseArg) : ℝ))
      (v defect :
        (caseArg : Bool × ↥grid) → (a : Ω) → C((↑(HorizonTime (↑(H caseArg) : ℝ)) : Type), MindState (Fin N) n T Λ))
      (f :
        (caseArg : Bool × ↥grid) →
          (a : CoordinateIndex (Fin N) n T Λ) →
            (a : J) →
              ↥(MeasureTheory.Lp ℝ 2
                  (ItoFiltration.predMeasure (E caseArg).ground.filtration (E caseArg).ground.μ (E caseArg).horizon)))
      (clearance : (caseArg : Bool × ↥grid) → NNReal)
      (b Q : (caseArg : Bool × ↥grid) → (a : CoordinateIndex (Fin N) n T Λ) → ℝ)
      {L entering mode comparison epsilon : (caseArg : Bool × ↥grid) → ℝ} (hL : ∀ (caseArg : Bool × ↥grid), 0 ≤ L caseArg)
      (he : ∀ (caseArg : Bool × ↥grid), 0 ≤ entering caseArg) (hm : ∀ (caseArg : Bool × ↥grid), 0 ≤ mode caseArg)
      (hc : ∀ (caseArg : Bool × ↥grid), 0 ≤ comparison caseArg)
      (hQ : ∀ (caseArg : Bool × ↥grid) (c : CoordinateIndex (Fin N) n T Λ), 0 ≤ Q caseArg c)
      (hb : ∀ (caseArg : Bool × ↥grid) (c : CoordinateIndex (Fin N) n T Λ), 0 ≤ b caseArg c)
      (hpos : ∀ (caseArg : Bool × ↥grid) (c : CoordinateIndex (Fin N) n T Λ) (_a : Q caseArg c ≠ 0), 0 < b caseArg c)
      (cap : (caseArg : Bool × ↥grid) → Set Ω) (hcapm : ∀ (caseArg : Bool × ↥grid), MeasurableSet (cap caseArg))
      (hcap : ∀ (caseArg : Bool × ↥grid), 1 - epsilon caseArg ≤ (E caseArg).ground.μ.real (cap caseArg))
      (budget :
        ∀ (caseArg : Bool × ↥grid) (z : Ω) (_a : z ∈ cap caseArg) (c : CoordinateIndex (Fin N) n T Λ),
          Transactions.comparisonBracket (E caseArg) (Transactions.coordinateRead c) (f caseArg c)
              (Transactions.comparisonExit (E caseArg) (y caseArg) (clearance caseArg)) (H caseArg) z ≤
            ENNReal.ofReal (Q caseArg c))
      (href :
        ∀ (caseArg : Bool × ↥grid) (z : Ω) (_a : z ∈ cap caseArg),
          reflectedForcing (NNReal.coe_nonneg (H caseArg)) mindFloor (g caseArg z) (hg caseArg z)
              ((y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) 0) (v caseArg z) =
            Transactions.referenceRestriction (H caseArg) (y caseArg z))
      (hrefdriver :
        ∀ (caseArg : Bool × ↥grid) (z : Ω) (_a : z ∈ cap caseArg) (t : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type))
          (c : CoordinateIndex (Fin N) n T Λ),
          (v caseArg z : (a : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type)) → MindState (Fin N) n T Λ) t c =
            ItoFiltration.itoVecCont (E caseArg).ground.brownian (E caseArg).horizon (f caseArg c)
                ⟨(↑t : ℝ), t.property.left⟩ z +
              (defect caseArg z : (a : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type)) → MindState (Fin N) n T Λ) t c)
      (hdefect :
        ∀ (caseArg : Bool × ↥grid) (z : Ω) (_a : z ∈ cap caseArg) (t : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type)),
          ‖(defect caseArg z : (a : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type)) → MindState (Fin N) n T Λ) t‖ ≤
            comparison caseArg)
      (hstart :
        ∀ (caseArg : Bool × ↥grid) (z : Ω) (_a : z ∈ cap caseArg),
          ‖(↑((E caseArg).supportHistory z).start : MindState (Fin N) n T Λ) -
                (y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) 0‖ ≤
            entering caseArg)
      (hmodes :
        ∀ (caseArg : Bool × ↥grid) (z : Ω) (_a : z ∈ cap caseArg),
          IntervalIntegrable
            (fun (s : ℝ) =>
              ‖assembledDrift ((E caseArg).supportHistory z).data
                    ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledInput s)
                    ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledMode s)
                    ((ContinuousMap.IccExtend (NNReal.coe_nonneg (H caseArg))
                          (Transactions.referenceRestriction (H caseArg) (y caseArg z)) :
                        (a : ℝ) → MindState (Fin N) n T Λ)
                      s) -
                  g caseArg z s‖)
            MeasureTheory.volume 0 (↑(H caseArg) : ℝ))
      (hmode :
        ∀ (caseArg : Bool × ↥grid) (z : Ω) (_a : z ∈ cap caseArg) (t : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type)),
          ∫ (s : ℝ) in 0..(↑t : ℝ),
              ‖assembledDrift ((E caseArg).supportHistory z).data
                    ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledInput s)
                    ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledMode s)
                    ((ContinuousMap.IccExtend (NNReal.coe_nonneg (H caseArg))
                          (Transactions.referenceRestriction (H caseArg) (y caseArg z)) :
                        (a : ℝ) → MindState (Fin N) n T Λ)
                      s) -
                  g caseArg z s‖ ≤
            mode caseArg)
      (hlip :
        ∀ (caseArg : Bool × ↥grid) (z : Ω) (_a : z ∈ cap caseArg) (t : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type))
          (x : MindState (Fin N) n T Λ) (_a : PhysicalMindState x)
          (_a :
            ‖x -
                  (Transactions.referenceRestriction (H caseArg) (y caseArg z) :
                      (a : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type)) → MindState (Fin N) n T Λ)
                    t‖ ≤
              (↑(clearance caseArg) : ℝ)),
          ‖assembledDrift ((E caseArg).supportHistory z).data
                  ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledInput (↑t : ℝ))
                  ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledMode (↑t : ℝ)) x -
                assembledDrift ((E caseArg).supportHistory z).data
                  ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledInput (↑t : ℝ))
                  ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledMode (↑t : ℝ))
                  ((Transactions.referenceRestriction (H caseArg) (y caseArg z) :
                      (a : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type)) → MindState (Fin N) n T Λ)
                    t)‖ ≤
            L caseArg *
              ‖x -
                  (Transactions.referenceRestriction (H caseArg) (y caseArg z) :
                      (a : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type)) → MindState (Fin N) n T Λ)
                    t‖)
      (hclose :
        ∀ (caseArg : Bool × ↥grid),
          Transactions.transactionError (↑(H caseArg) : ℝ) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode caseArg)
              (comparison caseArg) <
            (↑(clearance caseArg) : ℝ))
      (hyphys :
        ∀ (caseArg : Bool × ↥grid) (z : Ω) (t : NNReal),
          PhysicalMindState ((y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t))
      (c : (caseArg : Bool × ↥grid) → Bool) (query : (caseArg : Bool × ↥grid) → ℕ)
      (guardMod scoreMod : (caseArg : Bool × ↥grid) → (a : Fin N) → ℝ)
      (hgm : ∀ (caseArg : Bool × ↥grid) (j : Fin N), 0 ≤ guardMod caseArg j)
      (hsm : ∀ (caseArg : Bool × ↥grid) (j : Fin N), 0 ≤ scoreMod caseArg j)
      (guardLip :
        ∀ (caseArg : Bool × ↥grid) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 (↑(H caseArg) : ℝ))
          (x : PhysicalState N n T Λ)
          (_a :
            ‖(↑x : MindState (Fin N) n T Λ) - (y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal‖ ≤
              (↑(clearance caseArg) : ℝ))
          (j : Fin N),
          |(((E caseArg).supportHistory z).reads.guards (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ) x j -
                (((E caseArg).supportHistory z).reads.guards (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                  ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
            guardMod caseArg j *
              ‖(↑x : MindState (Fin N) n T Λ) - (y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal‖)
      (scoreLip :
        ∀ (caseArg : Bool × ↥grid) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 (↑(H caseArg) : ℝ))
          (x : PhysicalState N n T Λ)
          (_a :
            ‖(↑x : MindState (Fin N) n T Λ) - (y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal‖ ≤
              (↑(clearance caseArg) : ℝ))
          (j : Fin N),
          |(((E caseArg).supportHistory z).reads.scores (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ) x j -
                (((E caseArg).supportHistory z).reads.scores (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                  ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
            scoreMod caseArg j *
              ‖(↑x : MindState (Fin N) n T Λ) - (y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal‖)
      (lo hi : (caseArg : Bool × ↥grid) → (a : Ω) → (a : ℕ) → ℝ)
      (winner : (caseArg : Bool × ↥grid) → (a : Ω) → (a : ℕ) → Fin N)
      (htimes :
        ∀ (caseArg : Bool × ↥grid) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k < query caseArg),
          0 ≤ lo caseArg z k ∧ lo caseArg z k ≤ hi caseArg z k ∧ hi caseArg z k ≤ (↑(H caseArg) : ℝ))
      (hreleases :
        ∀ (caseArg : Bool × ↥grid) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k < query caseArg),
          Transactions.windowRelease (hi caseArg z) (((E caseArg).supportHistory z).pause (c caseArg)) k ≤ hi caseArg z k)
      (before :
        ∀ (caseArg : Bool × ↥grid) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k < query caseArg) (t : ℝ)
          (_a :
            t ∈
              Set.Ico (Transactions.windowRelease (lo caseArg z) (((E caseArg).supportHistory z).pause (c caseArg)) k)
                (lo caseArg z k))
          (j : Fin N),
          (((E caseArg).supportHistory z).reads.guards (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j +
              guardMod caseArg j *
                Transactions.transactionError (↑(H caseArg) : ℝ) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode caseArg)
                  (comparison caseArg) <
            0)
      (qualifies :
        ∀ (caseArg : Bool × ↥grid) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k < query caseArg),
          guardMod caseArg (winner caseArg z k) *
              Transactions.transactionError (↑(H caseArg) : ℝ) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode caseArg)
                (comparison caseArg) ≤
            (((E caseArg).supportHistory z).reads.guards (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
              ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) (hi caseArg z k).toNNReal,
                hyphys caseArg z (hi caseArg z k).toNNReal⟩
              (winner caseArg z k))
      (dominates :
        ∀ (caseArg : Bool × ↥grid) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k < query caseArg) (t : ℝ)
          (_a : t ∈ Set.Icc (lo caseArg z k) (hi caseArg z k)) (j : Fin N) (_a : j ≠ winner caseArg z k),
          guardMod caseArg (winner caseArg z k) *
                Transactions.transactionError (↑(H caseArg) : ℝ) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode caseArg)
                  (comparison caseArg) ≤
              (((E caseArg).supportHistory z).reads.guards (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal, hyphys caseArg z t.toNNReal⟩
                (winner caseArg z k) ∧
            (((E caseArg).supportHistory z).reads.scores (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                  ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j +
                scoreMod caseArg j *
                  Transactions.transactionError (↑(H caseArg) : ℝ) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode caseArg)
                    (comparison caseArg) <
              (((E caseArg).supportHistory z).reads.scores (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                  ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal, hyphys caseArg z t.toNNReal⟩
                  (winner caseArg z k) -
                scoreMod caseArg (winner caseArg z k) *
                  Transactions.transactionError (↑(H caseArg) : ℝ) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode caseArg)
                    (comparison caseArg))
      (release : (caseArg : Bool × ↥grid) → (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type))
      (good money : (caseArg : Bool × ↥grid) → Fin N) (hne : ∀ (caseArg : Bool × ↥grid), good caseArg ≠ money caseArg)
      (initial : ∀ (caseArg : Bool × ↥grid) (_a : query caseArg = 0), ((release caseArg : ℝ) : ℝ) = 0)
      (after :
        ∀ (caseArg : Bool × ↥grid) (z : Ω) (_a : z ∈ cap caseArg) (_a : query caseArg ≠ 0),
          lo caseArg z (query caseArg - 1) = hi caseArg z (query caseArg - 1) ∧
            hi caseArg z (query caseArg - 1) + ((E caseArg).supportHistory z).pause (c caseArg) = ((release caseArg : ℝ) : ℝ))
      (qGuard :
        ∀ (caseArg : Bool × ↥grid) (z : Ω) (_a : z ∈ cap caseArg),
          guardMod caseArg (good caseArg) *
                Transactions.transactionError (↑(H caseArg) : ℝ) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode caseArg)
                  (comparison caseArg) ≤
              (((E caseArg).supportHistory z).reads.guards (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ)
                    ⟨((release caseArg : ℝ) : ℝ), (release caseArg).property.left⟩,
                  hyphys caseArg z ⟨((release caseArg : ℝ) : ℝ), (release caseArg).property.left⟩⟩
                (good caseArg) ∧
            guardMod caseArg (money caseArg) *
                Transactions.transactionError (↑(H caseArg) : ℝ) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode caseArg)
                  (comparison caseArg) ≤
              (((E caseArg).supportHistory z).reads.guards (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ)
                    ⟨((release caseArg : ℝ) : ℝ), (release caseArg).property.left⟩,
                  hyphys caseArg z ⟨((release caseArg : ℝ) : ℝ), (release caseArg).property.left⟩⟩
                (money caseArg))
      (qOthers :
        ∀ (caseArg : Bool × ↥grid) (z : Ω) (_a : z ∈ cap caseArg) (j : Fin N) (_a : j ≠ good caseArg) (_a : j ≠ money caseArg),
          (((E caseArg).supportHistory z).reads.guards (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ)
                    ⟨((release caseArg : ℝ) : ℝ), (release caseArg).property.left⟩,
                  hyphys caseArg z ⟨((release caseArg : ℝ) : ℝ), (release caseArg).property.left⟩⟩
                j +
              guardMod caseArg j *
                Transactions.transactionError (↑(H caseArg) : ℝ) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode caseArg)
                  (comparison caseArg) <
            0)
      (fdet :
        (caseArg : Bool × ↥grid) →
          (a : J) → ↥(MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioc 0 ((release caseArg : ℝ) : ℝ)))))
      (mean : (caseArg : Bool × ↥grid) → ℝ) (hvariance : ∀ (caseArg : Bool × ↥grid), 0 < ∑ j : J, ‖fdet caseArg j‖ ^ 2)
      (read_at_release :
        ∀ (caseArg : Bool × ↥grid) (z : Ω) (_a : z ∈ cap caseArg),
          (((E caseArg).supportHistory z).reads.scores (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ)
                    ⟨((release caseArg : ℝ) : ℝ), (release caseArg).property.left⟩,
                  hyphys caseArg z ⟨((release caseArg : ℝ) : ℝ), (release caseArg).property.left⟩⟩
                (good caseArg) -
              (((E caseArg).supportHistory z).reads.scores (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ)
                    ⟨((release caseArg : ℝ) : ℝ), (release caseArg).property.left⟩,
                  hyphys caseArg z ⟨((release caseArg : ℝ) : ℝ), (release caseArg).property.left⟩⟩
                (money caseArg) =
            Transactions.deterministicReference (E caseArg) ⟨((release caseArg : ℝ) : ℝ), (release caseArg).property.left⟩
              (mean caseArg) (fdet caseArg) z)
      (p0 slope : ℝ) (dx : (a : Bool) → ℝ) (ell : (a : T) → (a : Fin n) → ℝ)
      (forecast : (a : Bool) → (a : T) → (a : Fin n) → ℝ) (spread : (a : Bool) → ℝ) (hs : 0 < slope)
      (hv : ∀ (o : Bool), 0 < spread o) (hspread : ∀ (q : Bool × ↥grid), √(∑ j : J, ‖fdet q j‖ ^ 2) = spread q.1)
      (hmean :
        ∀ (q : Bool × ↥grid),
          mean q = dx q.1 + ∑ a : T, ∑ d : Fin n, ell a d * forecast q.1 a d - slope * ((↑q.2 : ℝ) - p0))
      (failure_half :
        ∀ (q : Bool × ↥grid),
          min 1 (epsilon q + ∑ j : CoordinateIndex (Fin N) n T Λ, Transactions.bracketPrice (b q j) (Q q j)) < 1 / 2) :
    have prob := fun (q : Bool × ↥grid) =>
        (E q).ground.μ.real {z : Ω | ((E q).supportRecord (H q) (c q) (query q) z).2 = Sum.inl (good q)};
      have error := fun (q : Bool × ↥grid) =>
        (scoreMod q (good q) + scoreMod q (money q)) *
          Transactions.transactionError (↑(H q) : ℝ) (L q) (entering q) ‖b q‖ (mode q) (comparison q);
      have failure := fun (q : Bool × ↥grid) =>
        min 1 (epsilon q + ∑ j : CoordinateIndex (Fin N) n T Λ, Transactions.bracketPrice (b q j) (Q q j));
      have intercept := fun (o : Bool) => dx o + ∑ a : T, ∑ d : Fin n, ell a d * forecast o a d;
      have cutoff := fun (o : Bool) => Transactions.affinePriceZero p0 (intercept o) slope;
      have radius := fun (q : Bool × ↥grid) =>
        (error q + spread q.1 * Transactions.normalQuantile (1 / 2 + failure q)) / slope;
      (∀ (q : Bool × ↥grid),
          max 0 (Transactions.normalCDF ((mean q - error q) / spread q.1) - failure q) ≤ prob q ∧
            prob q ≤ min 1 (Transactions.normalCDF ((mean q + error q) / spread q.1) + failure q)) ∧
        (∀ (o : Bool) (p : ↥grid) (_a : prob (o, p) = 1 / 2), |(↑p : ℝ) - cutoff o| ≤ radius (o, p)) ∧
          (∀ (owned nonowned : ↥grid) (reportedOwned reportedNonowned ownedWidth nonownedWidth : ℝ)
              (_a : prob (true, owned) = 1 / 2) (_a : prob (false, nonowned) = 1 / 2)
              (_a : |reportedOwned - (↑owned : ℝ)| ≤ ownedWidth) (_a : |reportedNonowned - (↑nonowned : ℝ)| ≤ nonownedWidth),
              |reportedOwned - reportedNonowned -
                    (dx true - dx false + ∑ a : T, ∑ d : Fin n, ell a d * (forecast true a d - forecast false a d)) /
                      slope| ≤
                radius (true, owned) + radius (false, nonowned) + ownedWidth + nonownedWidth) ∧
            ∀ (owned nonowned : ↥grid) (_a : prob (true, owned) = 1 / 2) (_a : prob (false, nonowned) = 1 / 2)
              (_a : radius (true, owned) + radius (false, nonowned) < cutoff true - cutoff false), nonowned < owned :=
  @MindFormal.Transactions.NativePriceBands Ω inst N n T Λ J inst_1 inst_2 inst_3 grid E H hH y hadapt g hg v defect f clearance b Q L entering mode comparison epsilon hL he hm hc hQ hb hpos cap hcapm hcap budget href hrefdriver hdefect hstart hmodes hmode hlip hclose hyphys c query guardMod scoreMod hgm hsm guardLip scoreLip lo hi winner htimes hreleases before qualifies dominates release good money hne initial after qGuard qOthers fdet mean hvariance read_at_release p0 slope dx ell forecast spread hs hv hspread hmean failure_half

set_option maxHeartbeats 2000000 in
-- Elaborating every control in the complete dependent family requires this budget.
/-- 17.11; ORDER L50. The same constructed matched affine cutoffs and represented-grid native
release tests give asking minus buying as the complete signed support/forecast change over the
common positive money slope. No cutoff or response chance is supplied. P (primitive data,
indices and instruments): `A`, `inst`, `N`, `K`, `price`, `p0`, `dx`, `ell`, `forecast`,
`slope`, `guard`, `score`, `r`, `H`, `search`, `good`, `money`. E (standing admission and the
entry's specified holds/domain controls): `hs`, `hr`, `hg`, `hm`, `others`, `affine`. U: none.
Proof: `MindFormal.Transactions.paired_matched_price`. Details: L50.md. -/
@[clause "17.11" 3]
theorem result_17_11_signed_price_gap
    {A : Type u_1} [inst : Fintype A] {N K : ℕ} (price : (a : Fin K) → ℝ) (p0 : ℝ) (dx : (a : Bool) → ℝ)
      (ell : (a : A) → ℝ) (forecast : (a : Bool) → (a : A) → ℝ) {slope : ℝ} (hs : 0 < slope)
      (guard score : (a : Bool) → (a : Fin K) → (a : ℝ) → (a : Fin N) → ℝ) (r H : (a : Bool) → (a : Fin K) → ℝ)
      (search : (o : Bool) → (k : Fin K) → NativeSearch (guard o k) (score o k) (r o k) (H o k)) (good money : Fin N)
      (hr : ∀ (o : Bool) (k : Fin K), r o k ≤ H o k) (hg : ∀ (o : Bool) (k : Fin K), 0 ≤ guard o k (r o k) good)
      (hm : ∀ (o : Bool) (k : Fin K), 0 ≤ guard o k (r o k) money)
      (others : ∀ (o : Bool) (k : Fin K) (j : Fin N) (_a : j ≠ good) (_a : j ≠ money), guard o k (r o k) j < 0)
      (affine :
        ∀ (o : Bool) (k : Fin K),
          score o k (r o k) good - score o k (r o k) money = dx o + ∑ a : A, ell a * forecast o a - slope * (price k - p0)) :
    have cutoff := fun (o : Bool) => Transactions.affinePriceZero p0 (dx o + ∑ a : A, ell a * forecast o a) slope;
      (∀ (o : Bool) (p : ℝ), dx o + ∑ a : A, ell a * forecast o a - slope * (p - p0) = 0 ↔ p = cutoff o) ∧
        (∀ (o : Bool) (k : Fin K),
            (search o k).event = some (r o k, good) ↔ price k < cutoff o ∨ price k = cutoff o ∧ good ≤ money) ∧
          cutoff true - cutoff false = (dx true - dx false + ∑ a : A, ell a * (forecast true a - forecast false a)) / slope :=
  @MindFormal.Transactions.paired_matched_price A inst N K price p0 dx ell forecast slope hs guard score r H search good money hr hg hm others affine

set_option maxHeartbeats 2000000 in
-- Elaborating every control in the complete dependent family requires this budget.
/-- 17.11; ORDER L50. The paired qualified-release Gaussian comparison derives its native
probabilities from deterministic Brownian loadings. On the finite represented price grid,
half-probability occurs exactly at the constructed affine zero. The complete signed sum gives
the gap, cancellation and either sign. These are the entry's Gaussian comparison medians;
actual moving histories use the separately tagged native bands. P (primitive data, indices and
instruments): `Ω`, `J`, `A`, `inst`, `inst_1`, `inst_2`, `mu`, `filtration`, `B`, `H`, `f`,
`p0`, `dx`, `ell`, `forecast`, `slope`, `K`, `price`, `N`, `good`, `money`, `guard`, `score`,
`r`, `deadline`, `search`. E (standing admission and the entry's specified holds/domain
controls): `inst_3`, `hB`, `hv`, `hs`, `hr`, `hg`, `hm`, `others`, `calibrated`. U: none.
Proof: `MindFormal.Transactions.paired_gaussian_medians`. Details: L50.md. -/
@[clause "17.11" 4]
theorem result_17_11_median_cancellation
    {Ω : Type u_1} {J : Type u_2} {A : Type u_3} [inst : MeasurableSpace Ω] [inst_1 : Fintype J] [inst_2 : Fintype A]
      {mu : MeasureTheory.Measure Ω} [inst_3 : MeasureTheory.IsProbabilityMeasure mu]
      {filtration : MeasureTheory.Filtration NNReal inferInstance} {B : (a : J) → (a : NNReal) → (a : Ω) → ℝ}
      (hB : BrownianFiltration mu filtration B) (H : NNReal)
      (f : (a : Bool) → (a : J) → ↥(MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioc 0 (↑H : ℝ)))))
      (hv : ∀ (o : Bool), 0 < ∑ j : J, ‖f o j‖ ^ 2) (p0 : ℝ) (dx : (a : Bool) → ℝ) (ell : (a : A) → ℝ)
      (forecast : (a : Bool) → (a : A) → ℝ) {slope : ℝ} (hs : 0 < slope) {K : ℕ} (price : (a : Fin K) → ℝ) {N : ℕ}
      (good money : Fin N) (guard score : (a : Bool) → (a : Fin K) → (a : Ω) → (a : ℝ) → (a : Fin N) → ℝ)
      (r deadline : (a : Bool) → (a : Fin K) → ℝ)
      (search : (o : Bool) → (p : Fin K) → (z : Ω) → NativeSearch (guard o p z) (score o p z) (r o p) (deadline o p))
      (hr : ∀ (o : Bool) (p : Fin K), r o p ≤ deadline o p)
      (hg : ∀ (o : Bool) (p : Fin K) (z : Ω), 0 ≤ guard o p z (r o p) good)
      (hm : ∀ (o : Bool) (p : Fin K) (z : Ω), 0 ≤ guard o p z (r o p) money)
      (others : ∀ (o : Bool) (p : Fin K) (z : Ω) (j : Fin N) (_a : j ≠ good) (_a : j ≠ money), guard o p z (r o p) j < 0)
      (calibrated :
        ∀ (o : Bool) (p : Fin K) (z : Ω),
          score o p z (r o p) good - score o p z (r o p) money =
            dx o + ∑ a : A, ell a * forecast o a - slope * (price p - p0) +
              (↑(↑(ItoFiltration.itoVec hB H fun (j : J) =>
                          (ItoFiltration.deterministicLp H :
                              (a : ↥(MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioc 0 (↑H : ℝ))))) →
                                ↥(MeasureTheory.Lp ℝ 2 (ItoFiltration.predMeasure filtration mu H)))
                            (f o j)) :
                      Ω →ₘ[mu] ℝ) :
                  (a : Ω) → ℝ)
                z) :
    have cutoff := fun (o : Bool) => Transactions.affinePriceZero p0 (dx o + ∑ a : A, ell a * forecast o a) slope;
      have signed := dx true - dx false + ∑ a : A, ell a * (forecast true a - forecast false a);
      (∀ (o : Bool) (p : Fin K), mu.real {z : Ω | (search o p z).event = some (r o p, good)} = 1 / 2 ↔ price p = cutoff o) ∧
        cutoff true - cutoff false = signed / slope ∧
          (cutoff true - cutoff false = 0 ↔ signed = 0) ∧
            (0 < cutoff true - cutoff false ↔ 0 < signed) ∧ (cutoff true - cutoff false < 0 ↔ signed < 0) :=
  @MindFormal.Transactions.paired_gaussian_medians Ω J A inst inst_1 inst_2 mu inst_3 filtration B hB H f hv p0 dx ell forecast slope hs K price N good money guard score r deadline search hr hg hm others calibrated

set_option maxHeartbeats 2000000 in
-- Elaborating every control in the complete dependent family requires this budget.
/-- 17.12; ORDER L50. IX2.3 in the expressly held Gaussian two-price comparison: the law and both
native counteroffers are derived from the Brownian loading and calibrated reference scores;
uniform common-continuation qualification derives actual assent to either quote. The
implemented two-price random price has the displayed mean, and the difference equals spacing
times the two derived Gaussian probabilities. No acceptance chance or mean settlement is
assumed. P (primitive data, indices and instruments): `Ω`, `J`, `inst`, `inst_1`, `mu`,
`filtration`, `B`, `H`, `f`, `m`, `N`, `good`, `money`, `assent`, `low`, `high`, `guard`,
`score`, `r`, `deadline`, `search`, `ag`, `ascore`, `ar`, `ah`, `asearch`. E (standing
admission and the entry's specified holds/domain controls): `inst_2`, `hB`, `hv`, `hr`, `hg`,
`hm`, `others`, `calibrated`, `ahr`, `aq`, `ao`. U: none. Proof:
`MindFormal.Transactions.gaussian_settlement_difference`. Details: L50.md. -/
@[clause "17.12" 2]
theorem result_17_12_two_price_settlement
    {Ω : Type u_1} {J : Type u_2} [inst : MeasurableSpace Ω] [inst_1 : Fintype J] {mu : MeasureTheory.Measure Ω}
      [inst_2 : MeasureTheory.IsProbabilityMeasure mu] {filtration : MeasureTheory.Filtration NNReal inferInstance}
      {B : (a : J) → (a : NNReal) → (a : Ω) → ℝ} (hB : BrownianFiltration mu filtration B) (H : NNReal)
      (f : (a : Bool) → (a : J) → ↥(MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioc 0 (↑H : ℝ)))))
      (m : (a : Bool) → ℝ) (hv : ∀ (o : Bool), 0 < ∑ j : J, ‖f o j‖ ^ 2) {N : ℕ} (good money assent : Fin N) (low high : ℝ)
      (guard score : (a : Bool) → (a : Ω) → (a : ℝ) → (a : Fin N) → ℝ) (r deadline : (a : Bool) → ℝ)
      (search : (o : Bool) → (z : Ω) → NativeSearch (guard o z) (score o z) (r o) (deadline o))
      (hr : ∀ (o : Bool), r o ≤ deadline o) (hg : ∀ (o : Bool) (z : Ω), 0 ≤ guard o z (r o) good)
      (hm : ∀ (o : Bool) (z : Ω), 0 ≤ guard o z (r o) money)
      (others : ∀ (o : Bool) (z : Ω) (j : Fin N) (_a : j ≠ good) (_a : j ≠ money), guard o z (r o) j < 0)
      (calibrated :
        ∀ (o : Bool) (z : Ω),
          score o z (r o) good - score o z (r o) money =
            m o +
              (↑(↑(ItoFiltration.itoVec hB H fun (j : J) =>
                          (ItoFiltration.deterministicLp H :
                              (a : ↥(MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioc 0 (↑H : ℝ))))) →
                                ↥(MeasureTheory.Lp ℝ 2 (ItoFiltration.predMeasure filtration mu H)))
                            (f o j)) :
                      Ω →ₘ[mu] ℝ) :
                  (a : Ω) → ℝ)
                z)
      (ag ascore : (a a : Bool) → (a : Ω) → (a : ℝ) → (a : Fin N) → ℝ) (ar ah : (a a : Bool) → ℝ)
      (asearch : (o quote : Bool) → (z : Ω) → NativeSearch (ag o quote z) (ascore o quote z) (ar o quote) (ah o quote))
      (ahr : ∀ (o quote : Bool), ar o quote ≤ ah o quote)
      (aq : ∀ (o quote : Bool) (z : Ω), 0 ≤ ag o quote z (ar o quote) assent)
      (ao : ∀ (o quote : Bool) (z : Ω) (j : Fin N) (_a : j ≠ assent), ag o quote z (ar o quote) j < 0) :
    have chance := fun (o : Bool) => mu.real {z : Ω | (search o z).event = some (r o, good)};
      have meanPrice := fun (o : Bool) => low * (1 - chance o) + high * chance o;
      (∀ (o : Bool) (z : Ω), (search o z).event = some (r o, good) ∨ (search o z).event = some (r o, money)) ∧
        (∀ (o quote : Bool) (z : Ω), (asearch o quote z).event = some (ar o quote, assent)) ∧
          (∀ (o : Bool), chance o = Transactions.normalCDF (m o / √(∑ j : J, ‖f o j‖ ^ 2))) ∧
            (∀ (o : Bool), ∫ (z : Ω), if (search o z).event = some (r o, good) then high else low ∂mu = meanPrice o) ∧
              (∀ (o : Bool), meanPrice o = low + (high - low) * Transactions.normalCDF (m o / √(∑ j : J, ‖f o j‖ ^ 2))) ∧
                meanPrice true - meanPrice false =
                  (high - low) *
                    (Transactions.normalCDF (m true / √(∑ j : J, ‖f true j‖ ^ 2)) -
                      Transactions.normalCDF (m false / √(∑ j : J, ‖f false j‖ ^ 2))) :=
  @MindFormal.Transactions.gaussian_settlement_difference Ω J inst inst_1 mu inst_2 filtration B hB H f m hv N good money assent low high guard score r deadline search hr hg hm others calibrated ag ascore ar ah asearch ahr aq ao

set_option maxHeartbeats 2000000 in
-- Elaborating every control in the complete dependent family requires this budget.
/-- 17.12; ORDER L50. IX2.2's held-pattern forecast term is the allocation-mean formula evaluated
at the high-minus-low output weights and added to the structural reference. It retains the
full projection shortfall and each eta/tau. The explicit structural gain/row and full-pool
query calculations are tagged at 17.7.6. P (primitive data, indices and instruments): `N`,
`A`, `inst`, `F`, `ell`, `v0`, `eta`, `tau`, `delivery`, `h`. E (standing admission and the
entry's specified holds/domain controls): none. U: none. Proof:
`MindFormal.Transactions.allocation_mean_formula`. Details: L50.md. -/
@[clause "17.12" 2]
theorem result_17_12_presentation_mean
    {N : ℕ} {A : Type u_1} [inst : Fintype A] (F : (a : Fin N) → ℝ) (ell v0 : (a : A) → (a : Fin N) → ℝ)
      (eta tau delivery : (a : A) → ℝ) (h : ℝ) :
    Transactions.allocationMean F ell v0 eta tau delivery h =
        ∑ a : A, ∑ i : Fin N, ell a i * v0 a i +
          ∑ a : A,
            ((∑ i : Fin N, ell a i * F i) / ∑ i : Fin N, F i ^ 2) * (tau a * delivery a - ∑ i : Fin N, F i * v0 a i) *
              (1 - Real.exp (-((eta a * ∑ i : Fin N, F i ^ 2) / tau a) * h)) :=
  @MindFormal.Transactions.allocation_mean_formula N A inst F ell v0 eta tau delivery h

set_option maxHeartbeats 2000000 in
-- Elaborating every control in the complete dependent family requires this budget.
/-- 17.12; ORDER L50. On the two original experiments, preservation of the initial relevant-
history law and all subsequent conditional marked kernels, followed by a common measurable
causal implementation, gives identical full settlement laws after every finite number of
steps. The history instrument can retain the whole relevant past; no physical-state Markov
property, action independence or positive agreement chance is assumed. Disagreement remains in
the output law. P (primitive data, indices and instruments): `Ω`, `X`, `Y`, `T`, `Λ`, `J`,
`inst`, `inst_1`, `inst_4`, `N`, `n`, `inst_5`, `inst_6`, `inst_7`, `E`, `history`, `k`,
`settlement`. E (standing admission and the entry's specified holds/domain controls):
`inst_2`, `inst_3`, `hm`, `start`, `steps`, `hs`. U: none. Proof:
`MindFormal.Transactions.native_route_settlement_law`. Details: L50.md. -/
@[clause "17.12" 3]
theorem result_17_12_preserved_route
    {Ω : Type u_1} {X : Type u_2} {Y : Type u_3} {T : Type u_4} {Λ : Type u_5} {J : Type u_6} [inst : MeasurableSpace Ω]
      [inst_1 : MeasurableSpace X] [inst_2 : StandardBorelSpace X] [inst_3 : Nonempty X] [inst_4 : MeasurableSpace Y]
      {N n : ℕ} [inst_5 : Fintype T] [inst_6 : Fintype Λ] [inst_7 : Fintype J]
      (E : (a : Bool) → StateExperiment Ω N n T Λ J) (history : (a : Bool) → (a : ℕ) → (a : Ω) → X)
      (hm : ∀ (o : Bool) (k : ℕ), Measurable (history o k))
      (start :
        MeasureTheory.Measure.map (history false 0) (E false).ground.μ =
          MeasureTheory.Measure.map (history true 0) (E true).ground.μ)
      (steps :
        ∀ (k : ℕ),
          ∀ᵐ (x : X) ∂MeasureTheory.Measure.map (history false k) (E false).ground.μ,
            (encounterKernel (E false).ground.μ (history false k) (history false (k + 1)) :
                  (a : X) → MeasureTheory.Measure X)
                x =
              (encounterKernel (E true).ground.μ (history true k) (history true (k + 1)) :
                  (a : X) → MeasureTheory.Measure X)
                x)
      (k : ℕ) (settlement : (a : X) → Y) (hs : Measurable settlement) :
    MeasureTheory.Measure.map (settlement ∘ history false k) (E false).ground.μ =
        MeasureTheory.Measure.map (settlement ∘ history true k) (E true).ground.μ :=
  @MindFormal.Transactions.native_route_settlement_law Ω X Y T Λ J inst inst_1 inst_2 inst_3 inst_4 N n inst_5 inst_6 inst_7 E history hm start steps k settlement hs

set_option maxHeartbeats 2000000 in
-- Elaborating every control in the complete dependent family requires this budget.
/-- 17.12; ORDER L50. The source's two fixed reservations are 1/2 and 5/2; the two openings 1 and
2 lie strictly between them. The fully admitted rational data, responding gain, nonzero noise
blocks, identical value banks across openings and the actual signed affine score calibration
are proved. These are admitted preparations, not experiments built as worked runs. P
(primitive data, indices and instruments): . E (standing admission and the entry's specified
holds/domain controls): none. U: none. Proof:
`MindFormal.Transactions.fixed_trader_preparation`. Details: L50.md. -/
@[clause "17.12" 4]
theorem result_17_12_fixed_trader_preparations
     :
    InstanceAdmission Transactions.fixedTraderInstance ∧
      (Transactions.fixedTraderInstance.gain 0 < Transactions.fixedTraderInstance.gain fun (_x : Unit) (_x_1 : Fin 2) => 1) ∧
        (∀ (buyer quote : Bool) (i : Fin 3) (b : Fin 2) (a : Unit),
            mindValue (↑(Transactions.fixedTraderState buyer quote) : MindState (Fin 3) 2 Unit Unit) i b a =
              mindValue (↑(Transactions.fixedTraderState buyer false) : MindState (Fin 3) 2 Unit Unit) i b a) ∧
          (∀ (quote : Bool),
              Transactions.fixedReservation false < Transactions.fixedOpening quote ∧
                Transactions.fixedOpening quote < Transactions.fixedReservation true) ∧
            ∀ (buyer quote : Bool),
              (Transactions.fixedTraderInstance.reads.output : (a : NativeReadState 2 Unit) → ℝ)
                    ((physicalReadState 0 : (a : PhysicalState 3 2 Unit Unit) → NativeReadState 2 Unit)
                      (Transactions.fixedTraderState buyer quote)) -
                  (Transactions.fixedTraderInstance.reads.output : (a : NativeReadState 2 Unit) → ℝ)
                    ((physicalReadState (Transactions.offeredMoney quote) :
                        (a : PhysicalState 3 2 Unit Unit) → NativeReadState 2 Unit)
                      (Transactions.fixedTraderState buyer quote)) =
                Transactions.fixedReservation buyer - Transactions.fixedOpening quote :=
  @MindFormal.Transactions.fixed_trader_preparation 

set_option maxHeartbeats 2000000 in
-- Elaborating every control in the complete dependent family requires this budget.
/-- 17.12; ORDER L50. For every original experiment on each of the admitted fixed-trader
preparations, the native rule takes the immediate qualified assent. The common implementation
returns the opening, so the settlements 1 and 2 differ while both reservations and value banks
stay fixed. The property follows from the preparation's shape, with no particular run or
certificate constructed. P (primitive data, indices and instruments): `Ω`, `inst`, `E`, `H`. E
(standing admission and the entry's specified holds/domain controls): `hmind`, `hstart`. U:
none. Proof: `MindFormal.Transactions.fixed_reservation_native_pair`. Details: L50.md. -/
@[clause "17.12" 4]
theorem result_17_12_fixed_trader_native
    {Ω : Type u_1} [inst : MeasurableSpace Ω] (E : (a a : Bool) → StateExperiment Ω 3 2 Unit Unit Unit)
      (hmind : ∀ (buyer quote : Bool), (E buyer quote).mind = Transactions.fixedTraderInstance)
      (hstart : ∀ (buyer quote : Bool) (z : Ω), (E buyer quote).start.state z = Transactions.fixedTraderState buyer quote)
      (H : NNReal) :
    (∀ (buyer quote : Bool) (z : Ω),
          (E buyer quote).supportRecord H false 0 z =
            (0, Sum.inl (if buyer = true then 0 else Transactions.offeredMoney quote))) ∧
        (∀ (quote : Bool) (z : Ω),
            (if
                  (E true quote).supportRecord H false 0 z = (0, Sum.inl 0) ∧
                    (E false quote).supportRecord H false 0 z = (0, Sum.inl (Transactions.offeredMoney quote)) then
                Transactions.fixedOpening quote
              else 0) =
              Transactions.fixedOpening quote) ∧
          Transactions.fixedOpening false < Transactions.fixedOpening true :=
  @MindFormal.Transactions.fixed_reservation_native_pair Ω inst E hmind hstart H

set_option maxHeartbeats 2000000 in
-- Elaborating every control in the complete dependent family requires this budget.
/-- 17.14; ORDER L50. Four complete experience/endowment/query histories retain their separate
durations, entering banks, original III innovations and every moving part. The complete
ownership sums and the exact changed-money-slope ratio are derived. Verified full-state/window
controls derive all four native error bills; a reference asymmetry decrease clearing their sum
implies actual attenuation. No experience count alone supplies the write or calibration
conditions. P (primitive data, indices and instruments): `Ω`, `inst`, `N`, `n`, `T`, `Λ`, `J`,
`inst_1`, `inst_2`, `inst_3`, `E`, `H`, `y`, `g`, `v`, `defect`, `f`, `clearance`, `b`, `Q`,
`L`, `entering`, `mode`, `comparison`, `epsilon`, `cap`, `c`, `K`, `guardMod`, `scoreMod`,
`lo`, `hi`, `winner`, `ell`, `target`, `alternative`, `slope`. E (standing admission and the
entry's specified holds/domain controls): `hH`, `hadapt`, `hg`, `hL`, `he`, `hm`, `hc`, `hQ`,
`hb`, `hpos`, `hcapm`, `hcap`, `budget`, `href`, `hrefdriver`, `hdefect`, `hstart`, `hmodes`,
`hmode`, `hlip`, `hclose`, `hyphys`, `hgm`, `hsm`, `guardLip`, `scoreLip`, `htimes`,
`hreleases`, `before`, `qualifies`, `dominates`, `hslope`. U: none. Proof:
`MindFormal.Transactions.experience_full_native_writes`. Details: L50.md. -/
theorem result_17_14_experience_native
    {Ω : Type u_1} [inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2} {Λ : Type u_3} {J : Type u_4} [inst_1 : Fintype T]
      [inst_2 : Fintype Λ] [inst_3 : Fintype J] (E : (caseArg : Bool × Bool) → StateExperiment Ω N n T Λ J)
      {H : (caseArg : Bool × Bool) → NNReal} (hH : ∀ (caseArg : Bool × Bool), H caseArg ≤ (E caseArg).horizon)
      (y : (caseArg : Bool × Bool) → (a : Ω) → C(NNReal, MindState (Fin N) n T Λ))
      (hadapt :
        ∀ (caseArg : Bool × Bool),
          MeasureTheory.StronglyAdapted (E caseArg).ground.filtration fun (t : NNReal) (z : Ω) =>
            (y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t)
      (g : (caseArg : Bool × Bool) → (a : Ω) → (a : ℝ) → MindState (Fin N) n T Λ)
      (hg : ∀ (caseArg : Bool × Bool) (z : Ω), IntervalIntegrable (g caseArg z) MeasureTheory.volume 0 (↑(H caseArg) : ℝ))
      (v defect :
        (caseArg : Bool × Bool) → (a : Ω) → C((↑(HorizonTime (↑(H caseArg) : ℝ)) : Type), MindState (Fin N) n T Λ))
      (f :
        (caseArg : Bool × Bool) →
          (a : CoordinateIndex (Fin N) n T Λ) →
            (a : J) →
              ↥(MeasureTheory.Lp ℝ 2
                  (ItoFiltration.predMeasure (E caseArg).ground.filtration (E caseArg).ground.μ (E caseArg).horizon)))
      (clearance : (caseArg : Bool × Bool) → NNReal)
      (b Q : (caseArg : Bool × Bool) → (a : CoordinateIndex (Fin N) n T Λ) → ℝ)
      {L entering mode comparison epsilon : (caseArg : Bool × Bool) → ℝ} (hL : ∀ (caseArg : Bool × Bool), 0 ≤ L caseArg)
      (he : ∀ (caseArg : Bool × Bool), 0 ≤ entering caseArg) (hm : ∀ (caseArg : Bool × Bool), 0 ≤ mode caseArg)
      (hc : ∀ (caseArg : Bool × Bool), 0 ≤ comparison caseArg)
      (hQ : ∀ (caseArg : Bool × Bool) (c : CoordinateIndex (Fin N) n T Λ), 0 ≤ Q caseArg c)
      (hb : ∀ (caseArg : Bool × Bool) (c : CoordinateIndex (Fin N) n T Λ), 0 ≤ b caseArg c)
      (hpos : ∀ (caseArg : Bool × Bool) (c : CoordinateIndex (Fin N) n T Λ) (_a : Q caseArg c ≠ 0), 0 < b caseArg c)
      (cap : (caseArg : Bool × Bool) → Set Ω) (hcapm : ∀ (caseArg : Bool × Bool), MeasurableSet (cap caseArg))
      (hcap : ∀ (caseArg : Bool × Bool), 1 - epsilon caseArg ≤ (E caseArg).ground.μ.real (cap caseArg))
      (budget :
        ∀ (caseArg : Bool × Bool) (z : Ω) (_a : z ∈ cap caseArg) (c : CoordinateIndex (Fin N) n T Λ),
          Transactions.comparisonBracket (E caseArg) (Transactions.coordinateRead c) (f caseArg c)
              (Transactions.comparisonExit (E caseArg) (y caseArg) (clearance caseArg)) (H caseArg) z ≤
            ENNReal.ofReal (Q caseArg c))
      (href :
        ∀ (caseArg : Bool × Bool) (z : Ω) (_a : z ∈ cap caseArg),
          reflectedForcing (NNReal.coe_nonneg (H caseArg)) mindFloor (g caseArg z) (hg caseArg z)
              ((y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) 0) (v caseArg z) =
            Transactions.referenceRestriction (H caseArg) (y caseArg z))
      (hrefdriver :
        ∀ (caseArg : Bool × Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type))
          (c : CoordinateIndex (Fin N) n T Λ),
          (v caseArg z : (a : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type)) → MindState (Fin N) n T Λ) t c =
            ItoFiltration.itoVecCont (E caseArg).ground.brownian (E caseArg).horizon (f caseArg c)
                ⟨(↑t : ℝ), t.property.left⟩ z +
              (defect caseArg z : (a : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type)) → MindState (Fin N) n T Λ) t c)
      (hdefect :
        ∀ (caseArg : Bool × Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type)),
          ‖(defect caseArg z : (a : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type)) → MindState (Fin N) n T Λ) t‖ ≤
            comparison caseArg)
      (hstart :
        ∀ (caseArg : Bool × Bool) (z : Ω) (_a : z ∈ cap caseArg),
          ‖(↑((E caseArg).supportHistory z).start : MindState (Fin N) n T Λ) -
                (y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) 0‖ ≤
            entering caseArg)
      (hmodes :
        ∀ (caseArg : Bool × Bool) (z : Ω) (_a : z ∈ cap caseArg),
          IntervalIntegrable
            (fun (s : ℝ) =>
              ‖assembledDrift ((E caseArg).supportHistory z).data
                    ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledInput s)
                    ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledMode s)
                    ((ContinuousMap.IccExtend (NNReal.coe_nonneg (H caseArg))
                          (Transactions.referenceRestriction (H caseArg) (y caseArg z)) :
                        (a : ℝ) → MindState (Fin N) n T Λ)
                      s) -
                  g caseArg z s‖)
            MeasureTheory.volume 0 (↑(H caseArg) : ℝ))
      (hmode :
        ∀ (caseArg : Bool × Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type)),
          ∫ (s : ℝ) in 0..(↑t : ℝ),
              ‖assembledDrift ((E caseArg).supportHistory z).data
                    ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledInput s)
                    ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledMode s)
                    ((ContinuousMap.IccExtend (NNReal.coe_nonneg (H caseArg))
                          (Transactions.referenceRestriction (H caseArg) (y caseArg z)) :
                        (a : ℝ) → MindState (Fin N) n T Λ)
                      s) -
                  g caseArg z s‖ ≤
            mode caseArg)
      (hlip :
        ∀ (caseArg : Bool × Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type))
          (x : MindState (Fin N) n T Λ) (_a : PhysicalMindState x)
          (_a :
            ‖x -
                  (Transactions.referenceRestriction (H caseArg) (y caseArg z) :
                      (a : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type)) → MindState (Fin N) n T Λ)
                    t‖ ≤
              (↑(clearance caseArg) : ℝ)),
          ‖assembledDrift ((E caseArg).supportHistory z).data
                  ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledInput (↑t : ℝ))
                  ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledMode (↑t : ℝ)) x -
                assembledDrift ((E caseArg).supportHistory z).data
                  ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledInput (↑t : ℝ))
                  ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledMode (↑t : ℝ))
                  ((Transactions.referenceRestriction (H caseArg) (y caseArg z) :
                      (a : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type)) → MindState (Fin N) n T Λ)
                    t)‖ ≤
            L caseArg *
              ‖x -
                  (Transactions.referenceRestriction (H caseArg) (y caseArg z) :
                      (a : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type)) → MindState (Fin N) n T Λ)
                    t‖)
      (hclose :
        ∀ (caseArg : Bool × Bool),
          Transactions.transactionError (↑(H caseArg) : ℝ) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode caseArg)
              (comparison caseArg) <
            (↑(clearance caseArg) : ℝ))
      (hyphys :
        ∀ (caseArg : Bool × Bool) (z : Ω) (t : NNReal),
          PhysicalMindState ((y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t))
      (c : (caseArg : Bool × Bool) → Bool) (K : (caseArg : Bool × Bool) → ℕ)
      (guardMod scoreMod : (caseArg : Bool × Bool) → (a : Fin N) → ℝ)
      (hgm : ∀ (caseArg : Bool × Bool) (j : Fin N), 0 ≤ guardMod caseArg j)
      (hsm : ∀ (caseArg : Bool × Bool) (j : Fin N), 0 ≤ scoreMod caseArg j)
      (guardLip :
        ∀ (caseArg : Bool × Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 (↑(H caseArg) : ℝ))
          (x : PhysicalState N n T Λ)
          (_a :
            ‖(↑x : MindState (Fin N) n T Λ) - (y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal‖ ≤
              (↑(clearance caseArg) : ℝ))
          (j : Fin N),
          |(((E caseArg).supportHistory z).reads.guards (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ) x j -
                (((E caseArg).supportHistory z).reads.guards (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                  ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
            guardMod caseArg j *
              ‖(↑x : MindState (Fin N) n T Λ) - (y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal‖)
      (scoreLip :
        ∀ (caseArg : Bool × Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 (↑(H caseArg) : ℝ))
          (x : PhysicalState N n T Λ)
          (_a :
            ‖(↑x : MindState (Fin N) n T Λ) - (y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal‖ ≤
              (↑(clearance caseArg) : ℝ))
          (j : Fin N),
          |(((E caseArg).supportHistory z).reads.scores (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ) x j -
                (((E caseArg).supportHistory z).reads.scores (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                  ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
            scoreMod caseArg j *
              ‖(↑x : MindState (Fin N) n T Λ) - (y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal‖)
      (lo hi : (caseArg : Bool × Bool) → (a : Ω) → (a : ℕ) → ℝ)
      (winner : (caseArg : Bool × Bool) → (a : Ω) → (a : ℕ) → Fin N)
      (htimes :
        ∀ (caseArg : Bool × Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
          0 ≤ lo caseArg z k ∧ lo caseArg z k ≤ hi caseArg z k ∧ hi caseArg z k ≤ (↑(H caseArg) : ℝ))
      (hreleases :
        ∀ (caseArg : Bool × Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
          Transactions.windowRelease (hi caseArg z) (((E caseArg).supportHistory z).pause (c caseArg)) k ≤ hi caseArg z k)
      (before :
        ∀ (caseArg : Bool × Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg) (t : ℝ)
          (_a :
            t ∈
              Set.Ico (Transactions.windowRelease (lo caseArg z) (((E caseArg).supportHistory z).pause (c caseArg)) k)
                (lo caseArg z k))
          (j : Fin N),
          (((E caseArg).supportHistory z).reads.guards (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j +
              guardMod caseArg j *
                Transactions.transactionError (↑(H caseArg) : ℝ) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode caseArg)
                  (comparison caseArg) <
            0)
      (qualifies :
        ∀ (caseArg : Bool × Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
          guardMod caseArg (winner caseArg z k) *
              Transactions.transactionError (↑(H caseArg) : ℝ) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode caseArg)
                (comparison caseArg) ≤
            (((E caseArg).supportHistory z).reads.guards (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
              ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) (hi caseArg z k).toNNReal,
                hyphys caseArg z (hi caseArg z k).toNNReal⟩
              (winner caseArg z k))
      (dominates :
        ∀ (caseArg : Bool × Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg) (t : ℝ)
          (_a : t ∈ Set.Icc (lo caseArg z k) (hi caseArg z k)) (j : Fin N) (_a : j ≠ winner caseArg z k),
          guardMod caseArg (winner caseArg z k) *
                Transactions.transactionError (↑(H caseArg) : ℝ) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode caseArg)
                  (comparison caseArg) ≤
              (((E caseArg).supportHistory z).reads.guards (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal, hyphys caseArg z t.toNNReal⟩
                (winner caseArg z k) ∧
            (((E caseArg).supportHistory z).reads.scores (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                  ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j +
                scoreMod caseArg j *
                  Transactions.transactionError (↑(H caseArg) : ℝ) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode caseArg)
                    (comparison caseArg) <
              (((E caseArg).supportHistory z).reads.scores (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                  ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal, hyphys caseArg z t.toNNReal⟩
                  (winner caseArg z k) -
                scoreMod caseArg (winner caseArg z k) *
                  Transactions.transactionError (↑(H caseArg) : ℝ) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode caseArg)
                    (comparison caseArg))
      (ell : (a : T) → (a : Fin n) → ℝ) (target alternative : Fin N) (slope : (a : Bool) → ℝ)
      (hslope : ∀ (level : Bool), 0 < slope level) :
    have G := fun (q : Bool × Bool) (z : Ω) => (E q).supportHistory z;
      have score := fun (q : Bool × Bool) (z : Ω) =>
        Transactions.ownershipScore (G q z) ell target alternative (↑(H q) : ℝ);
      have sum := fun (level : Bool) (z : Ω) =>
        (G (level, true) z).x (↑(H (level, true)) : ℝ) target - (G (level, true) z).x (↑(H (level, true)) : ℝ) alternative -
              ((G (level, false) z).x (↑(H (level, false)) : ℝ) target -
                (G (level, false) z).x (↑(H (level, false)) : ℝ) alternative) +
            (Transactions.enteringContrast (G (level, true) z) ell target alternative -
              Transactions.enteringContrast (G (level, false) z) ell target alternative) +
          (Transactions.ownershipWrite (G (level, true) z) ell target alternative (↑(H (level, true)) : ℝ) -
            Transactions.ownershipWrite (G (level, false) z) ell target alternative (↑(H (level, false)) : ℝ));
      have prob := fun (q : Bool × Bool) =>
        (E q).ground.μ.real {z : Ω | ((E q).supportRecord (H q) (c q) (K q) z).2 = Sum.inl target};
      have ref := fun (q : Bool × Bool) => (E q).ground.μ.real {z : Ω | winner q z (K q) = target};
      have failure := fun (q : Bool × Bool) =>
        min 1 (epsilon q + ∑ j : CoordinateIndex (Fin N) n T Λ, Transactions.bracketPrice (b q j) (Q q j));
      (∀ (level : Bool) (z : Ω),
          score (level, true) z - score (level, false) z =
            sum level z +
              (Transactions.ownershipNoise (G (level, true) z) ell target alternative (↑(H (level, true)) : ℝ) -
                Transactions.ownershipNoise (G (level, false) z) ell target alternative (↑(H (level, false)) : ℝ))) ∧
        (∀ (z : Ω),
            sum true z / slope true - sum false z / slope false =
              (slope false * (sum true z - sum false z) - sum false z * (slope true - slope false)) /
                (slope false * slope true)) ∧
          (∀ (z : Ω) (_a : slope false * (sum true z - sum false z) - sum false z * (slope true - slope false) < 0),
              sum true z / slope true < sum false z / slope false) ∧
            (∀ (level : Bool),
                |prob (level, true) - prob (level, false) - (ref (level, true) - ref (level, false))| ≤
                  failure (level, true) + failure (level, false)) ∧
              ∀
                (_a :
                  failure (false, true) + failure (false, false) + failure (true, true) + failure (true, false) <
                    ref (false, true) - ref (false, false) - (ref (true, true) - ref (true, false))),
                prob (true, true) - prob (true, false) < prob (false, true) - prob (false, false) :=
  @MindFormal.Transactions.experience_full_native_writes Ω inst N n T Λ J inst_1 inst_2 inst_3 E H hH y hadapt g hg v defect f clearance b Q L entering mode comparison epsilon hL he hm hc hQ hb hpos cap hcapm hcap budget href hrefdriver hdefect hstart hmodes hmode hlip hclose hyphys c K guardMod scoreMod hgm hsm guardLip scoreLip lo hi winner htimes hreleases before qualifies dominates ell target alternative slope hslope

set_option maxHeartbeats 2000000 in
-- Elaborating every control in the complete dependent family requires this budget.
/-- 17.14; ORDER L50. IX4.2 computes each remaining forecast shortfall after repeated calibrated
exposure and then the NEW increment from a fresh possession exposure. Each kind and horizon
retains its own eta*S/tau factor. Identity response, fixed pattern/delivery and calibrated
exposures are the named comparison holds, not general claims about reported trade counts. P
(primitive data, indices and instruments): `N`, `n`, `T`, `Λ`, `J`, `inst`, `inst_1`,
`inst_2`, `I`, `a`, `prior`, `fresh`, `blank`, `F`, `b`, `good`, `K`, `t`, `h`. E (standing
admission and the entry's specified holds/domain controls): `A`, `hk`, `ht`, `hh`, `hCp`,
`hDp`, `hKp`, `hCf`, `hDf`, `hKf`, `hS`, `joined`, `hblank`, `matched`. U: none. Proof:
`MindFormal.Transactions.fresh_endowment_after_experience`. Details: L50.md. -/
theorem result_17_14_fresh_endowment
    {N n : ℕ} {T : Type u_1} {Λ : Type u_2} {J : Type u_3} [inst : Fintype T] [inst_1 : Fintype Λ] [inst_2 : Fintype J]
      {I : EquationInstance N n T Λ J} (A : InstanceAdmission I) {a : T} (prior fresh blank : ValueComparison I a)
      (hk : ∀ (z : (a : Fin n) → ℝ), I.response z = z) (F : (a : Fin N) → ℝ) (b : Fin n) (good : Fin N) {K t h : ℝ}
      (ht : 0 ≤ t) (hh : 0 ≤ h)
      (hCp : ∀ (w : ℝ) (_a_1 : w ∈ Set.Icc 0 t) (j : Fin N), I.presence (mindTrace (prior.path w) j) = F j)
      (hDp : ∀ (w : ℝ) (_a_1 : w ∈ Set.Icc 0 t) (j : Fin N), assembledPresenceRate I.drift (prior.path w) j = 0)
      (hKp : ∀ (w : ℝ) (_a_1 : w ∈ Set.Icc 0 t), I.drift.reward (prior.input w) b = K)
      (hCf : ∀ (w : ℝ) (_a_1 : w ∈ Set.Icc 0 h) (j : Fin N), I.presence (mindTrace (fresh.path w) j) = F j)
      (hDf : ∀ (w : ℝ) (_a_1 : w ∈ Set.Icc 0 h) (j : Fin N), assembledPresenceRate I.drift (fresh.path w) j = 0)
      (hKf : ∀ (w : ℝ) (_a_1 : w ∈ Set.Icc 0 h), I.drift.reward (fresh.input w) b = K) (hS : ∑ j : Fin N, F j ^ 2 ≠ 0)
      (joined : ∀ (j : Fin N), mindValue (fresh.path 0) j b a = mindValue (prior.path t) j b a)
      (hblank : ∀ (w : ℝ) (_a_1 : w ∈ Set.Icc 0 h) (j : Fin N), I.presence (mindTrace (blank.path w) j) = 0)
      (matched : ∀ (j : Fin N), mindValue (blank.path 0) j b a = mindValue (prior.path t) j b a) :
    I.τ a * K - prior.forecast F b t =
          (I.τ a * K - prior.forecast F b 0) * Real.exp (-((I.η b * ∑ j : Fin N, F j ^ 2) / I.τ a) * t) ∧
        mindValue (fresh.path h) good b a - mindValue (blank.path h) good b a =
          (F good / ∑ j : Fin N, F j ^ 2) * (I.τ a * K - prior.forecast F b 0) *
              Real.exp (-((I.η b * ∑ j : Fin N, F j ^ 2) / I.τ a) * t) *
            (1 - Real.exp (-((I.η b * ∑ j : Fin N, F j ^ 2) / I.τ a) * h)) :=
  @MindFormal.Transactions.fresh_endowment_after_experience N n T Λ J inst inst_1 inst_2 I A a prior fresh blank hk F b good K t h ht hh hCp hDp hKp hCf hDf hKf hS joined hblank matched

set_option maxHeartbeats 2000000 in
-- Elaborating every control in the complete dependent family requires this budget.
/-- 17.14; ORDER L50. IX4.3's exact finite-sum premium decrement keeps the separate amount and
rate of every value contribution. No sign is inferred when signed contributions oppose each
other; the subsequent theorem supplies the precise nonnegative-coefficient condition. P
(primitive data, indices and instruments): `A`, `inst`, `amount`, `rate`, `duration`, `count`.
E (standing admission and the entry's specified holds/domain controls): none. U: none. Proof:
`MindFormal.Transactions.remaining_premium_step`. Details: L50.md. -/
theorem result_17_14_premium_step
    {A : Type u_1} [inst : Fintype A] (amount rate : (a : A) → ℝ) (duration : ℝ) (count : ℕ) :
    Transactions.remainingPremium amount rate duration (count + 1) -
          Transactions.remainingPremium amount rate duration count =
        -∑ a : A, amount a * Real.exp (-rate a * (↑count : ℝ) * duration) * (1 - Real.exp (-rate a * duration)) :=
  @MindFormal.Transactions.remaining_premium_step A inst amount rate duration count

set_option maxHeartbeats 2000000 in
-- Elaborating every control in the complete dependent family requires this budget.
/-- 17.14; ORDER L50. Positive exposure duration and element rates, nonnegative read-oriented
contributions and at least one positive contribution imply a strictly smaller positive
remaining premium at the next calibrated exposure. This is a finite-exposure comparison and
makes no infinite-time noisy elimination claim. P (primitive data, indices and instruments):
`A`, `inst`, `amount`, `rate`, `duration`, `count`. E (standing admission and the entry's
specified holds/domain controls): `hd`, `ha`, `hr`, `hp`. U: none. Proof:
`MindFormal.Transactions.remaining_premium_shrinks`. Details: L50.md. -/
theorem result_17_14_premium_shrinks
    {A : Type u_1} [inst : Fintype A] (amount rate : (a : A) → ℝ) {duration : ℝ} (hd : 0 < duration)
      (ha : ∀ (a : A), 0 ≤ amount a) (hr : ∀ (a : A), 0 < rate a) (hp : ∃ (a : A), 0 < amount a) (count : ℕ) :
    0 ≤ Transactions.remainingPremium amount rate duration count ∧
        Transactions.remainingPremium amount rate duration (count + 1) <
          Transactions.remainingPremium amount rate duration count :=
  @MindFormal.Transactions.remaining_premium_shrinks A inst amount rate duration hd ha hr hp count

set_option maxHeartbeats 2000000 in
-- Elaborating every control in the complete dependent family requires this budget.
/-- 17.14; ORDER L50. IX4.4 on all four original experience/endowment experiments. Verified
complete-history controls derive the Gaussian comparison probabilities and all four exact
mismatch bills, rather than supplying native chances or errors. Common baseline/spread and the
separately rated premium matching give strict comparison attenuation; a decrease exceeding the
four bills gives strict actual implemented-choice attenuation. No population causal effect
follows from experience labels alone. P (primitive data, indices and instruments): `Ω`,
`inst`, `N`, `n`, `T`, `Λ`, `J`, `inst_1`, `inst_2`, `inst_3`, `E`, `H`, `y`, `g`, `v`,
`defect`, `f`, `clearance`, `b`, `Q`, `L`, `entering`, `mode`, `comparison`, `epsilon`, `cap`,
`c`, `query`, `guardMod`, `scoreMod`, `lo`, `hi`, `winner`, `release`, `good`, `money`,
`fdet`, `mean`, `baseline`, `spread`, `duration`, `amount`, `rate`, `count`. E (standing
admission and the entry's specified holds/domain controls): `hH`, `hadapt`, `hg`, `hL`, `he`,
`hm`, `hc`, `hQ`, `hb`, `hpos`, `hcapm`, `hcap`, `budget`, `href`, `hrefdriver`, `hdefect`,
`hstart`, `hmodes`, `hmode`, `hlip`, `hclose`, `hyphys`, `hgm`, `hsm`, `guardLip`, `scoreLip`,
`htimes`, `hreleases`, `before`, `qualifies`, `dominates`, `hne`, `initial`, `after`,
`qGuard`, `qOthers`, `hvariance`, `read_at_release`, `hs`, `hd`, `ha`, `hr`, `hp`, `hspread`,
`hmean`. U: none. Proof: `MindFormal.Transactions.FourHistoryAttenuation`. Details: L50.md. -/
theorem result_17_14_exchange_choice_attenuation
    {Ω : Type u_1} [inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2} {Λ : Type u_3} {J : Type u_4} [inst_1 : Fintype T]
      [inst_2 : Fintype Λ] [inst_3 : Fintype J] (E : (caseArg : Bool × Bool) → StateExperiment Ω N n T Λ J)
      {H : (caseArg : Bool × Bool) → NNReal} (hH : ∀ (caseArg : Bool × Bool), H caseArg ≤ (E caseArg).horizon)
      (y : (caseArg : Bool × Bool) → (a : Ω) → C(NNReal, MindState (Fin N) n T Λ))
      (hadapt :
        ∀ (caseArg : Bool × Bool),
          MeasureTheory.StronglyAdapted (E caseArg).ground.filtration fun (t : NNReal) (z : Ω) =>
            (y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t)
      (g : (caseArg : Bool × Bool) → (a : Ω) → (a : ℝ) → MindState (Fin N) n T Λ)
      (hg : ∀ (caseArg : Bool × Bool) (z : Ω), IntervalIntegrable (g caseArg z) MeasureTheory.volume 0 (↑(H caseArg) : ℝ))
      (v defect :
        (caseArg : Bool × Bool) → (a : Ω) → C((↑(HorizonTime (↑(H caseArg) : ℝ)) : Type), MindState (Fin N) n T Λ))
      (f :
        (caseArg : Bool × Bool) →
          (a : CoordinateIndex (Fin N) n T Λ) →
            (a : J) →
              ↥(MeasureTheory.Lp ℝ 2
                  (ItoFiltration.predMeasure (E caseArg).ground.filtration (E caseArg).ground.μ (E caseArg).horizon)))
      (clearance : (caseArg : Bool × Bool) → NNReal)
      (b Q : (caseArg : Bool × Bool) → (a : CoordinateIndex (Fin N) n T Λ) → ℝ)
      {L entering mode comparison epsilon : (caseArg : Bool × Bool) → ℝ} (hL : ∀ (caseArg : Bool × Bool), 0 ≤ L caseArg)
      (he : ∀ (caseArg : Bool × Bool), 0 ≤ entering caseArg) (hm : ∀ (caseArg : Bool × Bool), 0 ≤ mode caseArg)
      (hc : ∀ (caseArg : Bool × Bool), 0 ≤ comparison caseArg)
      (hQ : ∀ (caseArg : Bool × Bool) (c : CoordinateIndex (Fin N) n T Λ), 0 ≤ Q caseArg c)
      (hb : ∀ (caseArg : Bool × Bool) (c : CoordinateIndex (Fin N) n T Λ), 0 ≤ b caseArg c)
      (hpos : ∀ (caseArg : Bool × Bool) (c : CoordinateIndex (Fin N) n T Λ) (_a : Q caseArg c ≠ 0), 0 < b caseArg c)
      (cap : (caseArg : Bool × Bool) → Set Ω) (hcapm : ∀ (caseArg : Bool × Bool), MeasurableSet (cap caseArg))
      (hcap : ∀ (caseArg : Bool × Bool), 1 - epsilon caseArg ≤ (E caseArg).ground.μ.real (cap caseArg))
      (budget :
        ∀ (caseArg : Bool × Bool) (z : Ω) (_a : z ∈ cap caseArg) (c : CoordinateIndex (Fin N) n T Λ),
          Transactions.comparisonBracket (E caseArg) (Transactions.coordinateRead c) (f caseArg c)
              (Transactions.comparisonExit (E caseArg) (y caseArg) (clearance caseArg)) (H caseArg) z ≤
            ENNReal.ofReal (Q caseArg c))
      (href :
        ∀ (caseArg : Bool × Bool) (z : Ω) (_a : z ∈ cap caseArg),
          reflectedForcing (NNReal.coe_nonneg (H caseArg)) mindFloor (g caseArg z) (hg caseArg z)
              ((y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) 0) (v caseArg z) =
            Transactions.referenceRestriction (H caseArg) (y caseArg z))
      (hrefdriver :
        ∀ (caseArg : Bool × Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type))
          (c : CoordinateIndex (Fin N) n T Λ),
          (v caseArg z : (a : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type)) → MindState (Fin N) n T Λ) t c =
            ItoFiltration.itoVecCont (E caseArg).ground.brownian (E caseArg).horizon (f caseArg c)
                ⟨(↑t : ℝ), t.property.left⟩ z +
              (defect caseArg z : (a : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type)) → MindState (Fin N) n T Λ) t c)
      (hdefect :
        ∀ (caseArg : Bool × Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type)),
          ‖(defect caseArg z : (a : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type)) → MindState (Fin N) n T Λ) t‖ ≤
            comparison caseArg)
      (hstart :
        ∀ (caseArg : Bool × Bool) (z : Ω) (_a : z ∈ cap caseArg),
          ‖(↑((E caseArg).supportHistory z).start : MindState (Fin N) n T Λ) -
                (y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) 0‖ ≤
            entering caseArg)
      (hmodes :
        ∀ (caseArg : Bool × Bool) (z : Ω) (_a : z ∈ cap caseArg),
          IntervalIntegrable
            (fun (s : ℝ) =>
              ‖assembledDrift ((E caseArg).supportHistory z).data
                    ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledInput s)
                    ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledMode s)
                    ((ContinuousMap.IccExtend (NNReal.coe_nonneg (H caseArg))
                          (Transactions.referenceRestriction (H caseArg) (y caseArg z)) :
                        (a : ℝ) → MindState (Fin N) n T Λ)
                      s) -
                  g caseArg z s‖)
            MeasureTheory.volume 0 (↑(H caseArg) : ℝ))
      (hmode :
        ∀ (caseArg : Bool × Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type)),
          ∫ (s : ℝ) in 0..(↑t : ℝ),
              ‖assembledDrift ((E caseArg).supportHistory z).data
                    ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledInput s)
                    ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledMode s)
                    ((ContinuousMap.IccExtend (NNReal.coe_nonneg (H caseArg))
                          (Transactions.referenceRestriction (H caseArg) (y caseArg z)) :
                        (a : ℝ) → MindState (Fin N) n T Λ)
                      s) -
                  g caseArg z s‖ ≤
            mode caseArg)
      (hlip :
        ∀ (caseArg : Bool × Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type))
          (x : MindState (Fin N) n T Λ) (_a : PhysicalMindState x)
          (_a :
            ‖x -
                  (Transactions.referenceRestriction (H caseArg) (y caseArg z) :
                      (a : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type)) → MindState (Fin N) n T Λ)
                    t‖ ≤
              (↑(clearance caseArg) : ℝ)),
          ‖assembledDrift ((E caseArg).supportHistory z).data
                  ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledInput (↑t : ℝ))
                  ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledMode (↑t : ℝ)) x -
                assembledDrift ((E caseArg).supportHistory z).data
                  ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledInput (↑t : ℝ))
                  ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledMode (↑t : ℝ))
                  ((Transactions.referenceRestriction (H caseArg) (y caseArg z) :
                      (a : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type)) → MindState (Fin N) n T Λ)
                    t)‖ ≤
            L caseArg *
              ‖x -
                  (Transactions.referenceRestriction (H caseArg) (y caseArg z) :
                      (a : (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type)) → MindState (Fin N) n T Λ)
                    t‖)
      (hclose :
        ∀ (caseArg : Bool × Bool),
          Transactions.transactionError (↑(H caseArg) : ℝ) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode caseArg)
              (comparison caseArg) <
            (↑(clearance caseArg) : ℝ))
      (hyphys :
        ∀ (caseArg : Bool × Bool) (z : Ω) (t : NNReal),
          PhysicalMindState ((y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t))
      (c : (caseArg : Bool × Bool) → Bool) (query : (caseArg : Bool × Bool) → ℕ)
      (guardMod scoreMod : (caseArg : Bool × Bool) → (a : Fin N) → ℝ)
      (hgm : ∀ (caseArg : Bool × Bool) (j : Fin N), 0 ≤ guardMod caseArg j)
      (hsm : ∀ (caseArg : Bool × Bool) (j : Fin N), 0 ≤ scoreMod caseArg j)
      (guardLip :
        ∀ (caseArg : Bool × Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 (↑(H caseArg) : ℝ))
          (x : PhysicalState N n T Λ)
          (_a :
            ‖(↑x : MindState (Fin N) n T Λ) - (y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal‖ ≤
              (↑(clearance caseArg) : ℝ))
          (j : Fin N),
          |(((E caseArg).supportHistory z).reads.guards (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ) x j -
                (((E caseArg).supportHistory z).reads.guards (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                  ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
            guardMod caseArg j *
              ‖(↑x : MindState (Fin N) n T Λ) - (y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal‖)
      (scoreLip :
        ∀ (caseArg : Bool × Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 (↑(H caseArg) : ℝ))
          (x : PhysicalState N n T Λ)
          (_a :
            ‖(↑x : MindState (Fin N) n T Λ) - (y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal‖ ≤
              (↑(clearance caseArg) : ℝ))
          (j : Fin N),
          |(((E caseArg).supportHistory z).reads.scores (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ) x j -
                (((E caseArg).supportHistory z).reads.scores (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                  ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
            scoreMod caseArg j *
              ‖(↑x : MindState (Fin N) n T Λ) - (y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal‖)
      (lo hi : (caseArg : Bool × Bool) → (a : Ω) → (a : ℕ) → ℝ)
      (winner : (caseArg : Bool × Bool) → (a : Ω) → (a : ℕ) → Fin N)
      (htimes :
        ∀ (caseArg : Bool × Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k < query caseArg),
          0 ≤ lo caseArg z k ∧ lo caseArg z k ≤ hi caseArg z k ∧ hi caseArg z k ≤ (↑(H caseArg) : ℝ))
      (hreleases :
        ∀ (caseArg : Bool × Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k < query caseArg),
          Transactions.windowRelease (hi caseArg z) (((E caseArg).supportHistory z).pause (c caseArg)) k ≤ hi caseArg z k)
      (before :
        ∀ (caseArg : Bool × Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k < query caseArg) (t : ℝ)
          (_a :
            t ∈
              Set.Ico (Transactions.windowRelease (lo caseArg z) (((E caseArg).supportHistory z).pause (c caseArg)) k)
                (lo caseArg z k))
          (j : Fin N),
          (((E caseArg).supportHistory z).reads.guards (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j +
              guardMod caseArg j *
                Transactions.transactionError (↑(H caseArg) : ℝ) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode caseArg)
                  (comparison caseArg) <
            0)
      (qualifies :
        ∀ (caseArg : Bool × Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k < query caseArg),
          guardMod caseArg (winner caseArg z k) *
              Transactions.transactionError (↑(H caseArg) : ℝ) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode caseArg)
                (comparison caseArg) ≤
            (((E caseArg).supportHistory z).reads.guards (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
              ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) (hi caseArg z k).toNNReal,
                hyphys caseArg z (hi caseArg z k).toNNReal⟩
              (winner caseArg z k))
      (dominates :
        ∀ (caseArg : Bool × Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k < query caseArg) (t : ℝ)
          (_a : t ∈ Set.Icc (lo caseArg z k) (hi caseArg z k)) (j : Fin N) (_a : j ≠ winner caseArg z k),
          guardMod caseArg (winner caseArg z k) *
                Transactions.transactionError (↑(H caseArg) : ℝ) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode caseArg)
                  (comparison caseArg) ≤
              (((E caseArg).supportHistory z).reads.guards (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal, hyphys caseArg z t.toNNReal⟩
                (winner caseArg z k) ∧
            (((E caseArg).supportHistory z).reads.scores (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                  ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j +
                scoreMod caseArg j *
                  Transactions.transactionError (↑(H caseArg) : ℝ) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode caseArg)
                    (comparison caseArg) <
              (((E caseArg).supportHistory z).reads.scores (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                  ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ) t.toNNReal, hyphys caseArg z t.toNNReal⟩
                  (winner caseArg z k) -
                scoreMod caseArg (winner caseArg z k) *
                  Transactions.transactionError (↑(H caseArg) : ℝ) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode caseArg)
                    (comparison caseArg))
      (release : (caseArg : Bool × Bool) → (↑(HorizonTime (↑(H caseArg) : ℝ)) : Type))
      (good money : (caseArg : Bool × Bool) → Fin N) (hne : ∀ (caseArg : Bool × Bool), good caseArg ≠ money caseArg)
      (initial : ∀ (caseArg : Bool × Bool) (_a : query caseArg = 0), ((release caseArg : ℝ) : ℝ) = 0)
      (after :
        ∀ (caseArg : Bool × Bool) (z : Ω) (_a : z ∈ cap caseArg) (_a : query caseArg ≠ 0),
          lo caseArg z (query caseArg - 1) = hi caseArg z (query caseArg - 1) ∧
            hi caseArg z (query caseArg - 1) + ((E caseArg).supportHistory z).pause (c caseArg) = ((release caseArg : ℝ) : ℝ))
      (qGuard :
        ∀ (caseArg : Bool × Bool) (z : Ω) (_a : z ∈ cap caseArg),
          guardMod caseArg (good caseArg) *
                Transactions.transactionError (↑(H caseArg) : ℝ) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode caseArg)
                  (comparison caseArg) ≤
              (((E caseArg).supportHistory z).reads.guards (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ)
                    ⟨((release caseArg : ℝ) : ℝ), (release caseArg).property.left⟩,
                  hyphys caseArg z ⟨((release caseArg : ℝ) : ℝ), (release caseArg).property.left⟩⟩
                (good caseArg) ∧
            guardMod caseArg (money caseArg) *
                Transactions.transactionError (↑(H caseArg) : ℝ) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode caseArg)
                  (comparison caseArg) ≤
              (((E caseArg).supportHistory z).reads.guards (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ)
                    ⟨((release caseArg : ℝ) : ℝ), (release caseArg).property.left⟩,
                  hyphys caseArg z ⟨((release caseArg : ℝ) : ℝ), (release caseArg).property.left⟩⟩
                (money caseArg))
      (qOthers :
        ∀ (caseArg : Bool × Bool) (z : Ω) (_a : z ∈ cap caseArg) (j : Fin N) (_a : j ≠ good caseArg) (_a : j ≠ money caseArg),
          (((E caseArg).supportHistory z).reads.guards (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ)
                    ⟨((release caseArg : ℝ) : ℝ), (release caseArg).property.left⟩,
                  hyphys caseArg z ⟨((release caseArg : ℝ) : ℝ), (release caseArg).property.left⟩⟩
                j +
              guardMod caseArg j *
                Transactions.transactionError (↑(H caseArg) : ℝ) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode caseArg)
                  (comparison caseArg) <
            0)
      (fdet :
        (caseArg : Bool × Bool) →
          (a : J) → ↥(MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioc 0 ((release caseArg : ℝ) : ℝ)))))
      (mean : (caseArg : Bool × Bool) → ℝ) (hvariance : ∀ (caseArg : Bool × Bool), 0 < ∑ j : J, ‖fdet caseArg j‖ ^ 2)
      (read_at_release :
        ∀ (caseArg : Bool × Bool) (z : Ω) (_a : z ∈ cap caseArg),
          (((E caseArg).supportHistory z).reads.scores (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ)
                    ⟨((release caseArg : ℝ) : ℝ), (release caseArg).property.left⟩,
                  hyphys caseArg z ⟨((release caseArg : ℝ) : ℝ), (release caseArg).property.left⟩⟩
                (good caseArg) -
              (((E caseArg).supportHistory z).reads.scores (c caseArg) : (a : PhysicalState N n T Λ) → (a : Fin N) → ℝ)
                ⟨(y caseArg z : (a : NNReal) → MindState (Fin N) n T Λ)
                    ⟨((release caseArg : ℝ) : ℝ), (release caseArg).property.left⟩,
                  hyphys caseArg z ⟨((release caseArg : ℝ) : ℝ), (release caseArg).property.left⟩⟩
                (money caseArg) =
            Transactions.deterministicReference (E caseArg) ⟨((release caseArg : ℝ) : ℝ), (release caseArg).property.left⟩
              (mean caseArg) (fdet caseArg) z)
      (baseline spread duration : ℝ) (amount rate : (a : T × Fin n) → ℝ) (count : ℕ) (hs : 0 < spread) (hd : 0 < duration)
      (ha : ∀ (a : T × Fin n), 0 ≤ amount a) (hr : ∀ (a : T × Fin n), 0 < rate a) (hp : ∃ (a : T × Fin n), 0 < amount a)
      (hspread : ∀ (q : Bool × Bool), √(∑ j : J, ‖fdet q j‖ ^ 2) = spread)
      (hmean :
        ∀ (q : Bool × Bool),
          mean q =
            baseline +
              (if q.2 = true then 1 else -1) *
                Transactions.remainingPremium amount rate duration (if q.1 = true then count + 1 else count)) :
    have prob := fun (q : Bool × Bool) =>
        (E q).ground.μ.real {z : Ω | ((E q).supportRecord (H q) (c q) (query q) z).2 = Sum.inl (good q)};
      have error := fun (q : Bool × Bool) =>
        (scoreMod q (good q) + scoreMod q (money q)) *
          Transactions.transactionError (↑(H q) : ℝ) (L q) (entering q) ‖b q‖ (mode q) (comparison q);
      have failure := fun (q : Bool × Bool) =>
        min 1 (epsilon q + ∑ j : CoordinateIndex (Fin N) n T Λ, Transactions.bracketPrice (b q j) (Q q j));
      have bill := fun (q : Bool × Bool) => Transactions.gaussianMarkBill (mean q) spread (error q) (failure q);
      have oldPremium := Transactions.remainingPremium amount rate duration count;
      have newPremium := Transactions.remainingPremium amount rate duration (count + 1);
      (∀ (level : Bool),
          |prob (level, true) - prob (level, false) -
                Transactions.exchangeRead baseline spread (if level = true then newPremium else oldPremium)| ≤
            bill (level, true) + bill (level, false)) ∧
        Transactions.exchangeRead baseline spread newPremium < Transactions.exchangeRead baseline spread oldPremium ∧
          ∀
            (_a :
              bill (false, true) + bill (false, false) + bill (true, true) + bill (true, false) <
                Transactions.exchangeRead baseline spread oldPremium -
                  Transactions.exchangeRead baseline spread newPremium),
            prob (true, true) - prob (true, false) < prob (false, true) - prob (false, false) :=
  @MindFormal.Transactions.FourHistoryAttenuation Ω inst N n T Λ J inst_1 inst_2 inst_3 E H hH y hadapt g hg v defect f clearance b Q L entering mode comparison epsilon hL he hm hc hQ hb hpos cap hcapm hcap budget href hrefdriver hdefect hstart hmodes hmode hlip hclose hyphys c query guardMod scoreMod hgm hsm guardLip scoreLip lo hi winner htimes hreleases before qualifies dominates release good money hne initial after qGuard qOthers fdet mean hvariance read_at_release baseline spread duration amount rate count hs hd ha hr hp hspread hmean

end
end MindFormal


/-! ORDER L51: learned refusal, delay, inference and approval. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open Transactions ItoFiltration
open scoped BigOperators NNReal ENNReal Topology
attribute [local instance] Classical.propDecidable
universe u_1 u_2 u_3 u_4
local instance L51_groundProbability {Ω : Type u_1} [MeasurableSpace Ω]
    {N n : ℕ} {T : Type u_2} {Λ : Type u_3} {J : Type u_4}
    [Fintype T] [Fintype Λ] [Fintype J] (E : StateExperiment Ω N n T Λ J) :
    IsProbabilityMeasure E.ground.μ := E.ground.probability

set_option maxHeartbeats 2000000 in
-- The explicit dependent source type is checked again at this public declaration.
/-- 17.13; ORDER L51. The acquired adverse consequence beats the foregone payment, complete support
and every rival. The first native response is the coded refusal on the derived event; acceptance
offers a strictly positive payment. P (primitive data and question): `Ω`, `_space`, `N`, `n`,
`T`, `Λ`, `J`, `_ft`, `_fl`, `_fj`, `E`, `accept`, `refuse`, `H`, `y`, `g`, `v`, `defect`, `f`,
`clearance`, `b`, `Q`, `L`, `entering`, `mode`, `comparison`, `epsilon`, `cap`, `c`, `K`,
`guardMod`, `scoreMod`, `lo`, `hi`, `benefit`, `adverse`, `support`, `pay`, `cost`, `offset`,
`share`. E (standing domain, named reference holds and complete controls): `_hH`, `_hadapt`,
`_hg`, `_hL`, `_he`, `_hm`, `_hc`, `_hQ`, `_hb`, `_hpos`, `_hcapm`, `_hcap`, `_budget`, `_href`,
`_hrefdriver`, `_hdefect`, `_hstart`, `_hmodes`, `_hmode`, `_hlip`, `_hclose`, `_hyphys`,
`_hgm`, `_hsm`, `_guardLip`, `_scoreLip`, `_htimes`, `_hreleases`, `_before`, `_qualifies`,
`_onWindow`, `_foregone`, `_payoff`, `_calibrated`, `_gap`. Anonymous type, finite, measurable
and probability instances are P. U: none. Proof: `Transactions.costly_refusal_native`. Details:
L51.md. -/
@[clause "17.13" 1]
theorem result_17_13_costly_refusal_L51 :
∀ {Ω : Type u_1} [_space : MeasurableSpace Ω] {N n : ℕ}
  {T : Type u_2} {Λ : Type u_3} {J : Type u_4}
  [_ft : Fintype T] [_fl : Fintype Λ] [_fj : Fintype J]
  (E : StateExperiment Ω N n T Λ J) (accept refuse : Fin N)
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
    (lo hi : Ω → ℕ → ℝ) 
    (_htimes : ∀ z ∈ cap, ∀ k ≤ K, 0 ≤ lo z k ∧ lo z k ≤ hi z k ∧ hi z k ≤ H)
    (_hreleases : ∀ z ∈ cap, ∀ k ≤ K,
      windowRelease (hi z) ((E.supportHistory z).pause c) k ≤ hi z k)
    (_before : ∀ z ∈ cap, ∀ k ≤ K,
      ∀ t ∈ Ico (windowRelease (lo z) ((E.supportHistory z).pause c) k) (lo z k), ∀ j,
      (E.supportHistory z).reads.guards c ⟨y z t.toNNReal, _hyphys z _⟩ j +
        guardMod j * transactionError H L entering ‖b‖ mode comparison < 0)
    (_qualifies : ∀ z ∈ cap, ∀ k ≤ K,
      guardMod refuse * transactionError H L entering ‖b‖ mode comparison ≤
        (E.supportHistory z).reads.guards c
          ⟨y z (hi z k).toNNReal, _hyphys z _⟩ refuse)
    (benefit adverse support : Ω → ℕ → Fin N → ℝ) (pay cost : ℝ)
 (offset : Ω → ℕ → ℝ → ℝ)
    (_onWindow : ∀ z ∈ cap, ∀ k ≤ K, ∀ t ∈ Icc (lo z k) (hi z k),
      guardMod refuse * transactionError H L entering ‖b‖ mode comparison ≤
        (E.supportHistory z).reads.guards c
          ⟨y z t.toNNReal, _hyphys z _⟩ refuse)
    (share : Ω → ℕ → ℝ) (_foregone : ∀ z ∈ cap, ∀ k ≤ K, 0 < share z k)
    (_payoff : ∀ z ∈ cap, ∀ k ≤ K,
      benefit z k accept = share z k ∧ benefit z k refuse = 0)
    (_calibrated : ∀ z ∈ cap, ∀ k ≤ K, ∀ t ∈ Icc (lo z k) (hi z k), ∀ j,
      (E.supportHistory z).reads.scores c ⟨y z t.toNNReal, _hyphys z _⟩ j =
        offset z k t + (fun z k j ↦ support z k j + pay * benefit z k j - cost * adverse z k j) z
          k j)
    (_gap : ∀ z ∈ cap, ∀ k ≤ K, ∀ j, j ≠ refuse →
      pay * (benefit z k j - benefit z k refuse) +
        support z k j - support z k refuse +
        (scoreMod j + scoreMod refuse) *
          transactionError H L entering ‖b‖ mode comparison <
        cost * (adverse z k j - adverse z k refuse)),
  (∀ z ∈ cap, ∀ k ≤ K, benefit z k refuse < benefit z k accept) ∧
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ cap ∧
      1 - min 1 (epsilon + ∑ j, bracketPrice (b j) (Q j)) ≤ E.ground.μ.real good ∧
      ∀ z ∈ good, ∀ k ≤ K, ∃ t ∈ Icc (lo z k) (hi z k),
        E.supportRecord H c k z = (t,Sum.inl refuse) :=
  @Transactions.costly_refusal_native

set_option maxHeartbeats 2000000 in
-- The explicit dependent source type is checked again at this public declaration.
/-- 17.13; ORDER L51. Both held phases are solved with the entire squared pattern, including primary
contents, and each element retains its own rate. The zero-delivery presentation decays the bank
computed by training. P (primitive data and question): `N`, `F`, `eta`, `tau`, `packet`,
`learn`, `showTime`, `i`. E (standing domain, named reference holds and complete controls):
`_full`. Anonymous type, finite, measurable and probability instances are P. U: none. Proof:
`Transactions.held_training_presentation`. Details: L51.md. -/
@[clause "17.13" 2]
theorem result_17_13_training_presentation_L51 :
∀ 
  {N : ℕ} (F : Fin N → ℝ) (eta tau packet learn showTime : ℝ)
    (_full : ∑ j, F j ^ 2 ≠ 0) (i : Fin N),
  heldValueMap F eta tau 0 showTime (heldValueMap F eta tau packet learn 0) i =
      F i * tau * packet / (∑ j, F j ^ 2) *
        (1 - Real.exp (-(eta * (∑ j, F j ^ 2) / tau) * learn)) *
          Real.exp (-(eta * (∑ j, F j ^ 2) / tau) * showTime) :=
  @Transactions.held_training_presentation

set_option maxHeartbeats 2000000 in
-- The explicit dependent source type is checked again at this public declaration.
/-- 17.13; ORDER L51. The two computed phases give the differential cost-minus-payment forecast with
separate positive-kind and adverse-kind rates. The refusing content is absent only in this named
comparison. P (primitive data and question): `N`, `F`, `accept`, `refuse`, `pay`, `cost`, `tau`,
`vp`, `vc`, `ep`, `ec`, `learn`, `showTime`, `share`, `disparity`. E (standing domain, named
reference holds and complete controls): `_full`, `_absent`. Anonymous type, finite, measurable
and probability instances are P. U: none. Proof: `Transactions.acquired_refusal_contrast`.
Details: L51.md. -/
@[clause "17.13" 2]
theorem result_17_13_acquired_consequence_L51 :
∀ 
  {N : ℕ} (F : Fin N → ℝ) (accept refuse : Fin N)
    (pay cost tau vp vc ep ec learn showTime share disparity : ℝ)
    (_full : ∑ j, F j ^ 2 ≠ 0) (_absent : F refuse = 0),
  (cost * (heldValueMap F ec tau 0 showTime
        (heldValueMap F ec tau (vc * disparity) learn 0) accept -
      heldValueMap F ec tau 0 showTime
        (heldValueMap F ec tau (vc * disparity) learn 0) refuse) -
    pay * (heldValueMap F ep tau 0 showTime
        (heldValueMap F ep tau (vp * share) learn 0) accept -
      heldValueMap F ep tau 0 showTime
        (heldValueMap F ep tau (vp * share) learn 0) refuse)) =
      learnedConsequence cost (F accept) tau vc (∑ j, F j ^ 2) ec learn showTime * disparity -
        learnedConsequence pay (F accept) tau vp (∑ j, F j ^ 2) ep learn showTime * share :=
  @Transactions.acquired_refusal_contrast

set_option maxHeartbeats 2000000 in
-- The explicit dependent source type is checked again at this public declaration.
/-- 17.13; ORDER L51. Positive delivery calibration, full pattern size, learning rate and duration
make each computed acquired coefficient strictly positive. No native coefficient is held by this
calculation. P (primitive data and question): `ell`, `chi`, `tau`, `calibration`, `square`,
`eta`, `learn`, `showTime`. E (standing domain, named reference holds and complete controls):
`_hl`, `_hc`, `_ht`, `_hv`, `_hs`, `_he`, `_hh`. Anonymous type, finite, measurable and
probability instances are P. U: none. Proof: `Transactions.learned_consequence_positive`.
Details: L51.md. -/
@[clause "17.13" 2 3]
theorem result_17_13_positive_consequence_L51 :
∀ 
  {ell chi tau calibration square eta learn : ℝ}
    (_hl : 0 < ell) (_hc : 0 < chi) (_ht : 0 < tau) (_hv : 0 < calibration)
    (_hs : 0 < square) (_he : 0 < eta) (_hh : 0 < learn) (showTime : ℝ),
  0 < learnedConsequence ell chi tau calibration square eta learn showTime :=
  @Transactions.learned_consequence_positive

set_option maxHeartbeats 2000000 in
-- The explicit dependent source type is checked again at this public declaration.
/-- 17.13; ORDER L51. Received prior cost packets dominate the full endogenous forecast correction.
Integrating III derives IX3.5 with adverse presentation, activity and original correlated
innovation allowances; a favorable refusal score is not assumed. P (primitive data and
question): `N`, `T`, `Λ`, `_ft`, `_fl`, `G`, `a`, `accept`, `refuse`, `pay`, `cost`, `h`, `H`,
`Cm`, `Cp`, `Km`, `Kp`, `showLoss`, `support`, `noise`. E (standing domain, named reference
holds and complete controls): `_hh`, `_hH`, `_hp`, `_hc`, `_heta`, `_hCm`, `_hKm`, `_hKp`,
`_presence`, `_identity`, `_receipt`, `_payment`, `_after`, `_hx`, `_hn`. Anonymous type,
finite, measurable and probability instances are P. U: none. Proof:
`Transactions.receipt_produces_refusal_bound`. Details: L51.md. -/
@[clause "17.13" 2]
theorem result_17_13_receipt_refusal_bound_L51 :
∀ {N : ℕ} {T : Type u_1} {Λ : Type u_2} [_ft : Fintype T] [_fl : Fintype Λ]
  (G : PhysicalGlobalData N 2 T Λ)
    (a : T) (accept refuse : Fin N) (pay cost : ℝ) {h H : ℝ}
    (_hh : 0 ≤ h) (_hH : h ≤ H) {Cm Cp Km Kp showLoss support noise : ℝ}
    (_hp : 0 ≤ pay) (_hc : 0 ≤ cost) (_heta : ∀ b, 0 ≤ G.data.η b) (_hCm : 0 ≤ Cm) (_hKm : 0 ≤ Km)
      (_hKp : 0 ≤ Kp)
    (_presence : ∀ t ∈ Icc (0 : ℝ) h, Cm ≤ G.p t accept - G.p t refuse ∧
      G.p t accept - G.p t refuse ≤ Cp)
    (_identity : G.data.response = id)
    (_receipt : ∀ t ∈ Icc (0 : ℝ) h,
      Km + |∑ j, (assembledPresenceRate G.data (G.state t) j -
        G.data.presence (mindTrace (G.state t) j) / G.data.τ a) * G.v t j 1 a| ≤
          G.data.reward (G.input t) 1)
    (_payment : ∀ t ∈ Icc (0 : ℝ) h,
      G.data.reward (G.input t) 0 + |∑ j, (assembledPresenceRate G.data (G.state t) j -
        G.data.presence (mindTrace (G.state t) j) / G.data.τ a) * G.v t j 0 a| ≤ Kp)
    (_after : -showLoss ≤ ∫ t in h..H, refusalDrift G a accept refuse pay cost t)
    (_hx : G.x H accept - G.x H refuse ≤ support)
    (_hn : |refusalNoise G a accept refuse pay cost H| ≤ noise),
  refusalValue G a accept refuse pay cost 0 + h *
      (cost * G.data.η 1 * Cm * Km - pay * G.data.η 0 * Cp * Kp) -
        showLoss - support - noise ≤
      G.x H refuse - G.x H accept + refusalValue G a accept refuse pay cost H :=
  @Transactions.receipt_produces_refusal_bound

set_option maxHeartbeats 2000000 in
-- The explicit dependent source type is checked again at this public declaration.
/-- 17.13; ORDER L51. In the expressly held matched-support calibration, the computed share cutoff
lies strictly between zero and half the pot. The whole positive refused interval, acceptance of
half and exact half-cutoff margin are proved. P (primitive data and question): `pot`, `pay`,
`cost`. E (standing domain, named reference holds and complete controls): `_hpot`, `_hp`, `_hc`.
Anonymous type, finite, measurable and probability instances are P. U: none. Proof:
`Transactions.positive_refused_interval`. Details: L51.md. -/
@[clause "17.13" 3]
theorem result_17_13_positive_share_interval_L51 :
∀ 
  {pot pay cost : ℝ}
    (_hpot : 0 < pot) (_hp : 0 < pay) (_hc : 0 < cost),
  0 < refusedShareCutoff pot pay cost ∧ refusedShareCutoff pot pay cost < pot / 2 ∧
    (∀ share, 0 < share → share ≤ pot / 2 →
      (0 < shareContrast pot pay cost share ↔ share < refusedShareCutoff pot pay cost)) ∧
    shareContrast pot pay cost (pot / 2) < 0 ∧
    shareContrast pot pay cost (refusedShareCutoff pot pay cost / 2) = cost * pot / 2 :=
  @Transactions.positive_refused_interval

set_option maxHeartbeats 2000000 in
-- The explicit dependent source type is checked again at this public declaration.
/-- 17.13; ORDER L51. In the named deterministic-loading Gaussian comparison the Brownian integral
supplies the law and explicit refusal probability. Common spread and support make that
probability strictly decrease with the offered share; no unrestricted native curve is identified
with it. P (primitive data and question): `Ω`, `J`, `mu`, `filtration`, `B`, `H`, `f`, `pot`,
`pay`, `cost`. E (standing domain, named reference holds and complete controls): `_hp`, `_hc`,
`_energy`, `_hB`. Anonymous type, finite, measurable and probability instances are P. U: none.
Proof: `Transactions.gaussian_refusal_comparison`. Details: L51.md. -/
@[clause "17.13" 4]
theorem result_17_13_gaussian_share_direction_L51 :
∀ 
  {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    {mu : Measure Ω} [IsProbabilityMeasure mu]
    {filtration : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    {B : J → ℝ≥0 → Ω → ℝ} (_hB : BrownianFiltration mu filtration B) (H : ℝ≥0)
    (f : J → Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) H)))
    {pot pay cost : ℝ} (_hp : 0 < pay) (_hc : 0 ≤ cost)
    (_energy : 0 < ∑ j, ‖f j‖ ^ 2),
  let spread := Real.sqrt (∑ j, ‖f j‖ ^ 2)
    let chance := fun share ↦ mu.real {z | 0 < shareContrast pot pay cost share +
      itoVec _hB H (fun j ↦ deterministicLp H (f j)) z}
    (∀ share, chance share = normalCDF (shareContrast pot pay cost share / spread)) ∧
    StrictAnti chance :=
  @Transactions.gaussian_refusal_comparison

set_option maxHeartbeats 2000000 in
-- The explicit dependent source type is checked again at this public declaration.
/-- 17.13; ORDER L51. The calibrated cash-only control derives acceptance as the first actual mark
under the complete reference, bracket, guard, competitor and timing margins. The original state-
dependent loading and all later returns remain. P (primitive data and question): `Ω`, `_space`,
`N`, `n`, `T`, `Λ`, `J`, `_ft`, `_fl`, `_fj`, `E`, `accept`, `H`, `y`, `g`, `v`, `defect`, `f`,
`clearance`, `b`, `Q`, `L`, `entering`, `mode`, `comparison`, `epsilon`, `cap`, `c`, `K`,
`guardMod`, `scoreMod`, `lo`, `hi`, `support`, `share`, `pay`, `offset`. E (standing domain,
named reference holds and complete controls): `_hH`, `_hadapt`, `_hg`, `_hL`, `_he`, `_hm`,
`_hc`, `_hQ`, `_hb`, `_hpos`, `_hcapm`, `_hcap`, `_budget`, `_href`, `_hrefdriver`, `_hdefect`,
`_hstart`, `_hmodes`, `_hmode`, `_hlip`, `_hclose`, `_hyphys`, `_hgm`, `_hsm`, `_guardLip`,
`_scoreLip`, `_htimes`, `_hreleases`, `_before`, `_qualifies`, `_onWindow`, `_calibrated`,
`_gap`. Anonymous type, finite, measurable and probability instances are P. U: none. Proof:
`Transactions.cash_native_prefix`. Details: L51.md. -/
@[clause "17.13" 5]
theorem result_17_13_cash_control_accepts_L51 :
∀ {Ω : Type u_1} [_space : MeasurableSpace Ω] {N n : ℕ}
  {T : Type u_2} {Λ : Type u_3} {J : Type u_4}
  [_ft : Fintype T] [_fl : Fintype Λ] [_fj : Fintype J]
  (E : StateExperiment Ω N n T Λ J) (accept : Fin N)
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
    (lo hi : Ω → ℕ → ℝ)
    (_htimes : ∀ z ∈ cap, ∀ k ≤ K, 0 ≤ lo z k ∧ lo z k ≤ hi z k ∧ hi z k ≤ H)
    (_hreleases : ∀ z ∈ cap, ∀ k ≤ K,
      windowRelease (hi z) ((E.supportHistory z).pause c) k ≤ hi z k)
    (_before : ∀ z ∈ cap, ∀ k ≤ K,
      ∀ t ∈ Ico (windowRelease (lo z) ((E.supportHistory z).pause c) k) (lo z k), ∀ j,
      (E.supportHistory z).reads.guards c ⟨y z t.toNNReal, _hyphys z _⟩ j +
        guardMod j * transactionError H L entering ‖b‖ mode comparison < 0)
    (_qualifies : ∀ z ∈ cap, ∀ k ≤ K,
      guardMod (accept) * transactionError H L entering ‖b‖ mode comparison ≤
        (E.supportHistory z).reads.guards c
          ⟨y z (hi z k).toNNReal, _hyphys z _⟩ (accept))
    (support : Ω → ℕ → Fin N → ℝ) (share : Ω → ℕ → ℝ) (pay : ℝ)
 (offset : Ω → ℕ → ℝ → ℝ)
    (_onWindow : ∀ z ∈ cap, ∀ k ≤ K, ∀ t ∈ Icc (lo z k) (hi z k),
      guardMod (accept) * transactionError H L entering ‖b‖ mode comparison ≤
        (E.supportHistory z).reads.guards c
          ⟨y z t.toNNReal, _hyphys z _⟩ (accept))
    (_calibrated : ∀ z ∈ cap, ∀ k ≤ K, ∀ t ∈ Icc (lo z k) (hi z k), ∀ j,
      (E.supportHistory z).reads.scores c ⟨y z t.toNNReal, _hyphys z _⟩ j =
        offset z k t + (fun z k j ↦ support z k j + if j = accept then pay * share z k else 0) z
          k j)
    (_gap : ∀ z ∈ cap, ∀ k ≤ K, ∀ j, j ≠ accept →
      support z k j - support z k accept + (scoreMod j + scoreMod accept) *
        transactionError H L entering ‖b‖ mode comparison < pay * share z k),
  ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ cap ∧
      1 - min 1 (epsilon + ∑ j, bracketPrice (b j) (Q j)) ≤ E.ground.μ.real good ∧
      ∀ z ∈ good, ∀ k ≤ K, ∃ t ∈ Icc (lo z k) (hi z k),
        E.supportRecord H c k z = (t,Sum.inl (accept)) :=
  @Transactions.cash_native_prefix

set_option maxHeartbeats 2000000 in
-- The explicit dependent source type is checked again at this public declaration.
/-- 17.16; ORDER L51. The complete original III contrast writer factors into good-minus-payment
presence times the read-oriented sum of every surprise kind and horizon, retaining all unequal
element rates. P (primitive data and question): `N`, `n`, `T`, `Λ`, `_ft`, `_fl`, `G`, `ell`,
`i`, `j`, `H`. E (standing domain, named reference holds and complete controls): `_hH`.
Anonymous type, finite, measurable and probability instances are P. U: none. Proof:
`Transactions.ownership_write_shared`. Details: L51.md. -/
@[clause "17.16" 1]
theorem result_17_16_shared_trace_write_L51 :
∀ {N n : ℕ} {T : Type u_1} {Λ : Type u_2} [_ft : Fintype T] [_fl : Fintype Λ]
  (G : PhysicalGlobalData N n T Λ)
    (ell : T → Fin n → ℝ) (i j : Fin N) {H : ℝ} (_hH : 0 ≤ H),
  ownershipWrite G ell i j H =
      ∫ s in (0 : ℝ)..H, (G.p s i - G.p s j) * sharedCredit G ell s :=
  @Transactions.ownership_write_shared

set_option maxHeartbeats 2000000 in
-- The explicit dependent source type is checked again at this public declaration.
/-- 17.16; ORDER L51. Two complete continuations give the exact changed-surprise and changed-
exposure terms, plus query activity, unmatched entering contrast and the difference of original
innovations. Neither paired term is discarded. P (primitive data and question): `N`, `n`, `T`,
`Λ`, `_ft`, `_fl`, `G`, `F`, `ell`, `i`, `j`, `H`. E (standing domain, named reference holds and
complete controls): `_hH`. Anonymous type, finite, measurable and probability instances are P.
U: none. Proof: `Transactions.paired_surprise_credit`. Details: L51.md. -/
@[clause "17.16" 1]
theorem result_17_16_paired_surprise_credit_L51 :
∀ {N n : ℕ} {T : Type u_1} {Λ : Type u_2} [_ft : Fintype T] [_fl : Fintype Λ]
  (G F : PhysicalGlobalData N n T Λ)
    (ell : T → Fin n → ℝ) (i j : Fin N) {H : ℝ} (_hH : 0 ≤ H),
  ownershipScore G ell i j H - ownershipScore F ell i j H =
      ((G.x H i - G.x H j) - (F.x H i - F.x H j)) +
      (enteringContrast G ell i j - enteringContrast F ell i j) +
      (∫ s in (0 : ℝ)..H,
        (F.p s i - F.p s j) * (sharedCredit G ell s - sharedCredit F ell s) +
          sharedCredit G ell s * ((G.p s i - G.p s j) - (F.p s i - F.p s j))) +
      (ownershipNoise G ell i j H - ownershipNoise F ell i j H) :=
  @Transactions.paired_surprise_credit

set_option maxHeartbeats 2000000 in
-- The explicit dependent source type is checked again at this public declaration.
/-- 17.16; ORDER L51. Below-awareness activity is retained. Positive trace presence and rate make
the original value writer have exactly the shared response's positive, negative or zero sign,
without an awareness gate. P (primitive data and question): `N`, `n`, `T`, `Λ`, `_ft`, `_fl`,
`G`, `i`, `b`, `a`, `t`, `bar`. E (standing domain, named reference holds and complete
controls): `_below`, `_presence`, `_eta`. Anonymous type, finite, measurable and probability
instances are P. U: none. Proof: `Transactions.below_awareness_signed_credit`. Details: L51.md. -/
@[clause "17.16" 2]
theorem result_17_16_below_awareness_credit_L51 :
∀ {N n : ℕ} {T : Type u_1} {Λ : Type u_2} [_ft : Fintype T] [_fl : Fintype Λ]
  (G : PhysicalGlobalData N n T Λ)
    (i : Fin N) (b : Fin n) (a : T) (t bar : ℝ) (_below : G.x t i < bar)
    (_presence : 0 < G.p t i) (_eta : 0 < G.data.η b),
  G.x t i < bar ∧
    (0 < assembledDrift G.data (G.input t) (G.pulse t) (G.state t)
      (.inr (.inr (.inl (i,b,a)))) ↔
        0 < G.data.response (assembledResidual G.data (G.input t) (G.state t) a) b) ∧
    (assembledDrift G.data (G.input t) (G.pulse t) (G.state t)
      (.inr (.inr (.inl (i,b,a)))) < 0 ↔
        G.data.response (assembledResidual G.data (G.input t) (G.state t) a) b < 0) ∧
    (assembledDrift G.data (G.input t) (G.pulse t) (G.state t)
      (.inr (.inr (.inl (i,b,a)))) = 0 ↔
        G.data.response (assembledResidual G.data (G.input t) (G.state t) a) b = 0) :=
  @Transactions.below_awareness_signed_credit

set_option maxHeartbeats 2000000 in
-- The explicit dependent source type is checked again at this public declaration.
/-- 17.16; ORDER L51. Equal presences cancel the direct systematic value-contrast write. Activity,
entering contrast and the original correlated innovation remain in the exact comparison, so
equality of the noise is not smuggled in. P (primitive data and question): `N`, `n`, `T`, `Λ`,
`_ft`, `_fl`, `G`, `ell`, `i`, `j`, `H`. E (standing domain, named reference holds and complete
controls): `_hH`, `_same`. Anonymous type, finite, measurable and probability instances are P.
U: none. Proof: `Transactions.equal_presence_credit`. Details: L51.md. -/
@[clause "17.16" 3]
theorem result_17_16_equal_presence_cancel_L51 :
∀ {N n : ℕ} {T : Type u_1} {Λ : Type u_2} [_ft : Fintype T] [_fl : Fintype Λ]
  (G : PhysicalGlobalData N n T Λ)
    (ell : T → Fin n → ℝ) (i j : Fin N) {H : ℝ} (_hH : 0 ≤ H)
    (_same : ∀ t ∈ Icc (0 : ℝ) H, G.p t i = G.p t j),
  ownershipWrite G ell i j H = 0 ∧
    ownershipScore G ell i j H = G.x H i - G.x H j + enteringContrast G ell i j +
      ownershipNoise G ell i j H :=
  @Transactions.equal_presence_credit

set_option maxHeartbeats 2000000 in
-- The explicit dependent source type is checked again at this public declaration.
/-- 17.16; ORDER L51. Equation 2.4 solves every original D4 trace under the stated finite linear
presence map. The convolution retains the complete moving activity input. P (primitive data and
question): `N`, `n`, `T`, `Λ`, `_ft`, `_fl`, `G`, `theta`, `i`, `j`, `H`. E (standing domain,
named reference holds and complete controls): `_linear`, `_rates`, `_hH`. Anonymous type,
finite, measurable and probability instances are P. U: none. Proof:
`Transactions.linear_presence_trace`. Details: L51.md. -/
@[clause "17.16" 4]
theorem result_17_16_full_trace_formula_L51 :
∀ {N n : ℕ} {T : Type u_1} {Λ : Type u_2} [_ft : Fintype T] [_fl : Fintype Λ]
  (G : PhysicalGlobalData N n T Λ) (theta : Λ → ℝ)
    (_linear : ∀ r, G.data.presence r = ∑ l, theta l * r l)
    (_rates : ∀ l, 0 < G.data.rate l) (i j : Fin N) {H : ℝ} (_hH : 0 ≤ H),
  G.p H i - G.p H j =
      (∑ l, theta l * (G.r 0 i l - G.r 0 j l) * Real.exp (-G.data.rate l * H)) +
        ∫ s in (0 : ℝ)..H, (∑ l, theta l * G.data.rate l *
          Real.exp (-G.data.rate l * (H - s))) * (G.x s i - G.x s j) :=
  @Transactions.linear_presence_trace

set_option maxHeartbeats 2000000 in
-- The explicit dependent source type is checked again at this public declaration.
/-- 17.16; ORDER L51. Equation 2.5 bounds the complete finite weighted activity convolution with its
exact time-dependent decay sum. No activity, gain, value, attention or native act is frozen. P
(primitive data and question): `N`, `n`, `T`, `Λ`, `_ft`, `_fl`, `G`, `theta`, `i`, `j`, `H`,
`dx`. E (standing domain, named reference holds and complete controls): `_linear`, `_positive`,
`_rates`, `_hH`, `_bound`. Anonymous type, finite, measurable and probability instances are P.
U: none. Proof: `Transactions.presence_activity_error`. Details: L51.md. -/
@[clause "17.16" 4]
theorem result_17_16_trace_activity_error_L51 :
∀ {N n : ℕ} {T : Type u_1} {Λ : Type u_2} [_ft : Fintype T] [_fl : Fintype Λ]
  (G : PhysicalGlobalData N n T Λ) (theta : Λ → ℝ)
    (_linear : ∀ r, G.data.presence r = ∑ l, theta l * r l)
    (_positive : ∀ l, 0 ≤ theta l) (_rates : ∀ l, 0 < G.data.rate l)
    (i j : Fin N) {H dx : ℝ} (_hH : 0 ≤ H)
    (_bound : ∀ s ∈ Icc (0 : ℝ) H, |G.x s i - G.x s j| ≤ dx),
  |G.p H i - G.p H j -
      ∑ l, theta l * (G.r 0 i l - G.r 0 j l) * Real.exp (-G.data.rate l * H)| ≤
        dx * ∑ l, theta l * (1 - Real.exp (-G.data.rate l * H)) :=
  @Transactions.presence_activity_error

set_option maxHeartbeats 2000000 in
-- The explicit dependent source type is checked again at this public declaration.
/-- 17.16; ORDER L51. Integrating the two entering trace modes over the complete finite surprise
duration gives exactly 2.6 for every delay and both positive rates. P (primitive data and
question): `U`, `V`, `fast`, `slow`, `duration`, `delay`. E (standing domain, named reference
holds and complete controls): `_hf`, `_hs`. Anonymous type, finite, measurable and probability
instances are P. U: none. Proof: `Transactions.delay_integral`. Details: L51.md. -/
@[clause "17.16" 4]
theorem result_17_16_delay_integral_L51 :
∀ 
  {U V fast slow : ℝ} (_hf : 0 < fast) (_hs : 0 < slow)
    (duration delay : ℝ),
  (∫ t in delay..delay + duration,
      U * Real.exp (-fast * t) - V * Real.exp (-slow * t)) =
        delayContribution U V fast slow duration delay :=
  @Transactions.delay_integral

set_option maxHeartbeats 2000000 in
-- The explicit dependent source type is checked again at this public declaration.
/-- 17.16; ORDER L51. The finite-duration coefficients give the unique explicit logarithmic
crossing: positive before, zero at and negative after. A positive-delay crossing exists exactly
when the fast coefficient exceeds the slow one. P (primitive data and question): `U`, `V`,
`fast`, `slow`, `duration`, `delay`. E (standing domain, named reference holds and complete
controls): `_hU`, `_hV`, `_hs`, `_hfs`, `_hd`. Anonymous type, finite, measurable and
probability instances are P. U: none. Proof: `Transactions.finite_duration_crossover`. Details:
L51.md. -/
@[clause "17.16" 4]
theorem result_17_16_explicit_delay_crossover_L51 :
∀ 
  {U V fast slow duration : ℝ}
    (_hU : 0 < U) (_hV : 0 < V) (_hs : 0 < slow) (_hfs : slow < fast)
    (_hd : 0 < duration) (delay : ℝ),
  let A := U * (1 - Real.exp (-fast * duration)) / fast
    let B := V * (1 - Real.exp (-slow * duration)) / slow
    (0 < delayContribution U V fast slow duration delay ↔
      delay < crossoverDelay A B fast slow) ∧
    (delayContribution U V fast slow duration delay = 0 ↔
      delay = crossoverDelay A B fast slow) ∧
    (delayContribution U V fast slow duration delay < 0 ↔
      crossoverDelay A B fast slow < delay) ∧
    (0 < crossoverDelay A B fast slow ↔ B < A) :=
  @Transactions.finite_duration_crossover

set_option maxHeartbeats 2000000 in
-- The explicit dependent source type is checked again at this public declaration.
/-- 17.16; ORDER L51. Equation 2.7 charges changed surprise, changed exposure and moving control
exposure before integration. The exact three-term integral bill bounds the complete paired
writer's deviation from the two-mode contribution. P (primitive data and question): `start`,
`finish`, `zeta`, `C0`, `C1`, `K0`, `K1`, `leading`, `dC`, `dK`, `dDelta`, `boundK`. E (standing
domain, named reference holds and complete controls): `_ht`, `_integrable`, `_bill`, `_hc`,
`_hk`, `_he`, `_hb`. Anonymous type, finite, measurable and probability instances are P. U:
none. Proof: `Transactions.integrated_write_error`. Details: L51.md. -/
@[clause "17.16" 4]
theorem result_17_16_complete_delay_error_L51 :
∀ 
  {start finish zeta : ℝ} (_ht : start ≤ finish)
    (C0 C1 K0 K1 leading dC dK dDelta boundK : ℝ → ℝ)
    (_integrable : IntervalIntegrable (fun t ↦ C1 t * K1 t - C0 t * K0 t - zeta * leading t)
      volume start finish)
    (_bill : IntervalIntegrable (fun t ↦ |zeta| * dC t + dK t * (|leading t| + dC t) +
      boundK t * dDelta t) volume start finish)
    (_hc : ∀ t ∈ Icc start finish, |C0 t - leading t| ≤ dC t)
    (_hk : ∀ t ∈ Icc start finish, |(K1 t - K0 t) - zeta| ≤ dK t)
    (_he : ∀ t ∈ Icc start finish, |C1 t - C0 t| ≤ dDelta t)
    (_hb : ∀ t ∈ Icc start finish, |K1 t| ≤ boundK t),
  |∫ t in start..finish, C1 t * K1 t - C0 t * K0 t - zeta * leading t| ≤
      ∫ t in start..finish, |zeta| * dC t + dK t * (|leading t|+dC t) + boundK t * dDelta t :=
  @Transactions.integrated_write_error

set_option maxHeartbeats 2000000 in
-- The explicit dependent source type is checked again at this public declaration.
/-- 17.16; ORDER L51. The complete ownership activity, entering, III and correlated-noise numerator
is divided by the common positive acquired money slope. Original finite-grid response
probabilities and both native median bands are derived; either strict signed margin certifies
the corresponding reported ordering, conditional only on queried observed crossings. P
(primitive data and question): `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`,
`_inst_3`, `grid`, `E`, `H`, `y`, `g`, `v`, `defect`, `f`, `clearance`, `b`, `Q`, `L`,
`entering`, `mode`, `comparison`, `epsilon`, `cap`, `c`, `query`, `guardMod`, `scoreMod`, `lo`,
`hi`, `winner`, `release`, `good`, `money`, `fdet`, `mean`, `p0`, `slope`, `dx`, `ell`,
`forecast`, `spread`, `G`, `i`, `j`, `time`. E (standing domain, named reference holds and
complete controls): `_hH`, `_hadapt`, `_hg`, `_hL`, `_he`, `_hm`, `_hc`, `_hQ`, `_hb`, `_hpos`,
`_hcapm`, `_hcap`, `_budget`, `_hdefect`, `_hstart`, `_hmodes`, `_hmode`, `_hlip`, `_hclose`,
`_hyphys`, `_hgm`, `_hsm`, `_guardLip`, `_scoreLip`, `_htimes`, `_hreleases`, `_before`,
`_qualifies`, `_dominates`, `_hne`, `_initial`, `_after`, `_qGuard`, `_qOthers`, `_hvariance`,
`_hs`, `_hv`, `_hspread`, `_hmean`, `_failure_half`, `_htime`, `_matched_activity`,
`_matched_value`, `_href`, `_hrefdriver`, `_read_at_release`. Anonymous type, finite, measurable
and probability instances are P. U: none. Proof: `Transactions.complete_delay_prices`. Details:
L51.md. This entry-only partial certificate uses exact one-half grid points; L55 supplies actual crossing brackets and both widths. -/
@[clause "17.16" 5 6]
theorem result_17_16_native_asking_signs_L51 :
∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2} {Λ : Type u_3} {J : Type u_4}
  [_inst_1 : Fintype T]
  [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] (grid : Finset ℝ) (E : (caseArg : (Bool × {p : ℝ // p
    ∈ grid})) → StateExperiment Ω N n T Λ J)
  {H : (caseArg : (Bool × {p : ℝ // p ∈ grid})) → NNReal} (_hH : ∀ (caseArg : (Bool × {p : ℝ // p ∈
    grid})), H caseArg ≤ (E caseArg).horizon)
  (y : (caseArg : (Bool × {p : ℝ // p ∈ grid})) → (a : Ω) → C(NNReal, MindState (Fin N) n T Λ))
  (_hadapt : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})), MeasureTheory.StronglyAdapted (E
    caseArg).ground.filtration fun t z => (y caseArg z) t)
  (g : (caseArg : (Bool × {p : ℝ // p ∈ grid})) → (a : Ω) → (a : ℝ) → MindState (Fin N) n T Λ)
  (_hg : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω), IntervalIntegrable (g caseArg z)
    MeasureTheory.volume 0 ↑(H caseArg))
  (v defect : (caseArg : (Bool × {p : ℝ // p ∈ grid})) → (a : Ω) → C(↑(HorizonTime ↑(H caseArg)),
    MindState (Fin N) n T Λ))
  (f :
    (caseArg : (Bool × {p : ℝ // p ∈ grid})) →
      (a : CoordinateIndex (Fin N) n T Λ) →
        (a : J) →
          ↥(MeasureTheory.Lp ℝ 2
              (ItoFiltration.predMeasure (E caseArg).ground.filtration (E caseArg).ground.μ (E
                caseArg).horizon)))
  (clearance : (caseArg : (Bool × {p : ℝ // p ∈ grid})) → NNReal) (b Q : (caseArg : (Bool × {p : ℝ
    // p ∈ grid})) → (a : CoordinateIndex (Fin N) n T Λ) → ℝ)
  {L entering mode comparison epsilon : (caseArg : (Bool × {p : ℝ // p ∈ grid})) → ℝ} (_hL : ∀
    (caseArg : (Bool × {p : ℝ // p ∈ grid})), 0 ≤ L caseArg)
  (_he : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})), 0 ≤ entering caseArg) (_hm : ∀ (caseArg : (Bool
    × {p : ℝ // p ∈ grid})), 0 ≤ mode caseArg)
  (_hc : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})), 0 ≤ comparison caseArg)
  (_hQ : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (c : CoordinateIndex (Fin N) n T Λ), 0 ≤ Q
    caseArg c)
  (_hb : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (c : CoordinateIndex (Fin N) n T Λ), 0 ≤ b
    caseArg c)
  (_hpos : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (c : CoordinateIndex (Fin N) n T Λ) (_a : Q
    caseArg c ≠ 0), 0 < b caseArg c)
  (cap : (caseArg : (Bool × {p : ℝ // p ∈ grid})) → Set Ω) (_hcapm : ∀ (caseArg : (Bool × {p : ℝ //
    p ∈ grid})), MeasurableSet (cap caseArg))
  (_hcap : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})), 1 - epsilon caseArg ≤ (E
    caseArg).ground.μ.real (cap caseArg))
  (_budget :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (c : CoordinateIndex
      (Fin N) n T Λ),
      Transactions.comparisonBracket (E caseArg) (Transactions.coordinateRead c) (f caseArg c)
          (Transactions.comparisonExit (E caseArg) (y caseArg) (clearance caseArg)) (H caseArg) z ≤
        ENNReal.ofReal (Q caseArg c))
  (_href :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg),
      reflectedForcing (NNReal.coe_nonneg (H caseArg)) mindFloor (g caseArg z) (_hg caseArg z) ((y
        caseArg z) 0)
          (v caseArg z) =
        Transactions.referenceRestriction (H caseArg) (y caseArg z))
  (_hrefdriver :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H
      caseArg)))
      (c : CoordinateIndex (Fin N) n T Λ),
      (v caseArg z) t c =
        ItoFiltration.itoVecCont (E caseArg).ground.brownian (E caseArg).horizon (f caseArg c) ⟨↑t,
          t.property.left⟩ z +
          (defect caseArg z) t c)
  (_hdefect :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H
      caseArg))),
      ‖(defect caseArg z) t‖ ≤ comparison caseArg)
  (_hstart :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg),
      ‖↑((E caseArg).supportHistory z).start - (y caseArg z) 0‖ ≤ entering caseArg)
  (_hmodes :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg),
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
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H
      caseArg))),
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
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H
      caseArg))) (x : MindState (Fin N) n T Λ)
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
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})),
      Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode
        caseArg)
          (comparison caseArg) <
        ↑(clearance caseArg))
  (_hyphys : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (t : NNReal), PhysicalMindState ((y
    caseArg z) t))
  (c : (caseArg : (Bool × {p : ℝ // p ∈ grid})) → Bool) (query : (caseArg : (Bool × {p : ℝ // p ∈
    grid})) → ℕ)
  (guardMod scoreMod : (caseArg : (Bool × {p : ℝ // p ∈ grid})) → (a : Fin N) → ℝ)
  (_hgm : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (j : Fin N), 0 ≤ guardMod caseArg j)
  (_hsm : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (j : Fin N), 0 ≤ scoreMod caseArg j)
  (_guardLip :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈
      Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin N),
      |(((E caseArg).supportHistory z).reads.guards (c caseArg)) x j -
            (((E caseArg).supportHistory z).reads.guards (c caseArg))
              ⟨(y caseArg z) t.toNNReal, _hyphys caseArg z t.toNNReal⟩ j| ≤
        guardMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (_scoreLip :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈
      Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin N),
      |(((E caseArg).supportHistory z).reads.scores (c caseArg)) x j -
            (((E caseArg).supportHistory z).reads.scores (c caseArg))
              ⟨(y caseArg z) t.toNNReal, _hyphys caseArg z t.toNNReal⟩ j| ≤
        scoreMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (lo hi : (caseArg : (Bool × {p : ℝ // p ∈ grid})) → (a : Ω) → (a : ℕ) → ℝ) (winner : (caseArg :
    (Bool × {p : ℝ // p ∈ grid})) → (a : Ω) → (a : ℕ) → Fin N)
  (_htimes :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k <
      query caseArg),
      0 ≤ lo caseArg z k ∧ lo caseArg z k ≤ hi caseArg z k ∧ hi caseArg z k ≤ ↑(H caseArg))
  (_hreleases :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k <
      query caseArg),
      Transactions.windowRelease (hi caseArg z) (((E caseArg).supportHistory z).pause (c caseArg)) k
        ≤ hi caseArg z k)
  (_before :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k <
      query caseArg) (t : ℝ)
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
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k <
      query caseArg),
      guardMod caseArg (winner caseArg z k) *
          Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
            (mode caseArg)
            (comparison caseArg) ≤
        (((E caseArg).supportHistory z).reads.guards (c caseArg))
          ⟨(y caseArg z) (hi caseArg z k).toNNReal, _hyphys caseArg z (hi caseArg z k).toNNReal⟩
            (winner caseArg z k))
  (_dominates :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k <
      query caseArg) (t : ℝ)
      (_a : t ∈ Set.Icc (lo caseArg z k) (hi caseArg z k)) (j : Fin N) (_a : j ≠ winner caseArg z
        k),
      guardMod caseArg (winner caseArg z k) *
            Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
              (mode caseArg)
              (comparison caseArg) ≤
          (((E caseArg).supportHistory z).reads.guards (c caseArg))
            ⟨(y caseArg z) t.toNNReal, _hyphys caseArg z t.toNNReal⟩ (winner caseArg z k) ∧
        (((E caseArg).supportHistory z).reads.scores (c caseArg))
              ⟨(y caseArg z) t.toNNReal, _hyphys caseArg z t.toNNReal⟩ j +
            scoreMod caseArg j *
              Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b
                caseArg‖ (mode caseArg)
                (comparison caseArg) <
          (((E caseArg).supportHistory z).reads.scores (c caseArg))
              ⟨(y caseArg z) t.toNNReal, _hyphys caseArg z t.toNNReal⟩ (winner caseArg z k) -
            scoreMod caseArg (winner caseArg z k) *
              Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b
                caseArg‖ (mode caseArg)
                (comparison caseArg))
  (release : (caseArg : (Bool × {p : ℝ // p ∈ grid})) → ↑(HorizonTime ↑(H caseArg))) (good money :
    (caseArg : (Bool × {p : ℝ // p ∈ grid})) → Fin N)
  (_hne : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})), good caseArg ≠ money caseArg)
  (_initial : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (_a : query caseArg = 0), (release caseArg
    : ℝ) = 0)
  (_after :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (_a : query caseArg ≠
      0),
      lo caseArg z (query caseArg - 1) = hi caseArg z (query caseArg - 1) ∧
        hi caseArg z (query caseArg - 1) + ((E caseArg).supportHistory z).pause (c caseArg) =
          (release caseArg : ℝ))
  (_qGuard :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg),
      guardMod caseArg (good caseArg) *
            Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
              (mode caseArg)
              (comparison caseArg) ≤
          (((E caseArg).supportHistory z).reads.guards (c caseArg))
            ⟨(y caseArg z) ⟨(release caseArg : ℝ), (release caseArg).property.left⟩,
              _hyphys caseArg z ⟨(release caseArg : ℝ), (release caseArg).property.left⟩⟩
            (good caseArg) ∧
        guardMod caseArg (money caseArg) *
            Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
              (mode caseArg)
              (comparison caseArg) ≤
          (((E caseArg).supportHistory z).reads.guards (c caseArg))
            ⟨(y caseArg z) ⟨(release caseArg : ℝ), (release caseArg).property.left⟩,
              _hyphys caseArg z ⟨(release caseArg : ℝ), (release caseArg).property.left⟩⟩
            (money caseArg))
  (_qOthers :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (j : Fin N) (_a : j ≠
      good caseArg) (_a : j ≠ money caseArg),
      (((E caseArg).supportHistory z).reads.guards (c caseArg))
            ⟨(y caseArg z) ⟨(release caseArg : ℝ), (release caseArg).property.left⟩,
              _hyphys caseArg z ⟨(release caseArg : ℝ), (release caseArg).property.left⟩⟩
            j +
          guardMod caseArg j *
            Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
              (mode caseArg)
              (comparison caseArg) <
        0)
  (fdet :
    (caseArg : (Bool × {p : ℝ // p ∈ grid})) →
      (a : J) → ↥(MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioc 0 (release caseArg :
        ℝ)))))
  (mean : (caseArg : (Bool × {p : ℝ // p ∈ grid})) → ℝ) (_hvariance : ∀ (caseArg : (Bool × {p : ℝ //
    p ∈ grid})), 0 < ∑ j, ‖fdet caseArg j‖ ^ 2)
  (_read_at_release :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg),
      (((E caseArg).supportHistory z).reads.scores (c caseArg))
            ⟨(y caseArg z) ⟨(release caseArg : ℝ), (release caseArg).property.left⟩,
              _hyphys caseArg z ⟨(release caseArg : ℝ), (release caseArg).property.left⟩⟩
            (good caseArg) -
          (((E caseArg).supportHistory z).reads.scores (c caseArg))
            ⟨(y caseArg z) ⟨(release caseArg : ℝ), (release caseArg).property.left⟩,
              _hyphys caseArg z ⟨(release caseArg : ℝ), (release caseArg).property.left⟩⟩
            (money caseArg) =
        Transactions.deterministicReference (E caseArg) ⟨(release caseArg : ℝ), (release
          caseArg).property.left⟩
          (mean caseArg) (fdet caseArg) z)
  (p0 slope : ℝ) (dx : Bool → ℝ) (ell : T → Fin n → ℝ)
  (forecast : Bool → T → Fin n → ℝ) (spread : Bool → ℝ)
  (_hs : 0 < slope) (_hv : ∀ o, 0 < spread o)
  (_hspread : ∀ q, Real.sqrt (∑ j, ‖fdet q j‖ ^ 2) = spread q.1)
  (_hmean : ∀ q, mean q = dx q.1 + ∑ a, ∑ d, ell a d * forecast q.1 a d -
    slope * ((q.2 : ℝ) - p0))
  (_failure_half : ∀ q, min 1 (epsilon q + ∑ j, bracketPrice (b q j) (Q q j)) < 1 / 2)
  (G : Bool → PhysicalGlobalData N n T Λ) (i j : Fin N) (time : ℝ) (_htime : 0 ≤ time)
  (_matched_activity : ∀ o, dx o = (G o).x time i - (G o).x time j)
  (_matched_value : ∀ o a d, forecast o a d = (G o).v time i d a - (G o).v time j d a),
  let prob := fun q ↦ (E q).ground.μ.real
    {z | ((E q).supportRecord (H q) (c q) (query q) z).2 = Sum.inl (good q)}
  let error := fun q ↦ (scoreMod q (good q) + scoreMod q (money q)) *
    transactionError (H q) (L q) (entering q) ‖b q‖ (mode q) (comparison q)
  let failure := fun q ↦ min 1 (epsilon q + ∑ j, bracketPrice (b q j) (Q q j))
  let intercept := fun o ↦ dx o + ∑ a, ∑ d, ell a d * forecast o a d
  let cutoff := fun o ↦ affinePriceZero p0 (intercept o) slope
  let radius := fun q ↦ (error q + spread q.1 * normalQuantile (1 / 2 + failure q)) / slope
  let complete := ((G true).x time i - (G true).x time j)-
    ((G false).x time i - (G false).x time j) +
    (enteringContrast (G true) ell i j - enteringContrast (G false) ell i j) +
    (ownershipWrite (G true) ell i j time - ownershipWrite (G false) ell i j time) +
    (ownershipNoise (G true) ell i j time - ownershipNoise (G false) ell i j time)
  (∀ q, max 0 (normalCDF ((mean q - error q) / spread q.1) - failure q) ≤ prob q ∧
    prob q ≤ min 1 (normalCDF ((mean q + error q) / spread q.1) + failure q)) ∧
  cutoff true - cutoff false = complete / slope ∧
  (∀ owned nonowned,
    prob (true,owned) = 1 / 2 → prob (false,nonowned) = 1 / 2 →
    |((owned : ℝ) - (nonowned : ℝ)) - complete / slope| ≤
      radius (true,owned) + radius (false,nonowned)) ∧
  (∀ owned nonowned,
    prob (true,owned) = 1 / 2 → prob (false,nonowned) = 1 / 2 →
    (radius (true,owned) + radius (false,nonowned) < complete / slope → nonowned < owned) ∧
    (complete / slope < -(radius (true,owned) + radius (false,nonowned)) → owned < nonowned)) :=
  @Transactions.complete_delay_prices

end
end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory Transactions
local instance L55_price_probability {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ}
    {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) : IsProbabilityMeasure E.ground.μ := E.ground.probability
/-- 17.11: complete native Gaussian probability bands and exact price-gap accounting bound every
price in arbitrary finite brackets whose true native probabilities straddle one half, in either
orientation. Both actual bracket widths and endpoint read uncertainties are charged; both strict
sign conclusions follow without an exact-half grid point.
P: Ω, _inst, N, n, T, Λ, J, _inst_1,
_inst_2, _inst_3, grid, E, H, y, g, v, defect, f, clearance, b, Q, L, entering, mode,
comparison, epsilon, cap, c, query, guardMod, scoreMod, lo, hi, winner, good, money, fdet, mean,
p0, slope, dx, ell, forecast, spread.
E: _hH, _hadapt, hg, _hL, _he, _hm, _hc, _hQ, _hb, _hpos,
_hcapm, _hcap, _budget, _href, _hrefdriver, _hdefect, _hstart, _hmodes, _hmode, _hlip, _hclose,
hyphys, _hgm, _hsm, _guardLip, _scoreLip, _htimes, _hreleases, _before, _qualifies, _dominates,
release, _hne, _initial, _after, _qGuard, _qOthers, _hvariance, _read_at_release, _hs, _hv,
_hspread, _hmean, _failure_half.
All implicit type/measure/finiteness instances are P. Inner
local read moduli, reference envelope/margin, template-tail comparison and preparation-law
identification conditions are E; their queried observables, windows, labels and laws are P. No
U. -/
@[clause "17.11" 2]
theorem result_17_11_native_price_brackets_L55 :
∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2} {Λ : Type u_3} {J : Type u_4}
  [_inst_1 : Fintype T]
  [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] (grid : Finset ℝ) (E : (caseArg : (Bool × {p : ℝ // p
    ∈ grid})) → StateExperiment Ω N n T Λ J)
  {H : (caseArg : (Bool × {p : ℝ // p ∈ grid})) → NNReal} (_hH : ∀ (caseArg : (Bool × {p : ℝ // p ∈
    grid})), H caseArg ≤ (E caseArg).horizon)
  (y : (caseArg : (Bool × {p : ℝ // p ∈ grid})) → (a : Ω) → C(NNReal, MindState (Fin N) n T Λ))
  (_hadapt : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})), MeasureTheory.StronglyAdapted (E
    caseArg).ground.filtration fun t z => (y caseArg z) t)
  (g : (caseArg : (Bool × {p : ℝ // p ∈ grid})) → (a : Ω) → (a : ℝ) → MindState (Fin N) n T Λ)
  (hg : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω), IntervalIntegrable (g caseArg z)
    MeasureTheory.volume 0 ↑(H caseArg))
  (v defect : (caseArg : (Bool × {p : ℝ // p ∈ grid})) → (a : Ω) → C(↑(HorizonTime ↑(H caseArg)),
    MindState (Fin N) n T Λ))
  (f :
    (caseArg : (Bool × {p : ℝ // p ∈ grid})) →
      (a : CoordinateIndex (Fin N) n T Λ) →
        (a : J) →
          ↥(MeasureTheory.Lp ℝ 2
              (ItoFiltration.predMeasure (E caseArg).ground.filtration (E caseArg).ground.μ (E
                caseArg).horizon)))
  (clearance : (caseArg : (Bool × {p : ℝ // p ∈ grid})) → NNReal) (b Q : (caseArg : (Bool × {p : ℝ
    // p ∈ grid})) → (a : CoordinateIndex (Fin N) n T Λ) → ℝ)
  {L entering mode comparison epsilon : (caseArg : (Bool × {p : ℝ // p ∈ grid})) → ℝ} (_hL : ∀
    (caseArg : (Bool × {p : ℝ // p ∈ grid})), 0 ≤ L caseArg)
  (_he : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})), 0 ≤ entering caseArg) (_hm : ∀ (caseArg : (Bool
    × {p : ℝ // p ∈ grid})), 0 ≤ mode caseArg)
  (_hc : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})), 0 ≤ comparison caseArg)
  (_hQ : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (c : CoordinateIndex (Fin N) n T Λ), 0 ≤ Q
    caseArg c)
  (_hb : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (c : CoordinateIndex (Fin N) n T Λ), 0 ≤ b
    caseArg c)
  (_hpos : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (c : CoordinateIndex (Fin N) n T Λ) (_a : Q
    caseArg c ≠ 0), 0 < b caseArg c)
  (cap : (caseArg : (Bool × {p : ℝ // p ∈ grid})) → Set Ω) (_hcapm : ∀ (caseArg : (Bool × {p : ℝ //
    p ∈ grid})), MeasurableSet (cap caseArg))
  (_hcap : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})), 1 - epsilon caseArg ≤ (E
    caseArg).ground.μ.real (cap caseArg))
  (_budget :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (c : CoordinateIndex
      (Fin N) n T Λ),
      Transactions.comparisonBracket (E caseArg) (Transactions.coordinateRead c) (f caseArg c)
          (Transactions.comparisonExit (E caseArg) (y caseArg) (clearance caseArg)) (H caseArg) z ≤
        ENNReal.ofReal (Q caseArg c))
  (_href :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg),
      reflectedForcing (NNReal.coe_nonneg (H caseArg)) mindFloor (g caseArg z) (hg caseArg z) ((y
        caseArg z) 0)
          (v caseArg z) =
        Transactions.referenceRestriction (H caseArg) (y caseArg z))
  (_hrefdriver :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H
      caseArg)))
      (c : CoordinateIndex (Fin N) n T Λ),
      (v caseArg z) t c =
        ItoFiltration.itoVecCont (E caseArg).ground.brownian (E caseArg).horizon (f caseArg c) ⟨↑t,
          t.property.left⟩ z +
          (defect caseArg z) t c)
  (_hdefect :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H
      caseArg))),
      ‖(defect caseArg z) t‖ ≤ comparison caseArg)
  (_hstart :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg),
      ‖↑((E caseArg).supportHistory z).start - (y caseArg z) 0‖ ≤ entering caseArg)
  (_hmodes :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg),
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
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H
      caseArg))),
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
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H
      caseArg))) (x : MindState (Fin N) n T Λ)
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
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})),
      Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode
        caseArg)
          (comparison caseArg) <
        ↑(clearance caseArg))
  (hyphys : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (t : NNReal), PhysicalMindState ((y
    caseArg z) t))
  (c : (caseArg : (Bool × {p : ℝ // p ∈ grid})) → Bool) (query : (caseArg : (Bool × {p : ℝ // p ∈
    grid})) → ℕ)
  (guardMod scoreMod : (caseArg : (Bool × {p : ℝ // p ∈ grid})) → (a : Fin N) → ℝ)
  (_hgm : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (j : Fin N), 0 ≤ guardMod caseArg j)
  (_hsm : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (j : Fin N), 0 ≤ scoreMod caseArg j)
  (_guardLip :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈
      Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin N),
      |(((E caseArg).supportHistory z).reads.guards (c caseArg)) x j -
            (((E caseArg).supportHistory z).reads.guards (c caseArg))
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
        guardMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (_scoreLip :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈
      Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin N),
      |(((E caseArg).supportHistory z).reads.scores (c caseArg)) x j -
            (((E caseArg).supportHistory z).reads.scores (c caseArg))
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
        scoreMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (lo hi : (caseArg : (Bool × {p : ℝ // p ∈ grid})) → (a : Ω) → (a : ℕ) → ℝ) (winner : (caseArg :
    (Bool × {p : ℝ // p ∈ grid})) → (a : Ω) → (a : ℕ) → Fin N)
  (_htimes :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k <
      query caseArg),
      0 ≤ lo caseArg z k ∧ lo caseArg z k ≤ hi caseArg z k ∧ hi caseArg z k ≤ ↑(H caseArg))
  (_hreleases :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k <
      query caseArg),
      Transactions.windowRelease (hi caseArg z) (((E caseArg).supportHistory z).pause (c caseArg)) k
        ≤ hi caseArg z k)
  (_before :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k <
      query caseArg) (t : ℝ)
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
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k <
      query caseArg),
      guardMod caseArg (winner caseArg z k) *
          Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
            (mode caseArg)
            (comparison caseArg) ≤
        (((E caseArg).supportHistory z).reads.guards (c caseArg))
          ⟨(y caseArg z) (hi caseArg z k).toNNReal, hyphys caseArg z (hi caseArg z k).toNNReal⟩
            (winner caseArg z k))
  (_dominates :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k <
      query caseArg) (t : ℝ)
      (_a : t ∈ Set.Icc (lo caseArg z k) (hi caseArg z k)) (j : Fin N) (_a : j ≠ winner caseArg z
        k),
      guardMod caseArg (winner caseArg z k) *
            Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
              (mode caseArg)
              (comparison caseArg) ≤
          (((E caseArg).supportHistory z).reads.guards (c caseArg))
            ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ (winner caseArg z k) ∧
        (((E caseArg).supportHistory z).reads.scores (c caseArg))
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j +
            scoreMod caseArg j *
              Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b
                caseArg‖ (mode caseArg)
                (comparison caseArg) <
          (((E caseArg).supportHistory z).reads.scores (c caseArg))
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ (winner caseArg z k) -
            scoreMod caseArg (winner caseArg z k) *
              Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b
                caseArg‖ (mode caseArg)
                (comparison caseArg))
  (release : (caseArg : (Bool × {p : ℝ // p ∈ grid})) → ↑(HorizonTime ↑(H caseArg))) (good money :
    (caseArg : (Bool × {p : ℝ // p ∈ grid})) → Fin N)
  (_hne : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})), good caseArg ≠ money caseArg)
  (_initial : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (_a : query caseArg = 0), (release caseArg
    : ℝ) = 0)
  (_after :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (_a : query caseArg ≠
      0),
      lo caseArg z (query caseArg - 1) = hi caseArg z (query caseArg - 1) ∧
        hi caseArg z (query caseArg - 1) + ((E caseArg).supportHistory z).pause (c caseArg) =
          (release caseArg : ℝ))
  (_qGuard :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg),
      guardMod caseArg (good caseArg) *
            Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
              (mode caseArg)
              (comparison caseArg) ≤
          (((E caseArg).supportHistory z).reads.guards (c caseArg))
            ⟨(y caseArg z) ⟨(release caseArg : ℝ), (release caseArg).property.left⟩,
              hyphys caseArg z ⟨(release caseArg : ℝ), (release caseArg).property.left⟩⟩
            (good caseArg) ∧
        guardMod caseArg (money caseArg) *
            Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
              (mode caseArg)
              (comparison caseArg) ≤
          (((E caseArg).supportHistory z).reads.guards (c caseArg))
            ⟨(y caseArg z) ⟨(release caseArg : ℝ), (release caseArg).property.left⟩,
              hyphys caseArg z ⟨(release caseArg : ℝ), (release caseArg).property.left⟩⟩
            (money caseArg))
  (_qOthers :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (j : Fin N) (_a : j ≠
      good caseArg) (_a : j ≠ money caseArg),
      (((E caseArg).supportHistory z).reads.guards (c caseArg))
            ⟨(y caseArg z) ⟨(release caseArg : ℝ), (release caseArg).property.left⟩,
              hyphys caseArg z ⟨(release caseArg : ℝ), (release caseArg).property.left⟩⟩
            j +
          guardMod caseArg j *
            Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
              (mode caseArg)
              (comparison caseArg) <
        0)
  (fdet :
    (caseArg : (Bool × {p : ℝ // p ∈ grid})) →
      (a : J) → ↥(MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioc 0 (release caseArg :
        ℝ)))))
  (mean : (caseArg : (Bool × {p : ℝ // p ∈ grid})) → ℝ) (_hvariance : ∀ (caseArg : (Bool × {p : ℝ //
    p ∈ grid})), 0 < ∑ j, ‖fdet caseArg j‖ ^ 2)
  (_read_at_release :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg),
      (((E caseArg).supportHistory z).reads.scores (c caseArg))
            ⟨(y caseArg z) ⟨(release caseArg : ℝ), (release caseArg).property.left⟩,
              hyphys caseArg z ⟨(release caseArg : ℝ), (release caseArg).property.left⟩⟩
            (good caseArg) -
          (((E caseArg).supportHistory z).reads.scores (c caseArg))
            ⟨(y caseArg z) ⟨(release caseArg : ℝ), (release caseArg).property.left⟩,
              hyphys caseArg z ⟨(release caseArg : ℝ), (release caseArg).property.left⟩⟩
            (money caseArg) =
        Transactions.deterministicReference (E caseArg) ⟨(release caseArg : ℝ), (release
          caseArg).property.left⟩
          (mean caseArg) (fdet caseArg) z)
  (p0 slope : ℝ) (dx : Bool → ℝ) (ell : T → Fin n → ℝ)
  (forecast : Bool → T → Fin n → ℝ) (spread : Bool → ℝ)
  (_hs : 0 < slope) (_hv : ∀ o, 0 < spread o)
  (_hspread : ∀ q, Real.sqrt (∑ j, ‖fdet q j‖ ^ 2) = spread q.1)
  (_hmean : ∀ q, mean q = dx q.1 + ∑ a, ∑ d, ell a d * forecast q.1 a d -
    slope*((q.2 : ℝ)-p0))
  (_failure_half : ∀ q, min 1 (epsilon q + ∑ j, bracketPrice (b q j) (Q q j)) < 1/2),
  let prob := fun q ↦ (E q).ground.μ.real
    {z | ((E q).supportRecord (H q) (c q) (query q) z).2 = Sum.inl (good q)}
  let error := fun q ↦ (scoreMod q (good q) + scoreMod q (money q)) *
    transactionError (H q) (L q) (entering q) ‖b q‖ (mode q) (comparison q)
  let failure := fun q ↦ min 1 (epsilon q + ∑ j, bracketPrice (b q j) (Q q j))
  let intercept := fun o ↦ dx o + ∑ a, ∑ d, ell a d * forecast o a d
  let cutoff := fun o ↦ affinePriceZero p0 (intercept o) slope
  let radius := fun q ↦ (error q + spread q.1 * normalQuantile (1/2+failure q))/slope
  (∀ q, max 0 (normalCDF ((mean q-error q)/spread q.1)-failure q) ≤ prob q ∧
    prob q ≤ min 1 (normalCDF ((mean q+error q)/spread q.1)+failure q)) ∧
  cutoff true-cutoff false =
    ((dx true-dx false)+∑ a,∑ d,ell a d*(forecast true a d-forecast false a d))/slope ∧
  (∀ (left right : Bool → {p : ℝ // p ∈ grid}) (reported : Bool → ℝ),
    (∀ o, (1/2 ≤ prob (o,left o) ∧ prob (o,right o) ≤ 1/2) ∨
      (prob (o,left o) ≤ 1/2 ∧ 1/2 ≤ prob (o,right o))) →
    (∀ o, reported o ∈ Icc (left o : ℝ) (right o : ℝ)) →
    let allowance := (max (radius (true,left true)) (radius (true,right true))+
      ((right true : ℝ)-left true))+
      (max (radius (false,left false)) (radius (false,right false))+
      ((right false : ℝ)-left false))
    |(reported true-reported false)-(cutoff true-cutoff false)| ≤ allowance ∧
      (allowance < cutoff true-cutoff false → reported false < reported true) ∧
      (cutoff true-cutoff false < -allowance → reported true < reported false)) :=
  @Transactions.native_price_brackets

end
end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory Transactions
local instance L55_delay_probability {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ}
    {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) : IsProbabilityMeasure E.ground.μ := E.ground.probability
/-- 17.16: the same crossing brackets retain entering contrasts, all later signed ownership writes
and both original innovations on the complete matched histories. The error allowance includes
both bracket widths and yields both ownership signs.
P: Ω, _inst, N, n, T, Λ, J, _inst_1,
_inst_2, _inst_3, grid, E, H, y, g, v, defect, f, clearance, b, Q, L, entering, mode,
comparison, epsilon, cap, c, query, guardMod, scoreMod, lo, hi, winner, good, money, fdet, mean,
p0, slope, dx, ell, forecast, spread, G, i, j, time.
E: _hH, _hadapt, hg, _hL, _he, _hm, _hc,
_hQ, _hb, _hpos, _hcapm, _hcap, _budget, _href, _hrefdriver, _hdefect, _hstart, _hmodes, _hmode,
_hlip, _hclose, hyphys, _hgm, _hsm, _guardLip, _scoreLip, _htimes, _hreleases, _before,
_qualifies, _dominates, release, _hne, _initial, _after, _qGuard, _qOthers, _hvariance,
_read_at_release, _hs, _hv, _hspread, _hmean, _failure_half, _htime, _matched_activity,
_matched_value.
All implicit type/measure/finiteness instances are P. Inner local read moduli,
reference envelope/margin, template-tail comparison and preparation-law identification
conditions are E; their queried observables, windows, labels and laws are P. No U. -/
@[clause "17.16" 5 6]
theorem result_17_16_complete_delay_brackets_L55 :
∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2} {Λ : Type u_3} {J : Type u_4}
  [_inst_1 : Fintype T]
  [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] (grid : Finset ℝ) (E : (caseArg : (Bool × {p : ℝ // p
    ∈ grid})) → StateExperiment Ω N n T Λ J)
  {H : (caseArg : (Bool × {p : ℝ // p ∈ grid})) → NNReal} (_hH : ∀ (caseArg : (Bool × {p : ℝ // p ∈
    grid})), H caseArg ≤ (E caseArg).horizon)
  (y : (caseArg : (Bool × {p : ℝ // p ∈ grid})) → (a : Ω) → C(NNReal, MindState (Fin N) n T Λ))
  (_hadapt : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})), MeasureTheory.StronglyAdapted (E
    caseArg).ground.filtration fun t z => (y caseArg z) t)
  (g : (caseArg : (Bool × {p : ℝ // p ∈ grid})) → (a : Ω) → (a : ℝ) → MindState (Fin N) n T Λ)
  (hg : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω), IntervalIntegrable (g caseArg z)
    MeasureTheory.volume 0 ↑(H caseArg))
  (v defect : (caseArg : (Bool × {p : ℝ // p ∈ grid})) → (a : Ω) → C(↑(HorizonTime ↑(H caseArg)),
    MindState (Fin N) n T Λ))
  (f :
    (caseArg : (Bool × {p : ℝ // p ∈ grid})) →
      (a : CoordinateIndex (Fin N) n T Λ) →
        (a : J) →
          ↥(MeasureTheory.Lp ℝ 2
              (ItoFiltration.predMeasure (E caseArg).ground.filtration (E caseArg).ground.μ (E
                caseArg).horizon)))
  (clearance : (caseArg : (Bool × {p : ℝ // p ∈ grid})) → NNReal) (b Q : (caseArg : (Bool × {p : ℝ
    // p ∈ grid})) → (a : CoordinateIndex (Fin N) n T Λ) → ℝ)
  {L entering mode comparison epsilon : (caseArg : (Bool × {p : ℝ // p ∈ grid})) → ℝ} (_hL : ∀
    (caseArg : (Bool × {p : ℝ // p ∈ grid})), 0 ≤ L caseArg)
  (_he : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})), 0 ≤ entering caseArg) (_hm : ∀ (caseArg : (Bool
    × {p : ℝ // p ∈ grid})), 0 ≤ mode caseArg)
  (_hc : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})), 0 ≤ comparison caseArg)
  (_hQ : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (c : CoordinateIndex (Fin N) n T Λ), 0 ≤ Q
    caseArg c)
  (_hb : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (c : CoordinateIndex (Fin N) n T Λ), 0 ≤ b
    caseArg c)
  (_hpos : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (c : CoordinateIndex (Fin N) n T Λ) (_a : Q
    caseArg c ≠ 0), 0 < b caseArg c)
  (cap : (caseArg : (Bool × {p : ℝ // p ∈ grid})) → Set Ω) (_hcapm : ∀ (caseArg : (Bool × {p : ℝ //
    p ∈ grid})), MeasurableSet (cap caseArg))
  (_hcap : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})), 1 - epsilon caseArg ≤ (E
    caseArg).ground.μ.real (cap caseArg))
  (_budget :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (c : CoordinateIndex
      (Fin N) n T Λ),
      Transactions.comparisonBracket (E caseArg) (Transactions.coordinateRead c) (f caseArg c)
          (Transactions.comparisonExit (E caseArg) (y caseArg) (clearance caseArg)) (H caseArg) z ≤
        ENNReal.ofReal (Q caseArg c))
  (_href :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg),
      reflectedForcing (NNReal.coe_nonneg (H caseArg)) mindFloor (g caseArg z) (hg caseArg z) ((y
        caseArg z) 0)
          (v caseArg z) =
        Transactions.referenceRestriction (H caseArg) (y caseArg z))
  (_hrefdriver :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H
      caseArg)))
      (c : CoordinateIndex (Fin N) n T Λ),
      (v caseArg z) t c =
        ItoFiltration.itoVecCont (E caseArg).ground.brownian (E caseArg).horizon (f caseArg c) ⟨↑t,
          t.property.left⟩ z +
          (defect caseArg z) t c)
  (_hdefect :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H
      caseArg))),
      ‖(defect caseArg z) t‖ ≤ comparison caseArg)
  (_hstart :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg),
      ‖↑((E caseArg).supportHistory z).start - (y caseArg z) 0‖ ≤ entering caseArg)
  (_hmodes :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg),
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
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H
      caseArg))),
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
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H
      caseArg))) (x : MindState (Fin N) n T Λ)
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
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})),
      Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode
        caseArg)
          (comparison caseArg) <
        ↑(clearance caseArg))
  (hyphys : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (t : NNReal), PhysicalMindState ((y
    caseArg z) t))
  (c : (caseArg : (Bool × {p : ℝ // p ∈ grid})) → Bool) (query : (caseArg : (Bool × {p : ℝ // p ∈
    grid})) → ℕ)
  (guardMod scoreMod : (caseArg : (Bool × {p : ℝ // p ∈ grid})) → (a : Fin N) → ℝ)
  (_hgm : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (j : Fin N), 0 ≤ guardMod caseArg j)
  (_hsm : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (j : Fin N), 0 ≤ scoreMod caseArg j)
  (_guardLip :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈
      Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin N),
      |(((E caseArg).supportHistory z).reads.guards (c caseArg)) x j -
            (((E caseArg).supportHistory z).reads.guards (c caseArg))
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
        guardMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (_scoreLip :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈
      Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin N),
      |(((E caseArg).supportHistory z).reads.scores (c caseArg)) x j -
            (((E caseArg).supportHistory z).reads.scores (c caseArg))
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
        scoreMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (lo hi : (caseArg : (Bool × {p : ℝ // p ∈ grid})) → (a : Ω) → (a : ℕ) → ℝ) (winner : (caseArg :
    (Bool × {p : ℝ // p ∈ grid})) → (a : Ω) → (a : ℕ) → Fin N)
  (_htimes :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k <
      query caseArg),
      0 ≤ lo caseArg z k ∧ lo caseArg z k ≤ hi caseArg z k ∧ hi caseArg z k ≤ ↑(H caseArg))
  (_hreleases :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k <
      query caseArg),
      Transactions.windowRelease (hi caseArg z) (((E caseArg).supportHistory z).pause (c caseArg)) k
        ≤ hi caseArg z k)
  (_before :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k <
      query caseArg) (t : ℝ)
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
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k <
      query caseArg),
      guardMod caseArg (winner caseArg z k) *
          Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
            (mode caseArg)
            (comparison caseArg) ≤
        (((E caseArg).supportHistory z).reads.guards (c caseArg))
          ⟨(y caseArg z) (hi caseArg z k).toNNReal, hyphys caseArg z (hi caseArg z k).toNNReal⟩
            (winner caseArg z k))
  (_dominates :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k <
      query caseArg) (t : ℝ)
      (_a : t ∈ Set.Icc (lo caseArg z k) (hi caseArg z k)) (j : Fin N) (_a : j ≠ winner caseArg z
        k),
      guardMod caseArg (winner caseArg z k) *
            Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
              (mode caseArg)
              (comparison caseArg) ≤
          (((E caseArg).supportHistory z).reads.guards (c caseArg))
            ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ (winner caseArg z k) ∧
        (((E caseArg).supportHistory z).reads.scores (c caseArg))
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j +
            scoreMod caseArg j *
              Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b
                caseArg‖ (mode caseArg)
                (comparison caseArg) <
          (((E caseArg).supportHistory z).reads.scores (c caseArg))
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ (winner caseArg z k) -
            scoreMod caseArg (winner caseArg z k) *
              Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b
                caseArg‖ (mode caseArg)
                (comparison caseArg))
  (release : (caseArg : (Bool × {p : ℝ // p ∈ grid})) → ↑(HorizonTime ↑(H caseArg))) (good money :
    (caseArg : (Bool × {p : ℝ // p ∈ grid})) → Fin N)
  (_hne : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})), good caseArg ≠ money caseArg)
  (_initial : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (_a : query caseArg = 0), (release caseArg
    : ℝ) = 0)
  (_after :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (_a : query caseArg ≠
      0),
      lo caseArg z (query caseArg - 1) = hi caseArg z (query caseArg - 1) ∧
        hi caseArg z (query caseArg - 1) + ((E caseArg).supportHistory z).pause (c caseArg) =
          (release caseArg : ℝ))
  (_qGuard :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg),
      guardMod caseArg (good caseArg) *
            Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
              (mode caseArg)
              (comparison caseArg) ≤
          (((E caseArg).supportHistory z).reads.guards (c caseArg))
            ⟨(y caseArg z) ⟨(release caseArg : ℝ), (release caseArg).property.left⟩,
              hyphys caseArg z ⟨(release caseArg : ℝ), (release caseArg).property.left⟩⟩
            (good caseArg) ∧
        guardMod caseArg (money caseArg) *
            Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
              (mode caseArg)
              (comparison caseArg) ≤
          (((E caseArg).supportHistory z).reads.guards (c caseArg))
            ⟨(y caseArg z) ⟨(release caseArg : ℝ), (release caseArg).property.left⟩,
              hyphys caseArg z ⟨(release caseArg : ℝ), (release caseArg).property.left⟩⟩
            (money caseArg))
  (_qOthers :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (j : Fin N) (_a : j ≠
      good caseArg) (_a : j ≠ money caseArg),
      (((E caseArg).supportHistory z).reads.guards (c caseArg))
            ⟨(y caseArg z) ⟨(release caseArg : ℝ), (release caseArg).property.left⟩,
              hyphys caseArg z ⟨(release caseArg : ℝ), (release caseArg).property.left⟩⟩
            j +
          guardMod caseArg j *
            Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
              (mode caseArg)
              (comparison caseArg) <
        0)
  (fdet :
    (caseArg : (Bool × {p : ℝ // p ∈ grid})) →
      (a : J) → ↥(MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioc 0 (release caseArg :
        ℝ)))))
  (mean : (caseArg : (Bool × {p : ℝ // p ∈ grid})) → ℝ) (_hvariance : ∀ (caseArg : (Bool × {p : ℝ //
    p ∈ grid})), 0 < ∑ j, ‖fdet caseArg j‖ ^ 2)
  (_read_at_release :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg),
      (((E caseArg).supportHistory z).reads.scores (c caseArg))
            ⟨(y caseArg z) ⟨(release caseArg : ℝ), (release caseArg).property.left⟩,
              hyphys caseArg z ⟨(release caseArg : ℝ), (release caseArg).property.left⟩⟩
            (good caseArg) -
          (((E caseArg).supportHistory z).reads.scores (c caseArg))
            ⟨(y caseArg z) ⟨(release caseArg : ℝ), (release caseArg).property.left⟩,
              hyphys caseArg z ⟨(release caseArg : ℝ), (release caseArg).property.left⟩⟩
            (money caseArg) =
        Transactions.deterministicReference (E caseArg) ⟨(release caseArg : ℝ), (release
          caseArg).property.left⟩
          (mean caseArg) (fdet caseArg) z)
  (p0 slope : ℝ) (dx : Bool → ℝ) (ell : T → Fin n → ℝ)
  (forecast : Bool → T → Fin n → ℝ) (spread : Bool → ℝ)
  (_hs : 0 < slope) (_hv : ∀ o, 0 < spread o)
  (_hspread : ∀ q, Real.sqrt (∑ j, ‖fdet q j‖ ^ 2) = spread q.1)
  (_hmean : ∀ q, mean q = dx q.1 + ∑ a, ∑ d, ell a d * forecast q.1 a d -
    slope * ((q.2 : ℝ) - p0))
  (_failure_half : ∀ q, min 1 (epsilon q + ∑ j, bracketPrice (b q j) (Q q j)) < 1 / 2)
  (G : Bool → PhysicalGlobalData N n T Λ) (i j : Fin N) (time : ℝ) (_htime : 0 ≤ time)
  (_matched_activity : ∀ o, dx o = (G o).x time i - (G o).x time j)
  (_matched_value : ∀ o a d, forecast o a d = (G o).v time i d a - (G o).v time j d a),
  let prob := fun q ↦ (E q).ground.μ.real
    {z | ((E q).supportRecord (H q) (c q) (query q) z).2 = Sum.inl (good q)}
  let error := fun q ↦ (scoreMod q (good q) + scoreMod q (money q)) *
    transactionError (H q) (L q) (entering q) ‖b q‖ (mode q) (comparison q)
  let failure := fun q ↦ min 1 (epsilon q + ∑ j, bracketPrice (b q j) (Q q j))
  let intercept := fun o ↦ dx o + ∑ a, ∑ d, ell a d * forecast o a d
  let cutoff := fun o ↦ affinePriceZero p0 (intercept o) slope
  let radius := fun q ↦ (error q + spread q.1 * normalQuantile (1/2+failure q))/slope
  let complete := ((G true).x time i - (G true).x time j)-
    ((G false).x time i - (G false).x time j) +
    (enteringContrast (G true) ell i j - enteringContrast (G false) ell i j) +
    (ownershipWrite (G true) ell i j time - ownershipWrite (G false) ell i j time) +
    (ownershipNoise (G true) ell i j time - ownershipNoise (G false) ell i j time)
  (∀ q, max 0 (normalCDF ((mean q-error q)/spread q.1)-failure q) ≤ prob q ∧
    prob q ≤ min 1 (normalCDF ((mean q+error q)/spread q.1)+failure q)) ∧
  cutoff true-cutoff false = complete/slope ∧
  (∀ (left right : Bool → {p : ℝ // p ∈ grid}) (reported : Bool → ℝ),
    (∀ o, (1/2 ≤ prob (o,left o) ∧ prob (o,right o) ≤ 1/2) ∨
      (prob (o,left o) ≤ 1/2 ∧ 1/2 ≤ prob (o,right o))) →
    (∀ o, reported o ∈ Icc (left o : ℝ) (right o : ℝ)) →
    let allowance := (max (radius (true,left true)) (radius (true,right true))+
      ((right true : ℝ)-left true))+
      (max (radius (false,left false)) (radius (false,right false))+
      ((right false : ℝ)-left false))
    |(reported true-reported false)-(complete/slope)| ≤ allowance ∧
      (allowance < complete/slope → reported false < reported true) ∧
      (complete/slope < -allowance → reported true < reported false)) :=
  @Transactions.native_delay_price_brackets

end
end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Transactions
open scoped BigOperators NNReal ENNReal
universe u_1 u_2 u_3 u_4 u_5
local instance settlementStatement_probability {Ω T Λ J : Type*} [MeasurableSpace Ω] {N n : ℕ}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) : IsProbabilityMeasure E.ground.μ := E.ground.probability

set_option maxHeartbeats 2000000 in
-- Elaborating the complete dependent participant and native-window family needs this budget.
/-- 17.12; ORDER L59. P: Ω and its measurable instance, N, n, T, Λ, J
and their finite instances, Agent and its finite instance, the original
participant experiments E, horizon H, reference paths y, drift g, driver v,
defect, predictable comparison integrands f, clearance, row allowances b
and Q, L, entering, mode, comparison, epsilon, cap, observation channel c,
prefix K, guardMod, scoreMod, windows lo/hi, winner labels, the common
probability measure μ, finite price set P, price labels, declared causal
settlement read and its reference. E: _hH, _hadapt, hg, _hL, _he, _hm, _hc,
_hQ, _hb, _hpos, _hcapm, _hcap, _budget, _href, _hrefdriver, _hdefect, _hstart,
_hmodes, _hmode, _hlip, _hclose, hyphys, _hgm, _hsm, _guardLip, _scoreLip,
_htimes, _hreleases, _before, _qualifies, _dominates are the complete source
reference, coefficient, release and score-window conditions. _common_ground
retains joint received-stream dependence. _route_checked verifies the
finite continuation on every record family allowed by those windows; it
includes counteroffers, assent and implementation. _positive and _direction
are reference agreement and complete conditional mean margins with all
certificate failures charged. U: none. Derives original native marks for
every participant, joint settlement agreement, per-price probability
bounds, positive actual agreement, the higher conditional settlement
price and the exact IX2.1 selection identity. The finite protocol and
joint well-posed experiments are application data, not newly constructed
worlds or assumed native winners. L59.md maps every binder to source. -/
@[clause "17.12" 1]
theorem result_17_12_native_settlement_L59 :
∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2} {Λ : Type u_3} {J : Type u_4}
  [_inst_1 : Fintype T]
  [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] (Agent : Type u_5) [Fintype Agent] (E : (caseArg : (Bool × Agent)) →
    StateExperiment Ω N n T Λ J)
  {H : (caseArg : (Bool × Agent)) → NNReal} (_hH : ∀ (caseArg : (Bool × Agent)), H caseArg ≤ (E caseArg).horizon)
  (y : (caseArg : (Bool × Agent)) → (a : Ω) → C(NNReal, MindState (Fin N) n T Λ))
  (_hadapt : ∀ (caseArg : (Bool × Agent)), MeasureTheory.StronglyAdapted (E caseArg).ground.filtration fun t
    z => (y caseArg z) t)
  (g : (caseArg : (Bool × Agent)) → (a : Ω) → (a : ℝ) → MindState (Fin N) n T Λ)
  (hg : ∀ (caseArg : (Bool × Agent)) (z : Ω), IntervalIntegrable (g caseArg z) MeasureTheory.volume 0 ↑(H
    caseArg))
  (v defect : (caseArg : (Bool × Agent)) → (a : Ω) → C(↑(HorizonTime ↑(H caseArg)), MindState (Fin N) n T Λ))
  (f :
    (caseArg : (Bool × Agent)) →
      (a : CoordinateIndex (Fin N) n T Λ) →
        (a : J) →
          ↥(MeasureTheory.Lp ℝ 2
              (ItoFiltration.predMeasure (E caseArg).ground.filtration (E caseArg).ground.μ (E
                caseArg).horizon)))
  (clearance : (caseArg : (Bool × Agent)) → NNReal) (b Q : (caseArg : (Bool × Agent)) → (a : CoordinateIndex (Fin N) n
    T Λ) → ℝ)
  {L entering mode comparison epsilon : (caseArg : (Bool × Agent)) → ℝ} (_hL : ∀ (caseArg : (Bool × Agent)), 0 ≤ L
    caseArg)
  (_he : ∀ (caseArg : (Bool × Agent)), 0 ≤ entering caseArg) (_hm : ∀ (caseArg : (Bool × Agent)), 0 ≤ mode caseArg)
  (_hc : ∀ (caseArg : (Bool × Agent)), 0 ≤ comparison caseArg)
  (_hQ : ∀ (caseArg : (Bool × Agent)) (c : CoordinateIndex (Fin N) n T Λ), 0 ≤ Q caseArg c)
  (_hb : ∀ (caseArg : (Bool × Agent)) (c : CoordinateIndex (Fin N) n T Λ), 0 ≤ b caseArg c)
  (_hpos : ∀ (caseArg : (Bool × Agent)) (c : CoordinateIndex (Fin N) n T Λ) (_a : Q caseArg c ≠ 0), 0 < b
    caseArg c)
  (cap : (caseArg : (Bool × Agent)) → Set Ω) (_hcapm : ∀ (caseArg : (Bool × Agent)), MeasurableSet (cap caseArg))
  (_hcap : ∀ (caseArg : (Bool × Agent)), 1 - epsilon caseArg ≤ (E caseArg).ground.μ.real (cap caseArg))
  (_budget :
    ∀ (caseArg : (Bool × Agent)) (z : Ω) (_a : z ∈ cap caseArg) (c : CoordinateIndex (Fin N) n T Λ),
      Transactions.comparisonBracket (E caseArg) (Transactions.coordinateRead c) (f caseArg c)
          (Transactions.comparisonExit (E caseArg) (y caseArg) (clearance caseArg)) (H caseArg) z ≤
        ENNReal.ofReal (Q caseArg c))
  (_href :
    ∀ (caseArg : (Bool × Agent)) (z : Ω) (_a : z ∈ cap caseArg),
      reflectedForcing (NNReal.coe_nonneg (H caseArg)) mindFloor (g caseArg z) (hg caseArg z) ((y
        caseArg z) 0)
          (v caseArg z) =
        Transactions.referenceRestriction (H caseArg) (y caseArg z))
  (_hrefdriver :
    ∀ (caseArg : (Bool × Agent)) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg)))
      (c : CoordinateIndex (Fin N) n T Λ),
      (v caseArg z) t c =
        ItoFiltration.itoVecCont (E caseArg).ground.brownian (E caseArg).horizon (f caseArg c) ⟨↑t,
          t.property.left⟩ z +
          (defect caseArg z) t c)
  (_hdefect :
    ∀ (caseArg : (Bool × Agent)) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg))),
      ‖(defect caseArg z) t‖ ≤ comparison caseArg)
  (_hstart :
    ∀ (caseArg : (Bool × Agent)) (z : Ω) (_a : z ∈ cap caseArg),
      ‖↑((E caseArg).supportHistory z).start - (y caseArg z) 0‖ ≤ entering caseArg)
  (_hmodes :
    ∀ (caseArg : (Bool × Agent)) (z : Ω) (_a : z ∈ cap caseArg),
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
    ∀ (caseArg : (Bool × Agent)) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg))),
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
    ∀ (caseArg : (Bool × Agent)) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg))) (x :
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
    ∀ (caseArg : (Bool × Agent)),
      Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode
        caseArg)
          (comparison caseArg) <
        ↑(clearance caseArg))
  (hyphys : ∀ (caseArg : (Bool × Agent)) (z : Ω) (t : NNReal), PhysicalMindState ((y caseArg z) t))
  (c : (caseArg : (Bool × Agent)) → Bool) (K : (caseArg : (Bool × Agent)) → ℕ) (guardMod scoreMod : (caseArg : (Bool × Agent))
    → (a : Fin N) → ℝ)
  (_hgm : ∀ (caseArg : (Bool × Agent)) (j : Fin N), 0 ≤ guardMod caseArg j)
  (_hsm : ∀ (caseArg : (Bool × Agent)) (j : Fin N), 0 ≤ scoreMod caseArg j)
  (_guardLip :
    ∀ (caseArg : (Bool × Agent)) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin N),
      |(((E caseArg).supportHistory z).reads.guards (c caseArg)) x j -
            (((E caseArg).supportHistory z).reads.guards (c caseArg))
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
        guardMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (_scoreLip :
    ∀ (caseArg : (Bool × Agent)) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin N),
      |(((E caseArg).supportHistory z).reads.scores (c caseArg)) x j -
            (((E caseArg).supportHistory z).reads.scores (c caseArg))
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
        scoreMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (lo hi : (caseArg : (Bool × Agent)) → (a : Ω) → (a : ℕ) → ℝ) (winner : (caseArg : (Bool × Agent)) → (a : Ω) → (a :
    ℕ) → Fin N)
  (_htimes :
    ∀ (caseArg : (Bool × Agent)) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      0 ≤ lo caseArg z k ∧ lo caseArg z k ≤ hi caseArg z k ∧ hi caseArg z k ≤ ↑(H caseArg))
  (_hreleases :
    ∀ (caseArg : (Bool × Agent)) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      Transactions.windowRelease (hi caseArg z) (((E caseArg).supportHistory z).pause (c caseArg)) k
        ≤ hi caseArg z k)
  (_before :
    ∀ (caseArg : (Bool × Agent)) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg) (t : ℝ)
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
    ∀ (caseArg : (Bool × Agent)) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      guardMod caseArg (winner caseArg z k) *
          Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
            (mode caseArg)
            (comparison caseArg) ≤
        (((E caseArg).supportHistory z).reads.guards (c caseArg))
          ⟨(y caseArg z) (hi caseArg z k).toNNReal, hyphys caseArg z (hi caseArg z k).toNNReal⟩
            (winner caseArg z k))
  (_dominates :
    ∀ (caseArg : (Bool × Agent)) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg) (t : ℝ)
      (_a : t ∈ Set.Icc (lo caseArg z k) (hi caseArg z k)) (j : Fin N) (_a : j ≠ winner caseArg z
        k),
      guardMod caseArg (winner caseArg z k) *
            Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
              (mode caseArg)
              (comparison caseArg) ≤
          (((E caseArg).supportHistory z).reads.guards (c caseArg))
            ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ (winner caseArg z k) ∧
        (((E caseArg).supportHistory z).reads.scores (c caseArg))
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j +
            scoreMod caseArg j *
              Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b
                caseArg‖ (mode caseArg)
                (comparison caseArg) <
          (((E caseArg).supportHistory z).reads.scores (c caseArg))
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ (winner caseArg z k) -
            scoreMod caseArg (winner caseArg z k) *
              Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b
                caseArg‖ (mode caseArg)
                (comparison caseArg))
  (μ : Measure Ω) [IsProbabilityMeasure μ]
  (_common_ground : ∀ q, (E q).ground.μ=μ) {P : ℕ} (price : Fin P → ℝ)
  (settlement : (Agent → ℕ → ActionSlot (Fin N)) → Fin P ⊕ Unit)
  (reference : Bool → Ω → Fin P ⊕ Unit)
  (_route_checked : ∀ arm ω, (∀ agent, ω ∈ cap (arm,agent)) →
    ∀ records : Agent → ℕ → ActionSlot (Fin N),
      (∀ agent k, k ≤ K (arm,agent) → ∃ t ∈ Icc (lo (arm,agent) ω k) (hi (arm,agent) ω k),
        records agent k=(t,Sum.inl (winner (arm,agent) ω k))) →
      settlement records=reference arm ω)
  (_positive :
    let δ := ∑ q, min 1 (epsilon q+∑ j, bracketPrice (b q j) (Q q j))
    ∀ arm, (P:ℝ)*δ < ∑ j, μ.real {ω | reference arm ω=Sum.inl j})
  (_direction :
    let δ := ∑ q, min 1 (epsilon q+∑ j, bracketPrice (b q j) (Q q j))
    let qr := fun arm j ↦ μ.real {ω | reference arm ω=Sum.inl j}
    let mr := fun arm ↦ (∑ j,price j*qr arm j)/(∑ j,qr arm j)
    let error := fun arm ↦ (∑ j,|price j-mr arm|)*δ/((∑ j,qr arm j)-(P:ℝ)*δ)
    error false+error true < mr true-mr false),
    let actual := nativeSettlement E H c settlement
    let q := fun arm j ↦ μ.real {ω | actual arm ω=Sum.inl j}
    let G := fun arm ↦ ∑ j,q arm j
    let m := fun arm ↦ (∑ j,price j*q arm j)/G arm
    let δ := ∑ q, min 1 (epsilon q+∑ j, bracketPrice (b q j) (Q q j))
    (∃ good : Set Ω, MeasurableSet good ∧ 1-δ ≤ μ.real good ∧
      ∀ ω ∈ good, ∀ arm, actual arm ω=reference arm ω) ∧
    (∀ arm j, |q arm j-μ.real {ω | reference arm ω=Sum.inl j}| ≤ δ) ∧
    (∀ arm, 0 < G arm) ∧ m false < m true ∧
    m true-m false=(∑ j,(price j-m false)*(q true j-q false j))/G true :=
  @Transactions.native_settlement_direction

end
end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators Topology
open ContractPresentation ContractSupport
universe u_1 u_2 u_3 u_4 u_5
/-- 17.10.22; L73. P: Ω and its measurable structure, ε>0, completed Brownian ground G/hG. The two fully admitted prepared continuations have identical entire entering value banks and opposite actual first V marks; their binding, full reads and subsequent equations remain. See Chapters/L73.md for the complete binder and source inventory. U: none. -/
@[clause "17.10" 22]
theorem result_17_10_22_L73
    {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    ∀ ω, (∀ i b a, mindValue (((exactExperiment ε hε false G hG).supportHistory ω).state 0) i b a =
      mindValue (((exactExperiment ε hε true G hG).supportHistory ω).state 0) i b a) ∧
    (exactExperiment ε hε false G hG).supportRecord 3 false 0 ω = (0,Sum.inl 0) ∧
    (exactExperiment ε hε true G hG).supportRecord 3 false 0 ω = (0,Sum.inl 1) :=
  ContractPresentation.equal_goods_different_acceptance ε hε G hG

/-- 17.10.23; L73. P: Ω, measurable structure, ε>0, completed Brownian ground G/hG. Both complete native preparations have exact entering prediction in every row, a strictly positive binding writer and opposite actual first V marks. This is the pointwise exact-prediction condition in TX1 paragraph 4. See Chapters/L73.md for the complete binder and source inventory. U: none. -/
@[clause "17.10" 23]
theorem result_17_10_23_L73
    {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ,
      (∀ reverse : Bool, (∀ i, actualError
          ((exactExperiment ε hε reverse G hG).supportHistory ω) i 0 = 0) ∧
        let R := (exactExperiment ε hε reverse G hG).supportHistory ω
        0 < assembledDrift R.data (R.input 0) (R.pulse 0) (R.state 0)
          (.inl (opposed reverse,opposed reverse))) ∧
      (exactExperiment ε hε false G hG).supportRecord 3 false 0 ω = (0,Sum.inl 0) ∧
      (exactExperiment ε hε true G hG).supportRecord 3 false 0 ω = (0,Sum.inl 1) :=
  ContractPresentation.exact_predictions_different_acceptance ε hε G hG

/-- 17.15.1; L73. P: Ω, measurable structure, completed ground G/hG and positive ε. E: the source family range hsmall. Both complete streams retain all writers and native IV/V; unchanged primary returns and no direct added-value read accompany the jointly proved reversal, eight unaware carriers and the single 360-tail bill. See Chapters/L73.md for the complete binder and source inventory. U: none. -/
@[clause "17.15" 1]
theorem result_17_15_1_L73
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

/-- 17.15.2; L73. P: Ω, measurable structure, completed ground G/hG and positive ε. E: the source family range hsmall. Both complete streams retain all writers and native IV/V; unchanged primary returns and no direct added-value read accompany the jointly proved reversal, eight unaware carriers and the single 360-tail bill. See Chapters/L73.md for the complete binder and source inventory. U: none. -/
@[clause "17.15" 2]
theorem result_17_15_2_L73
    {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1/10000000)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    (∀ mark b, presentation true false mark (if b=(0:Fin 2) then 10 else 11) =
      presentation true true mark (if b=0 then 10 else 11)) ∧
    (∀ (s t : PhysicalState 12 2 Unit Unit) (i : Fin 12),
      mindActivity s.val i=mindActivity t.val i → mindValue s.val i=mindValue t.val i →
      (mind ε).reads.scores false s i=(mind ε).reads.scores false t i) ∧
    360*Real.exp (-(1/(6*ε^2))) < (1/4:ℝ) ∧
    ∃ good : Set Ω, MeasurableSet good ∧
      1-360*Real.exp (-(1/(6*ε^2))) ≤ G.μ.real good ∧
      ∀ ω ∈ good, ∀ expanded : Bool,
        let E := experiment ε hε true expanded G hG
        E.supportRecord 3 false 0 ω = (0,Sum.inl (favored true)) ∧
        E.supportRecord 3 true 0 ω = (0,Sum.inl (favored true)) ∧
        E.supportRecord 3 false 1 ω = (horizon,Sum.inl (winner true expanded)) ∧
        (∀ t ∈ Icc (0:ℝ) horizon, ∀ i : Fin 12, 2 ≤ i.val → i.val < 10 →
          mindActivity ((E.supportHistory ω).state t) i < E.mind.reads.awarenessBar) ∧
        (∀ t ∈ Icc (0:ℝ) horizon,
          E.mind.reads.awarenessBar < mindActivity ((E.supportHistory ω).state t) (favored true) ∧
          E.mind.reads.attentionBar < (E.supportHistory ω).reads.scores true
            ((E.supportHistory ω).realPath t) (favored true)) :=
  ContractPresentation.complete_family ε hε hsmall true G hG

/-- 17.15.5; L73. P: Ω, measurable structure, completed ground G/hG and positive ε. E: the source family range hsmall. Both complete streams retain all writers and native IV/V; unchanged primary returns and no direct added-value read accompany the jointly proved reversal, eight unaware carriers and the single 360-tail bill. See Chapters/L73.md for the complete binder and source inventory. U: none. -/
@[clause "17.15" 5]
theorem result_17_15_5_L73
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

/-- 17.15.6; L73. P: Ω, dimensions, finite trace/value/noise indices, original E, sample ω, tested contents a/d and times. E: nonnegative ordered interval ht/hts and the declared positive branches. Exact own relation writes, signed full-column support, entire-pool load, contrast sign and entry cutoff are derived; a matched activity admits opposite signs and distinct pool loads. See Chapters/L73.md for the complete binder and source inventory. U: none. -/
@[clause "17.15" 6]
theorem result_17_15_6_L73
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J] (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (t s : ℝ) (ht : 0 ≤ t) (hts : t ≤ s) (a d : Fin N)
    (branches : ∀ u ∈ ({t,s}:Set ℝ), ∀ i ∈ ({a,d}:Set (Fin N)),
      E.mind.activity.g ≤ (E.supportHistory ω).J u i/E.supportPool ω u) :
    let R := E.supportHistory ω
    (∀ i j, R.W s i j-R.W t i j =
      (∫ u in t..s, currentGain R.data (R.input u) (R.state u)*
        ((1-R.data.β)*R.p u j*(R.e u i-∑ l, R.W u i l*R.x u l)+
          R.data.β*R.x u i*(R.p u j-R.W u i j)))+
      (R.driver s.toNNReal (.inl (i,j))-R.driver t.toNNReal (.inl (i,j)))) ∧
    ((R.e s a+R.residue s a+∑ j, R.W s a j*R.x s j)-
      (R.e s d+R.residue s d+∑ j, R.W s d j*R.x s j) =
      (R.e s a-R.e s d)+(R.residue s a-R.residue s d)+
        ∑ j, (R.W s a j-R.W s d j)*R.x s j) ∧
    (E.supportPool ω s-E.supportPool ω t = ∑ j, (R.J s j-R.J t j)) ∧
    ((R.target a s-R.target d s)-(R.target a t-R.target d t) =
      (E.supportPool ω t*((R.J s a-R.J t a)-(R.J s d-R.J t d))-
        (R.J t a-R.J t d)*(E.supportPool ω s-E.supportPool ω t))/
          (E.supportPool ω t*E.supportPool ω s)) ∧
    ((R.target a t-R.target d t < R.target a s-R.target d s) ↔
      0 < E.supportPool ω t*((R.J s a-R.J t a)-(R.J s d-R.J t d))-
        (R.J t a-R.J t d)*(E.supportPool ω s-E.supportPool ω t)) ∧
    (∀ z : ℝ, 0 < z → ∃ wplus wminus load₁ load₂ : ℝ,
      wminus*z < 0 ∧ 0 < wplus*z ∧ 0 < load₁*z ∧ load₁*z < load₂*z) ∧
    (∀ J₀ P₀ w load α g z : ℝ, J₀ < (g+α)*P₀ → 0 ≤ z →
      ((g+α)*(P₀+load*z) ≤ J₀+w*z ↔
        (g+α)*load < w ∧ ((g+α)*P₀-J₀)/(w-(g+α)*load) ≤ z)) :=
  ContractSupport.learned_associates E ω t s ht hts a d branches

end
end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory

/-- 17.15.3; L494. P: any admitted complete experiment E, with its finite
contents and C1 reads. E: the complete affine support family, tested finite
count range, positive pool/target branches, and affine local output read are
explicit binders of CountCompletion. The same duration, entering activities
and endpoint value banks are used across counts; unit activity calibration
gives the printed A and B. The conclusion includes (1.2), the signed real
derivative (1.3), numerator (1.4), both exact integer cutoffs, tested-range,
zero-slope, tie/priority and separate clipping laws. A held target/value is a
reference condition only; a qualified common native release is governed by
the included full V criterion and the error transfer in .4. U: none. -/
@[clause "17.15" 3]
theorem result_17_15_3_L494
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J] (E : StateExperiment Ω N n T Λ J) :
    ContractCompletion.CountCompletion E :=
  ContractCompletion.count_completion E

/-- 17.15.4; L494. P: any admitted complete experiment E on its original
innovation and minimally reflected solver. E: arbitrary-state coefficient
boxes certify full normalized-target and affine endpoint-value errors over
all II/III writes, pulses and returned inputs. ResponseCompletion constructs
the whole event/bill, derives coordinate and contrast errors (1.5), and matches
that reference to .3. Primitive score margins certify every earlier act and
the release bracket; at least one compared output qualifies and every other
output is strictly defeated. Both sign directions, full V priority, continuous
first-event windows and the clipped two-sided probability bounds follow.
No event, winner, release history or innovation identification is supplied.
Qualification/preparation/input failure is included in the one box bill.
Actual learning and values continue to move. U: none. -/
@[clause "17.15" 4]
theorem result_17_15_4_L494
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J] (E : StateExperiment Ω N n T Λ J) :
    ContractCompletion.ResponseCompletion E :=
  ContractCompletion.response_completion E

/-- 17.15.6; L494. P: arbitrary admitted E/ω and a completed ground G for
the installed twelve-content, positive-noise contract mind. E: ordered times
and the named positive branches for the exact general support identities;
0<ε≤10⁻⁷ for the concrete preparations. The generic conclusion retains both
II writers and the original innovation, signed full columns and entire-pool
load. On one full-measure event the actual preparations represent the SAME
numerical amount 1/4 in the same returned world, with identical entering
activities/values but column contributions +1/100 and -1/100 and marginal
pool loads 1/100 and 2/100. Amount-only recovery of either quantity is
disproved. All twelve supports, positive branches, native IV/V first-act
certificates, and the complete moving continuations/accounting are retained.
The installed column is a conditioned preparation, with no blank-start
acquisition or human effect-size claim. U: none. -/
@[clause "17.15" 6]
theorem result_17_15_6_L494
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J] (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (t s : ℝ) (ht : 0 ≤ t) (hts : t ≤ s) (a d : Fin N)
    (branches : ∀ u ∈ ({t,s}:Set ℝ), ∀ i ∈ ({a,d}:Set (Fin N)),
      E.mind.activity.g ≤ (E.supportHistory ω).J u i/E.supportPool ω u)
    (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1/10000000)
    (G : EquationGround Ω ContractPresentation.Coord) (hG : CompletedEquationGround G) :
    ContractCompletion.LearnedAccounting E ω t s a d ∧ ContractCompletion.EntryLaw ∧
      (∀ᵐ η ∂G.μ, ContractCompletion.SameAmountPair ε hε G hG η ∧
        ContractCompletion.AmountAloneFails ε hε G hG η ∧
        ∀ (b : Bool) (r q : ℝ), 0 ≤ r → r ≤ q →
          (∀ u ∈ ({r,q}:Set ℝ), ∀ i ∈ ({0,1}:Set (Fin 12)),
            (ContractPresentation.mind ε).activity.g ≤
              ((ContractCompletion.loaded ε hε b G hG).supportHistory η).J u i/
                (ContractCompletion.loaded ε hε b G hG).supportPool η u) →
          ContractCompletion.LearnedAccounting (ContractCompletion.loaded ε hε b G hG)
            η r q 0 1) := by
  exact ⟨ContractCompletion.learned_accounting E ω t s ht hts a d branches,
    (ContractCompletion.count_completion E).entry,
    ContractCompletion.complete_counterpair ε hε (by linarith) G hG⟩

end
end MindFormal


namespace MindFormal
noncomputable section
open MeasureTheory
open scoped NNReal
open ReceiptTiming

/-- 18.30.1; L514. P: arbitrary finite content/kind/horizon/trace indices
C,n,T,Lambda, drift d and nonnegative horizon H; any completed original ground
G/hG for N persons, with measurable sample space Omega. E: hN is N>=2 and
hzet/hzet1 give 0<zeta<1. ActualComparison consumes each given actual III
continuation, with its own full state, inputs, focus and unrestricted original
aggregate innovation; identity response and physical coefficient regularity
are required only for its full-content transport. Its inverse is adapted and
finite variation, and the terminal matrix stays outside the original-driver
integral. TimingLaw and MatchedReadLaw give the exact AC-weight iff, strict
size and both complete native errors at their explicit matching conditions.
The same conclusion constructs the literal positive-noise W0 family from
blank banks, finite training/washout and one original-source event, with the
three strict receipts, common acquisition, native acts and returned inputs
through S+11. ReceiptStatistics gives the equal totals/means and the equal
positive variance of the two variable arms; steady has variance zero. Only
W0 has the numerical conclusion, and negative approval does not switch its
endpoint act: all three retain a. No acquired state or event is supplied.
U: none. All conjuncts are proved, with no unfinished grant. -/
@[clause "18.30" 1]
theorem result_18_30_1_L514
    {C T Lambda : Type*} {n : ℕ} [Fintype C] [Fintype T] [Fintype Lambda]
    (d : MindDriftData C n T Lambda) (H : ℝ≥0)
    {Omega : Type*} [MeasurableSpace Omega] {N : ℕ} (hN : 2 ≤ N)
    {zeta : ℝ} (hzet : 0 < zeta) (hzet1 : zeta < 1)
    (G : EquationGround Omega (Fin N × Source)) (hG : CompletedEquationGround G) :
    ActualComparison d H ∧ TimingLaw H ∧ MatchedReadLaw d H ∧
      ReceiptStatistics ∧ PopulationReceipts N zeta G hG :=
  ⟨actual_comparison d H,timing_law H,matched_read_law d H,receipt_statistics,
    complete_population_receipts hN hzet hzet1 G hG⟩

/-- 18.30.2; L514. P: finite C,n,T,Lambda, arbitrary admitted drift d and
nonnegative H. E: ActualComparison universally consumes two actual IIIHistory
objects with their own inputs, focus, full moving states, entering values,
all kinds/rates and original aggregate drivers. W2.1 requires no matching and
allows every response. At identity response, physical coefficient regularity
and integrable actual forcing give W2.2 with the full finite content matrix,
two-sided invertible AC fundamental pair, original aggregate left sums and
the signed declared read. An adapted continuous actual state and monotone
filtration imply adaptation of both matrices, independently of the selection
of their unique solutions. The integrand is the inverse at the current date;
the terminal factor is outside. No original source type or row is restricted:
source-admitted countable square-summable rows enter through their actual
aggregate innovation. This consumes the given continuation equations and
asserts no universal GW1 existence or cancellation of state-dependent noise.
U: none. -/
@[clause "18.30" 2]
theorem result_18_30_2_L514
    {C T Lambda : Type*} {n : ℕ} [Fintype C] [Fintype T] [Fintype Lambda]
    (d : MindDriftData C n T Lambda) (H : ℝ≥0) : ActualComparison d H :=
  actual_comparison d H

/-- 18.30.3; L514. P: finite C,n,T,Lambda, drift d and nonnegative H.
E: TimingLaw quantifies every AC scalar weight and integrable equal-total
transfer with nonpositive cumulative change. Nondecreasing weight is exactly
the condition for all weak timing improvements; a nonmonotone weight has an
equal-area countertransfer with positive common baseline 2. The exact signed
integral gives size and strict positive-measure overlap. Both arms' complete
mismatch bounds are added for either native sign. MatchedReadLaw derives that
scalar representation from actual identity-response III histories, full
cross-content kernels, matched transported entering and innovation terms,
and separate matched signed kernels/deliveries of all other kinds/horizons,
including cost. It does not infer matching from equal totals or shared noise.
The one-content W2.4 exponent is derived from the transport coefficient, its
undivided derivative remains valid at zero presence, and the logarithmic
derivative is used only for positive eta/presence. Reward and cost keep their
own learning rates and signs; no universal recency or variance claim follows.
U: none. -/
@[clause "18.30" 3]
theorem result_18_30_3_L514
    {C T Lambda : Type*} {n : ℕ} [Fintype C] [Fintype T] [Fintype Lambda]
    (d : MindDriftData C n T Lambda) (H : ℝ≥0) : TimingLaw H ∧ MatchedReadLaw d H :=
  ⟨timing_law H,matched_read_law d H⟩

/-- 18.30.4; L514. P: any measurable Omega and completed original Brownian
ground G/hG for a finite N-person population. E: hN is N>=2 and hzet/hzet1 give
0<zeta<1. A literal admitted four-content, two-kind, unit-horizon W0 family
with J_star=4/5, positive epsilon/gamma and all 28 original innovation
coordinates is constructed. Finite ten-multiple b training, washout and a
training precede those positive parameter choices; both II writers, all III
banks, traces, nonconstant gain, reflection and every native focus/act/return
remain. One event has failure at most 56*N*exp(-bStar^2/(2*H*epsilon^2))<=zeta
through preparation, endpoint act and its causal packet, H=S+11. The arms
share their actual acquired state and both histories through S. The actual
S act opens their ten-unit streams; no V act intervenes. Main coordinate
error is <1/1000. The three approval intervals are steady (0.13116,0.13918),
late good (0.35859,0.36660), late bad (-0.09627,-0.08826), with both directed
steady changes >0.219 and good minus bad >0.446, simultaneously for everyone.
All endpoint acts retain a, including negative-approval bad-last, and open
their label-specific positive returned input. ReceiptStatistics proves total
5, mean 1/2, variable variance 9/100, steady variance 0 and common cost 1/100,
and integrates III's reward kernel to the shifts plus/minus
(3/4)*(1-exp(-4/5))^2. No independence, successful corridor, response record,
acquired state or event mass is assumed. Numerical scope is this W0 family.
U: none. -/
@[clause "18.30" 4]
theorem result_18_30_4_L514
    {Omega : Type*} [MeasurableSpace Omega] {N : ℕ} (hN : 2 ≤ N)
    {zeta : ℝ} (hzet : 0 < zeta) (hzet1 : zeta < 1)
    (G : EquationGround Omega (Fin N × Source)) (hG : CompletedEquationGround G) :
    ReceiptStatistics ∧ PopulationReceipts N zeta G hG :=
  ⟨receipt_statistics,complete_population_receipts hN hzet hzet1 G hG⟩

end
end MindFormal


namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- 18.20.1; L520. P: the same public record and known measurable copies;
the conditional decision fixes beliefs, feasible actions and payoffs, and its
optimum is unique. E: the separately specified MK16.4 preparation, completed
original ground and 0<ε≤10⁻⁷. InformationOutcome proves the sigma-field and
unique-optimum invariance. MovingFamily constructs the physical thirteen-content
counterpair: opposite qualified next acts, cue retention/loss and executed
purchase, with one original event and its full law. Known copies change the
physical carrier inputs. No mediation, acquisition, human-effect, herding or
equilibrium conclusion is asserted. U: none; admission/event/returns are proved. -/
@[clause "18.20" 1]
theorem result_18_20_1_L520 {Ω Z Y Action : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace Y]
    (record : Ω → Z) (copy : Z → Y) (hc : Measurable copy)
    (A : Set Action) (payoff : Action → Ω → ℝ)
    (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1/10000000)
    (G : EquationGround Ω RedundantPrice.Coord) (hG : CompletedEquationGround G) :
    RedundantPrice.InformationOutcome G.μ record copy A payoff ∧
      RedundantPrice.MovingFamily ε hε G hG :=
  ⟨RedundantPrice.information_outcome G.μ record copy hc A payoff,
    RedundantPrice.moving_family ε hε hsmall G hG⟩

/-- 18.20.2; L520. P: an admitted complete I--III/D4 learning reference.
E: affine endpoint values, fixed support numerators and full pool P0+L>0;
(3.1) uses equal entering activities, positive target branches, refusing excess
d>0, accepting value advantage V>0, ν>0, H≥0 and L≥0. LoadOutcome includes
the exact formula/strict iff, derivative (positive for H>0, zero for H=0),
opposed roles, actual clipping and unequal-start correction. It derives the
held curve from the verified reference equation. Changed supports or values
require their complete residual; this is not MK16.4's exact feedback curve.
U: none; a verified reference is the source's explicit comparison premise. -/
@[clause "18.20" 2]
theorem result_18_20_2_L520 {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0} (R : LearningReference d H) :
    RedundantPrice.LoadOutcome R := RedundantPrice.load_outcome R

/-- 18.20.3; L520. P: any admitted complete verified learning reference.
E: the separately specified private-cue constant transformed numerator and
complete held pool. AwarenessOutcome proves (3.2) with the entering activity
and actual positive part, equality at alpha and the strict absence branch.
Its independent cue-error transfer is included; native activity and complete
clock/score certificates are discharged in .4, and the moving case in .5.
There is no assertion that awareness loss alone determines an act. U: none. -/
@[clause "18.20" 3]
theorem result_18_20_3_L520 {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0} (R : LearningReference d H) :
    RedundantPrice.AwarenessOutcome R := RedundantPrice.awareness_outcome R

/-- 18.20.4; L520. P: arbitrary source-admitted original aggregate continuous
innovations and complete causal native histories, with finite state dimensions;
no finite original-source index or independence restriction is introduced.
E: TransferCertificate contains full all-state/all-input/all-mode coefficient
and normalized-pool comparisons, raw innovation allowances and their one bill,
initial affine value residuals, actual releases and reference qualification/rival
margins. TransferOutcome DERIVES closure, every II/III/trace/activity error,
2Ex+Ev, separate cue error, whole first-hit windows, finite-priority ties and
clipped random-reference probability bounds, keeping the thin strip. A desired
actual bound, winner, successful event or law is not a certificate field.
U: none; the literal primitive certificate remains an explicit source premise. -/
@[clause "18.20" 4]
theorem result_18_20_4_L520 {Ω : Type*} [MeasurableSpace Ω]
    {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {R : Ω → PhysicalGlobalData N n T Λ} {H : ℝ} {k : ℕ}
    {a d : Fin N} {r : Ω → ℝ}
    (P : RedundantPrice.TransferCertificate μ R H k a d r) :
    RedundantPrice.TransferOutcome P := RedundantPrice.transfer_completion P

/-- 18.20.5; L520. P: MK16.4's explicitly calibrated thirteen-content,
two-value, one-trace preparation and completed original ground. E: every
0<ε≤10⁻⁷. MovingFamily proves C1--C3, all208 positive ε² innovation coordinates,
the nonzero cue link and its actual positive 761/5000 unscaled write, actual IV
focus/III write/V start and H release, all-moving closure, six rational margins,
qualified refusal/purchase, funded reserved-unit execution and the same strict-
past-action primary returns on the continuing physical path. The measurable
joint event costs 416 exp(-1/(6ε²)) once through H; marginal purchases have a
strict gap≥1-2failure. Later returns do not extend the paid state test. This
shared compatible case adds no 18.21 tag and no acquisition or mediation claim.
U: none; no native answer, enclosure, event price or feasibility is assumed. -/
@[clause "18.20" 5]
theorem result_18_20_5_L520 {Ω : Type*} [MeasurableSpace Ω]
    (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1/10000000)
    (G : EquationGround Ω RedundantPrice.Coord) (hG : CompletedEquationGround G) :
    RedundantPrice.MovingFamily ε hε G hG :=
  RedundantPrice.moving_family ε hε hsmall G hG

end
end MindFormal
