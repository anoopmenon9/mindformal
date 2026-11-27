import MindFormal.Chapters.Ch18.Patterns
import MindFormal.Chapters.Ch18.PatternJacobian
import MindFormal.Chapters.Ch18.PatternChoices
import MindFormal.Chapters.Ch18.PatternCells
import MindFormal.Chapters.Ch18.Patience
import MindFormal.Run.SupportHistory
import MindFormal.Equations.AwarenessBudget
import MindFormal.Chapters.Ch18.TippingBar
import MindFormal.Chapters.Ch18.Tipping
import MindFormal.Chapters.Ch18.PreparedLoadCore
import MindFormal.Chapters.Ch18.PreparedLoad
import MindFormal.Chapters.Ch18.NativeRegions
import MindFormal.Chapters.Ch18.MonotoneBounds
import MindFormal.Chapters.Ch18.MarkError
import MindFormal.Chapters.Ch18.Feedforward
import MindFormal.Chapters.Ch18.Chain
import MindFormal.Chapters.Ch18.Capacity
import MindFormal.Run.OwnBox
import MindFormal.Run.CompletedTraceBalance
import MindFormal.Run.CompletedNativeResponse
import MindFormal.Run.ComparisonCertificate
import MindFormal.Example.ReadWitness
import MindFormal.Chapters.Ch18.SettledReads
import MindFormal.Chapters.Ch18.SameObject
import MindFormal.Chapters.Ch18.ReadNoise
import MindFormal.Chapters.Ch18.PreparedLogic
import MindFormal.Chapters.Ch18.NoiseBudget
import MindFormal.Chapters.Ch18.FourReads
import MindFormal.Chapters.Ch18.CommonLoad
import MindFormal.Chapters.Ch17.NativeSettledBalance
import MindFormal.Chapters.Ch15.Writes
import MindFormal.Chapters.Ch15.Directions
import MindFormal.Chapters.Ch12.Writers
import MindFormal.Chapters.Ch07.CoupledRecall
import MindTag
import MindFormal.Chapters.Ch18.TaskPreparations.CheckingStandards
import MindFormal.Chapters.Ch18.TaskPreparations.DesignTests
import MindFormal.Example.TaskPreparations.LearnerReports
import MindFormal.Example.TaskPreparations.DetectionFalseAlarms
import MindFormal.Example.TaskPreparations.SourceChecks
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Chapter 18: L33 restatements of existing proofs. Clause tags await the independent read. -/
namespace MindFormal
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
universe u_1 u_2 u_3 u_4 u_5 u_6 u_7 u_8 u_9 u_10 u_11 u_12 u_13 u_14 u_15 u_16 u_17 u_18 u_19 u_20

/-- 19.22; ORDER L33. P: E is an admitted own-noise experiment at the ordinary floor; all protocol
times, ports, units and meanings are fixed before its draw. P: B fixes the finite battery and
its question instruments; omega and w select a draw/protocol. The triple is exactly the original
awareness, likelihood and first-record read; no reduction to current support is claimed. Named
parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`,
`_inst_3`, `A`, `C`, `_inst_4`, `B`, `E`, `w`, `ω`. Existing source:
FourReads.battery_own_reads. -/
@[clause "19.22" 1]
theorem result_19_22_battery_own_reads
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] {A : Type u_5}
      {C : Type u_6} [_inst_4 : Fintype C] (B : MindFormal.FourReads.Battery N A C)
      (E : List (Fin N) → MindFormal.StateExperiment Ω N n T Λ J) (w : List (Fin N)) (ω : Ω) :
    B.read ((E w).supportHistory ω).x (fun (k : ℕ) => (E w).supportRecord (B.time w) Bool.false k ω) w =
        (fun (i : Fin N) => i ∈ (E w).aware ω (B.time w).toReal B.bar, fun (i : Fin N) =>
          ((E w).supportHistory ω).x (B.time w).toReal i / B.unit,
          Option.map Prod.snd ((((E w).supportHistory ω).native (B.time w).toReal Bool.false).search (OfNat.ofNat 0)).event) :=
  @MindFormal.FourReads.battery_own_reads Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 A C _inst_4 B E w ω

/-- 19.22; ORDER L33. P: E is an admitted own-noise experiment at the ordinary floor; all protocol
times, ports, units and meanings are fixed before its draw. E: S contains only currently
positive targets. The equality and strict bound concern targets, not the delayed noisy activity
sum. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`,
`_inst_2`, `_inst_3`, `E`, `ω`, `t`, `S`, `active`. Existing source:
FourReads.positive_share_budget_own. -/
@[clause "19.22" 2]
theorem result_19_22_positive_share_budget_own
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ) (S : Finset (Fin N))
      (active : ∀ i ∈ S, OfNat.ofNat 0 < (E.supportHistory ω).target i t) :
    ∑ i ∈ S, (E.mind.activity.g + (E.supportHistory ω).target i t) =
          (∑ i ∈ S, (E.supportHistory ω).J t i) / MindFormal.pool E.mind.activity.σ ((E.supportHistory ω).J t) ∧
        ∑ i ∈ S, (E.mind.activity.g + (E.supportHistory ω).target i t) < OfNat.ofNat 1 :=
  @MindFormal.FourReads.positive_share_budget_own Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω t S active

/-- 19.22; ORDER L33. P: E is an admitted own-noise experiment at the ordinary floor; all protocol
times, ports, units and meanings are fixed before its draw. E: S contains only currently
positive targets. The equality and strict bound concern targets, not the delayed noisy activity
sum. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`,
`_inst_2`, `_inst_3`, `E`, `ω`, `t`, `S`, `active`. Existing source:
FourReads.positive_share_budget_own. -/
@[clause "19.22" 3]
theorem result_19_22_strict_share_budget
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ) (S : Finset (Fin N))
      (active : ∀ i ∈ S, OfNat.ofNat 0 < (E.supportHistory ω).target i t) :
    ∑ i ∈ S, (E.mind.activity.g + (E.supportHistory ω).target i t) =
          (∑ i ∈ S, (E.supportHistory ω).J t i) / MindFormal.pool E.mind.activity.σ ((E.supportHistory ω).J t) ∧
        ∑ i ∈ S, (E.mind.activity.g + (E.supportHistory ω).target i t) < OfNat.ofNat 1 :=
  @MindFormal.FourReads.positive_share_budget_own Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω t S active

/-- 19.22; ORDER L33. P: z,other,g are the deterministic varied arguments, dz,doprime,dg their rates
and t the comparison point. E: hz,ho,hg give their derivatives, hP a nonzero denominator and
hpos the positive branch. This is a coefficient variation, not an Ito time derivative. Named
parameters and hypotheses: `z`, `other`, `g`, `dz`, `do'`, `dg`, `t`, `hz`, `ho`, `hg`, `hP`,
`active`. Existing source: LoadRegions.clipped_target_derivative. -/
@[clause "19.22" 4]
theorem result_19_22_clipped_target_derivative
    {z other g : ℝ → ℝ} {dz do' dg t : ℝ} (hz : HasDerivAt z dz t)
      (ho : HasDerivAt other do' t) (hg : HasDerivAt g dg t) (hP : z t + other t ≠ OfNat.ofNat 0)
      (active : OfNat.ofNat 0 < z t / (z t + other t) - g t) :
    HasDerivAt (fun (s : ℝ) => Max.max (z s / (z s + other s) - g s) (OfNat.ofNat 0))
        ((other t * dz - z t * do') / (z t + other t) ^ OfNat.ofNat 2 - dg) t :=
  @MindFormal.LoadRegions.clipped_target_derivative z other g dz do' dg t hz ho hg hP active

/-- 19.22; ORDER L33. P: E is an admitted own-noise experiment at the ordinary floor; all protocol
times, ports, units and meanings are fixed before its draw. P: omega,i and times select the
incoming row. E: the displayed nonnegative time/domain holds permit the integral. The original
complete relation drift and own innovation are retained. Named parameters and hypotheses: `Ω`,
`_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`, `t`, `ht`, `i`,
`j`. Existing source: Judgment.row_accounting_own. -/
@[clause "19.22" 5]
theorem result_19_22_row_accounting_own
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ) (ht : OfNat.ofNat 0 ≤ t) (i j : Fin N) :
    have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
      G.W t i j - G.W (OfNat.ofNat 0) i j =
        (∫ (s : ℝ) in OfNat.ofNat 0..t,
            MindFormal.currentGain G.data (G.input s) (DFunLike.coe G.state s) *
              (G.p s j * ((OfNat.ofNat 1 - G.data.β) * G.e s i + G.data.β * G.x s i) -
                ((OfNat.ofNat 1 - G.data.β) * G.p s j * ∑ l : Fin N, G.x s l * G.W s i l +
                  G.data.β * G.x s i * G.W s i j))) +
          DFunLike.coe G.driver t.toNNReal (Sum.inl (i, j)) :=
  @MindFormal.Judgment.row_accounting_own Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω t ht i j

/-- 19.22; ORDER L33. P: E is an admitted own-noise experiment at the ordinary floor; all protocol
times, ports, units and meanings are fixed before its draw. P: omega,i,b,a and times select the
value element. E: the displayed nonnegative time/domain holds permit the integral. No common
sign or equal kind rate is assumed. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`,
`T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`, `t`, `ht`, `i`, `b`, `a`. Existing
source: Judgment.value_accounting_own. -/
@[clause "19.22" 6]
theorem result_19_22_value_accounting_own
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ) (ht : OfNat.ofNat 0 ≤ t) (i : Fin N) (b : Fin n) (a : T) :
    have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
      G.v t i b a - G.v (OfNat.ofNat 0) i b a =
          (∫ (s : ℝ) in OfNat.ofNat 0..t,
              G.p s i * G.data.η b *
                G.data.response
                  (fun (b' : Fin n) =>
                    G.data.reward (G.input s) b' + ∑ j : Fin N, (G.dp s j - G.p s j / G.data.τ a) * G.v s j b' a)
                  b) +
            DFunLike.coe G.driver t.toNNReal (Sum.inr (Sum.inr (Sum.inl (i, b, a)))) ∧
        G.dp t i = ∑ l : Λ, G.data.presenceDerivative (G.r t i) l * G.data.rate l * (G.x t i - G.r t i l) :=
  @MindFormal.Judgment.value_accounting_own Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω t ht i b a

/-- 19.22; ORDER L33. P: E is an admitted own-noise experiment at the ordinary floor; all protocol
times, ports, units and meanings are fixed before its draw. P: omega,t0,t1,i,j,b,a select the
complete coordinates. E: h0,h01 order the interval. The conjunction additionally states both
complete own-noise writer integrals; its D4 conjunct supplies the presence derivative. Named
parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`,
`_inst_3`, `E`, `ω`, `t0`, `t1`, `h0`, `h01`, `i`, `j`, `b`, `a`. Existing source:
Transactions.offer_writes_own. -/
@[clause "19.22" 7]
theorem result_19_22_presence_writers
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

/-- 19.22; ORDER L33. P: d,u,q,s,i are comparison drift data, input, pulse, state and receiver. E:
beta lies strictly between zero and one, the receiver is active and the presence load is
nonnegative. This is exactly the noise-free constant-state comparison, not a stationary noisy
path identity. Named parameters and hypotheses: `N`, `n`, `T`, `Λ`, `d`, `u`, `q`, `s`, `i`,
`hβ`, `hβ1`, `hx`, `hS`. Existing source: FourReads.balanced_active_row. -/
@[clause "19.22" 8]
theorem result_19_22_balanced_active_row
    {N n : ℕ} {T : Type u_1} {Λ : Type u_2}
      (d : MindFormal.MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ) (s : MindFormal.MindState (Fin N) n T Λ) (i : Fin N)
      (hβ : OfNat.ofNat 0 < d.β) (hβ1 : d.β < OfNat.ofNat 1) (hx : OfNat.ofNat 0 < MindFormal.mindActivity s i)
      (hS : OfNat.ofNat 0 ≤ MindFormal.presenceLoad d s) :
    (∀ (j : Fin N), MindFormal.structuralBracket d u q s i j = OfNat.ofNat 0) ↔
        ∀ (j : Fin N),
          MindFormal.mindRelation s i j =
            ((OfNat.ofNat 1 - d.β) * d.drive (u i) (q i) (MindFormal.mindValue s i) + d.β * MindFormal.mindActivity s i) /
                (d.β * MindFormal.mindActivity s i + (OfNat.ofNat 1 - d.β) * MindFormal.presenceLoad d s) *
              d.presence (MindFormal.mindTrace s j) :=
  @MindFormal.FourReads.balanced_active_row N n T Λ d u q s i hβ hβ1 hx hS

/-- 19.22; ORDER L33. P: d,u,q,s,i fix the constant-state comparison. E: beta is below one and
receiver activity is zero. The equivalence retains the complete row; it asserts no pointwise
stationary noisy balance. Named parameters and hypotheses: `N`, `n`, `T`, `Λ`, `d`, `u`, `q`,
`s`, `i`, `hβ`, `hx`. Existing source: FourReads.balanced_inactive_row. -/
@[clause "19.22" 9]
theorem result_19_22_balanced_inactive_row
    {N n : ℕ} {T : Type u_1} {Λ : Type u_2}
      (d : MindFormal.MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ) (s : MindFormal.MindState (Fin N) n T Λ) (i : Fin N)
      (hβ : d.β < OfNat.ofNat 1) (hx : MindFormal.mindActivity s i = OfNat.ofNat 0) :
    (∀ (j : Fin N), MindFormal.structuralBracket d u q s i j = OfNat.ofNat 0) ↔
        (∀ (j : Fin N), d.presence (MindFormal.mindTrace s j) = OfNat.ofNat 0) ∨
          ∑ l : Fin N, MindFormal.mindRelation s i l * MindFormal.mindActivity s l =
            d.drive (u i) (q i) (MindFormal.mindValue s i) :=
  @MindFormal.FourReads.balanced_inactive_row N n T Λ d u q s i hβ hx

/-- 19.22; ORDER L33. P: d,u,q,s,i,b,tau are the named comparison data and coordinate. E: all
presence rates vanish, tau and the selected value rate are nonzero, presence is nonzero and the
response vanishes only at zero. These are the entry's constant-state comparison holds. Named
parameters and hypotheses: `N`, `n`, `T`, `Λ`, `_inst`, `d`, `u`, `q`, `s`, `a`, `i`, `hrate`,
`hτ`, `hp`, `hη`, `hz`. Existing source: FourReads.balanced_forecast. -/
@[clause "19.22" 10]
theorem result_19_22_balanced_forecast
    {N n : ℕ} {T : Type u_1} {Λ : Type u_2} [_inst : Fintype Λ]
      (d : MindFormal.MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ) (s : MindFormal.MindState (Fin N) n T Λ) (a : T)
      (i : Fin N) (hrate : ∀ (j : Fin N), MindFormal.assembledPresenceRate d s j = OfNat.ofNat 0)
      (hτ : d.τ a ≠ OfNat.ofNat 0) (hp : OfNat.ofNat 0 < d.presence (MindFormal.mindTrace s i))
      (hη : ∀ (b : Fin n), d.η b ≠ OfNat.ofNat 0)
      (hz : ∀ (z : Fin n → ℝ), d.response z = OfNat.ofNat 0 ↔ z = OfNat.ofNat 0) :
    (∀ (b : Fin n), MindFormal.assembledDrift d u q s (Sum.inr (Sum.inr (Sum.inl (i, b, a)))) = OfNat.ofNat 0) ↔
        ∀ (b : Fin n),
          ∑ j : Fin N, d.presence (MindFormal.mindTrace s j) * MindFormal.mindValue s j b a = d.τ a * d.reward u b :=
  @MindFormal.FourReads.balanced_forecast N n T Λ _inst d u q s a i hrate hτ hp hη hz

/-- 19.22; ORDER L33. P: W is the specified HomogeneousGroupWorld, with admitted members,
ConstantInstanceNoise, completed Brownian ground, starts, finite common menus and native
completion instruments. E: all displayed measurability, selected invariant/reached-law, moment
and positive free-mass conditions are the entry's settling holds. This is entry-only: constant
loading and this finite-source memory/restart world interface are narrower than the universal
causal-world Claim; dependent-menu transport is not supplied. The original
occupation/integrability identity is retained; invariance is not constructed here. Named
parameters and hypotheses: `Ω`, `A`, `_inst`, `_inst_1`, `_inst_2`, `N`, `n`, `T`, `Λ`,
`_inst_3`, `_inst_4`, `J`, `_inst_5`, `I`, `G`, `W`, `admission`, `constant`, `complete`,
`start`, `H`, `participants`, `π`, `_inst_extra_22`, `invariant`, `positive`, `a`, `i`, `j`,
`h0`, `hW`, `hC`, `hE`. Existing source:
HomogeneousGroupWorld.completed_relation_occupation_balance. -/
@[clause "19.22"]
theorem result_19_22_stationary_relation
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

/-- 19.22; ORDER L33. P: W is the specified HomogeneousGroupWorld, with admitted members,
ConstantInstanceNoise, completed Brownian ground, starts, finite common menus and native
completion instruments. E: all displayed measurability, selected invariant/reached-law, moment
and positive free-mass conditions are the entry's settling holds. This is entry-only: constant
loading and this finite-source memory/restart world interface are narrower than the universal
causal-world Claim; dependent-menu transport is not supplied. The original
occupation/integrability identity is retained; invariance is not constructed here. Named
parameters and hypotheses: `Ω`, `A`, `_inst`, `_inst_1`, `_inst_2`, `N`, `n`, `T`, `Λ`,
`_inst_3`, `_inst_4`, `J`, `_inst_5`, `I`, `G`, `W`, `admission`, `constant`, `complete`,
`start`, `H`, `participants`, `π`, `_inst_extra_22`, `invariant`, `positive`, `a`, `i`, `b`,
`t`, `h0`, `hf`. Existing source: HomogeneousGroupWorld.completed_value_occupation_balance. -/
@[clause "19.22"]
theorem result_19_22_stationary_value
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

/-- 19.22; ORDER L33. P: W is the specified HomogeneousGroupWorld, with admitted members,
ConstantInstanceNoise, completed Brownian ground, starts, finite common menus and native
completion instruments. E: all displayed measurability, selected invariant/reached-law, moment
and positive free-mass conditions are the entry's settling holds. This is entry-only: constant
loading and this finite-source memory/restart world interface are narrower than the universal
causal-world Claim; dependent-menu transport is not supplied. The original
occupation/integrability identity is retained; invariance is not constructed here. Named
parameters and hypotheses: `Ω`, `A`, `_inst`, `_inst_1`, `_inst_2`, `N`, `n`, `T`, `Λ`,
`_inst_3`, `_inst_4`, `J`, `_inst_5`, `I`, `G`, `W`, `admission`, `constant`, `complete`,
`start`, `H`, `participants`, `π`, `_inst_extra_22`, `invariant`, `positive`, `a`, `i`, `l`,
`h0`, `hx`, `hr`. Existing source: HomogeneousGroupWorld.completed_trace_occupation_balance. -/
@[clause "19.22"]
theorem result_19_22_stationary_trace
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

/-- 19.22; ORDER L33. P: W is the specified HomogeneousGroupWorld, with admitted members,
ConstantInstanceNoise, completed Brownian ground, starts, finite common menus and native
completion instruments. E: all displayed measurability, selected invariant/reached-law, moment
and positive free-mass conditions are the entry's settling holds. This is entry-only: constant
loading and this finite-source memory/restart world interface are narrower than the universal
causal-world Claim; dependent-menu transport is not supplied. The numerator and positive free
denominator belong to the same completed native instrument. Named parameters and hypotheses:
`Ω`, `A`, `_inst`, `_inst_1`, `_inst_2`, `_inst_3`, `N`, `n`, `T`, `Λ`, `_inst_4`, `_inst_5`,
`J`, `_inst_6`, `I`, `G`, `W`, `admission`, `constant`, `complete`, `start`, `C`, `D`,
`_inst_7`, `_inst_8`, `_inst_9`, `_inst_10`, `preparation`, `H`, `participants`, `free`,
`feedback`, `hf`, `hd`, `decode`, `nullRecord`, `r`, `s`. Existing source:
FourReads.settled_joint_ratio. -/
@[clause "19.22"]
theorem result_19_22_settled_joint_ratio
    {Ω : Type u_1} {A : Type u_2} [_inst : MeasurableSpace Ω]
      [_inst_1 : Fintype A] [_inst_2 : Nonempty A] [_inst_3 : DecidableEq A] {N n : A → ℕ} {T : A → Type u_3}
      {Λ : A → Type u_4} [_inst_4 : (a : A) → Fintype (T a)] [_inst_5 : (a : A) → Fintype (Λ a)] {J : Type u_5}
      [_inst_6 : Fintype J] {I : (a : A) → MindFormal.EquationInstance (N a) (n a) (T a) (Λ a) J}
      {G : MindFormal.EquationGround Ω J} (W : MindFormal.HomogeneousGroupWorld I G)
      (admission : ∀ (a : A), MindFormal.InstanceAdmission (I a))
      (constant : (a : A) → MindFormal.ConstantInstanceNoise (I a)) (complete : MindFormal.CompletedEquationGround G)
      (start : (a : A) → MindFormal.EquationStart G (N a) (n a) (T a) (Λ a)) {C : Type u_6} {D : Type u_7}
      [_inst_7 : DecidableEq C] [_inst_8 : Fintype D] [_inst_9 : MeasurableSpace D] [_inst_10 : MeasurableSingletonClass D]
      (preparation : MindFormal.GroupPreparation G) (H : NNReal) (participants : List A)
      (free : (W.program admission constant complete start H).Record × NNReal → Bool)
      (feedback : (W.program admission constant complete start H).Record × NNReal → A → D) (hf : Measurable free)
      (hd : Measurable feedback) (decode : (a : A) → Fin (N a) → Option C) (nullRecord : D)
      (r :
        W.ReachedStage admission constant complete start preparation H participants
          (MindFormal.FourReads.completedMark W admission constant complete start H free feedback)
          (MindFormal.FourReads.completedMark_measurable W admission constant complete start H free feedback hf hd)
          (MindFormal.FourReads.nativeInstrument decode nullRecord))
      (s : A → Option C) :
    (W.reachedStage admission constant complete start r).joint s =
        MindFormal.KernelPoisson.freeRatio r.law
          (W.completedMarkRow admission constant complete start H (MindFormal.CompletionMenu.fixed participants)
            (MindFormal.FourReads.completedMark W admission constant complete start H free feedback)
            fun (z : MindFormal.FourReads.NativeMark A N D) =>
            z.1 && Decidable.decide ((MindFormal.FourReads.nativeInstrument decode nullRecord).act z = s))
          (W.completedMarkRow admission constant complete start H (MindFormal.CompletionMenu.fixed participants)
            (MindFormal.FourReads.completedMark W admission constant complete start H free feedback) Prod.fst) :=
  @MindFormal.FourReads.settled_joint_ratio Ω A _inst _inst_1 _inst_2 _inst_3 N n T Λ _inst_4 _inst_5 J _inst_6 I G W admission constant complete start C D _inst_7 _inst_8 _inst_9 _inst_10 preparation H participants free feedback hf hd decode nullRecord r s

/-- 19.22; ORDER L33. P: W is the specified HomogeneousGroupWorld, with admitted members,
ConstantInstanceNoise, completed Brownian ground, starts, finite common menus and native
completion instruments. E: all displayed measurability, selected invariant/reached-law, moment
and positive free-mass conditions are the entry's settling holds. This is entry-only: constant
loading and this finite-source memory/restart world interface are narrower than the universal
causal-world Claim; dependent-menu transport is not supplied. P: two presentations use common
full-state coordinates and fixed mark/free reads. E: the baseline positive block minorization
and both selected invariant laws are named. The response is derived by the existing Poisson
identity. Named parameters and hypotheses: `Ω`, `A`, `_inst`, `_inst_1`, `_inst_2`, `N`, `n`,
`T`, `Λ`, `_inst_3`, `_inst_4`, `J`, `_inst_5`, `G`, `X`, `R`, `C`, `_inst_6`, `_inst_7`,
`_inst_8`, `_inst_9`, `_inst_10`, `M`, `M'`, `mark`, `hm`, `mark'`, `hm'`, `ok`, `read`, `c`,
`ν`, `_inst_extra_30`, `ε`, `hε`, `positiveε`, `m`, `hmixing`, `minor`, `π`, `π'`, `_inst_12`,
`_inst_13`, `invariant`, `invariant'`, `positive`, `positive'`. Existing source:
CompletedPresentation.price_difference. -/
@[clause "19.22"]
theorem result_19_22_settled_response
    {Ω : Type u_1} {A : Type u_2} [_inst : MeasurableSpace Ω]
      [_inst_1 : Fintype A] [_inst_2 : Nonempty A] {N n : A → ℕ} {T : A → Type u_3} {Λ : A → Type u_4}
      [_inst_3 : (a : A) → Fintype (T a)] [_inst_4 : (a : A) → Fintype (Λ a)] {J : Type u_5} [_inst_5 : Fintype J]
      {G : MindFormal.EquationGround Ω J} {X : Type u_6} {R : Type u_7} {C : Type u_8} [_inst_6 : MeasurableSpace X]
      [_inst_7 : Fintype R] [_inst_8 : MeasurableSpace R] [_inst_9 : MeasurableSingletonClass R] [_inst_10 : DecidableEq C]
      (M M' : MindFormal.CompletedPresentation (A := A) (N := N) (n := n) (T := T) (Λ := Λ) (G := G) X) (mark : M.Record → R) (hm : Measurable mark) (mark' : M'.Record → R)
      (hm' : Measurable mark') (ok : R → Bool) (read : R → C) (c : C) (ν : MeasureTheory.Measure X)
      [_inst_extra_30 : MeasureTheory.IsProbabilityMeasure ν] (ε : ENNReal) (hε : ε ≤ OfNat.ofNat 1) (positiveε : ε ≠ OfNat.ofNat 0) (m : ℕ)
      (hmixing : OfNat.ofNat 0 < m)
      (minor : ∀ (x : X), ε • ν ≤ DFunLike.coe (MindFormal.MinorizedInvariant.power M.kernel m) x)
      (π π' : MeasureTheory.Measure X) [_inst_12 : MeasureTheory.IsProbabilityMeasure π]
      [_inst_13 : MeasureTheory.IsProbabilityMeasure π'] (invariant : π.bind (DFunLike.coe M.kernel) = π)
      (invariant' : π'.bind (DFunLike.coe M'.kernel) = π') (positive : OfNat.ofNat 0 < ∫ (x : X), M.row mark ok x ∂π)
      (positive' : OfNat.ofNat 0 < ∫ (x : X), M'.row mark' ok x ∂π') :
    have μ : ℝ := (M.markedLaw π mark hm).price ok read c;
      have g : X → ℝ := M.row mark fun (r : R) => ok r && Decidable.decide (read r = c);
      have g' : X → ℝ := M'.row mark' fun (r : R) => ok r && Decidable.decide (read r = c);
      have H : (x : X) → ℝ := MindFormal.KernelPoisson.solution M.kernel fun (x : X) => g x - μ * M.row mark ok x;
      (M'.markedLaw π' mark' hm').price ok read c - μ =
        (∫ (x : X),
            g' x - g x - μ * (M'.row mark' ok x - M.row mark ok x) +
              (∫ (y : X), H y ∂DFunLike.coe M'.kernel x - ∫ (y : X), H y ∂DFunLike.coe M.kernel x) ∂π') /
          ∫ (x : X), M'.row mark' ok x ∂π' :=
  @MindFormal.CompletedPresentation.price_difference Ω A _inst _inst_1 _inst_2 N n T Λ _inst_3 _inst_4 J _inst_5 G X R C _inst_6 _inst_7 _inst_8 _inst_9 _inst_10 M M' mark hm mark' hm' ok read c ν _inst_extra_30 ε hε positiveε m hmixing minor π π' _inst_12 _inst_13 invariant invariant' positive positive'

/-- 19.22; ORDER L33. P: E is an admitted own-noise experiment at the ordinary floor; all protocol
times, ports, units and meanings are fixed before its draw. P: annotation, finite words/ports
and chosen times are declared; E: bounded places every read inside its own experiment horizon.
Majority ties are off, and the conclusion is restricted to this declared battery. Named
parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`,
`_inst_3`, `A`, `C`, `_inst_4`, `B`, `E`, `bounded`. Existing source:
FourReads.majority_annotation_iff. -/
@[clause "19.22" 16]
theorem result_19_22_majority_annotation_iff
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] {A : Type u_5}
      {C : Type u_6} [_inst_4 : Fintype C] (B : MindFormal.FourReads.Battery N A C)
      (E : List (Fin N) → MindFormal.StateExperiment Ω N n T Λ J)
      (bounded : ∀ (w : List (Fin N)), B.time w ≤ (E w).horizon) :
    (∀ w ∈ B.words,
          ∀ i ∈ B.conclusions,
            MindFormal.Logic.Majority (MindFormal.Logic.verdictProbability E (B.readTimes E bounded) B.bar) w i ↔
              B.annotation w i = Bool.true) ↔
        ∀ w ∈ B.words,
          ∀ i ∈ B.conclusions,
            (B.annotation w i = Bool.true →
                OfNat.ofNat 1 / OfNat.ofNat 2 < MindFormal.Logic.verdictProbability E (B.readTimes E bounded) B.bar w i) ∧
              (B.annotation w i = Bool.false →
                MindFormal.Logic.verdictProbability E (B.readTimes E bounded) B.bar w i ≤ OfNat.ofNat 1 / OfNat.ofNat 2) :=
  @MindFormal.FourReads.majority_annotation_iff Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 A C _inst_4 B E bounded

/-- 19.22; ORDER L33. P: E is an admitted own-noise experiment at the ordinary floor; all protocol
times, ports, units and meanings are fixed before its draw. P: atoms and positive chi specify
the exhaustive read at omega,t. Nonnegativity is derived from the original ordinary-floor run;
the equality is the test rather than a premise. Named parameters and hypotheses: `Ω`, `_inst`,
`N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`, `C`, `_inst_4`, `atom`, `χ`,
`hχ`, `t`. Existing source: FourReads.probability_own_iff. -/
@[clause "19.22" 17]
theorem result_19_22_probability_own_iff
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) {C : Type u_5} [_inst_4 : Fintype C] (atom : C → Fin N) {χ : ℝ}
      (hχ : OfNat.ofNat 0 < χ) (t : ℝ) :
    (MindFormal.FiniteDecision.Probability fun (a : C) =>
          MindFormal.FourReads.likelihood (E.supportHistory ω).x χ t (atom a)) ↔
        ∑ a : C, (E.supportHistory ω).x t (atom a) = χ :=
  @MindFormal.FourReads.probability_own_iff Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω C _inst_4 atom χ hχ t

/-- 19.22; ORDER L33. P: E is an admitted own-noise experiment at the ordinary floor; all protocol
times, ports, units and meanings are fixed before its draw. P: atom map, frequencies, chi and t
specify the test. E: hchi is positive. No calibration is supplied and no external frequency is a
drive. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`,
`_inst_2`, `_inst_3`, `E`, `ω`, `C`, `atom`, `χ`, `hχ`, `t`, `p`. Existing source:
FourReads.calibration_own_iff. -/
@[clause "19.22" 18]
theorem result_19_22_calibration_own_iff
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) {C : Type u_5} (atom : C → Fin N) {χ : ℝ}
      (hχ : OfNat.ofNat 0 < χ) (t : ℝ) (p : C → ℝ) :
    (∀ (a : C), MindFormal.FourReads.likelihood (E.supportHistory ω).x χ t (atom a) = p a) ↔
        ∀ (a : C), (E.supportHistory ω).x t (atom a) = χ * p a :=
  @MindFormal.FourReads.calibration_own_iff Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω C atom χ hχ t p

/-- 19.22; ORDER L33. P: x is the common activity history, chi the reporting unit, t the read, atoms
the declared members and named the union port. E: hchi is positive. This is a fixed-unit
algebraic equivalence, retaining any mismatch as a failed test. Named parameters and hypotheses:
`N`, `x`, `χ`, `hχ`, `t`, `S`, `named`. Existing source: FourReads.named_union_iff. -/
@[clause "19.22" 19]
theorem result_19_22_named_union_iff
    {N : ℕ} (x : ℝ → Fin N → ℝ) {χ : ℝ} (hχ : OfNat.ofNat 0 < χ) (t : ℝ)
      (S : Finset (Fin N)) (named : Fin N) :
    MindFormal.FourReads.likelihood x χ t named = ∑ i ∈ S, MindFormal.FourReads.likelihood x χ t i ↔
        x t named = ∑ i ∈ S, x t i :=
  @MindFormal.FourReads.named_union_iff N x χ hχ t S named

/-- 19.22; ORDER L33. P: E is an admitted own-noise experiment at the ordinary floor; all protocol
times, ports, units and meanings are fixed before its draw. P: atoms,chi,t fix the trialwise
read. E: hchi is positive. The two almost-sure conditions are equivalent; neither is silently
asserted. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`,
`_inst_2`, `_inst_3`, `E`, `C`, `_inst_4`, `atom`, `χ`, `hχ`, `t`. Existing source:
FourReads.probability_ae_iff. -/
@[clause "19.22" 20]
theorem result_19_22_probability_ae_iff
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) {C : Type u_5} [_inst_4 : Fintype C] (atom : C → Fin N) {χ : ℝ}
      (hχ : OfNat.ofNat 0 < χ) (t : ℝ) :
    (∀ᵐ (ω : Ω) ∂E.ground.μ,
          MindFormal.FiniteDecision.Probability fun (a : C) =>
            MindFormal.FourReads.likelihood (E.supportHistory ω).x χ t (atom a)) ↔
        ∀ᵐ (ω : Ω) ∂E.ground.μ, ∑ a : C, (E.supportHistory ω).x t (atom a) = χ :=
  @MindFormal.FourReads.probability_ae_iff Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E C _inst_4 atom χ hχ t

/-- 19.22; ORDER L33. P: E is an admitted own-noise experiment at the ordinary floor; all protocol
times, ports, units and meanings are fixed before its draw. P: atoms, frequencies,chi,t fix the
trialwise read. E: hchi is positive. This is trialwise rather than merely mean calibration.
Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`,
`_inst_3`, `E`, `C`, `atom`, `χ`, `hχ`, `t`, `p`. Existing source: FourReads.calibration_ae_iff. -/
@[clause "19.22" 21]
theorem result_19_22_calibration_ae_iff
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) {C : Type u_5} (atom : C → Fin N) {χ : ℝ} (hχ : OfNat.ofNat 0 < χ)
      (t : ℝ) (p : C → ℝ) :
    (∀ᵐ (ω : Ω) ∂E.ground.μ, ∀ (a : C), MindFormal.FourReads.likelihood (E.supportHistory ω).x χ t (atom a) = p a) ↔
        ∀ᵐ (ω : Ω) ∂E.ground.μ, ∀ (a : C), (E.supportHistory ω).x t (atom a) = χ * p a :=
  @MindFormal.FourReads.calibration_ae_iff Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E C atom χ hχ t p

/-- 19.22; ORDER L33. P: the finite atom type, query family, event sets and supplied query reads are
fixed. Both sides quantify the common nonnegative probability vector, normalized atom sum and
all query equalities; feasibility is derived in both directions, not assumed. Named parameters
and hypotheses: `C`, `_inst`, `queries`, `read`. Existing source:
FourReads.query_feasibility_iff. -/
@[clause "19.22" 22]
theorem result_19_22_query_feasibility_iff
    {C : Type u_1} [_inst : Fintype C] (queries : Finset (Finset C))
      (read : Finset C → ℝ) :
    (read ∅ = OfNat.ofNat 0 ∧
          ∃ (measureRead : Finset C → ℝ),
            MindFormal.FourReads.IsProbabilityRead measureRead ∧ ∀ S ∈ queries, measureRead S = read S) ↔
        read ∅ = OfNat.ofNat 0 ∧
          ∃ (p : C → ℝ),
            (∀ (i : C), OfNat.ofNat 0 ≤ p i) ∧ ∑ i : C, p i = OfNat.ofNat 1 ∧ ∀ S ∈ queries, read S = ∑ i ∈ S, p i :=
  @MindFormal.FourReads.query_feasibility_iff C _inst queries read

/-- 19.22; ORDER L33. P: mu is a probability measure and the finite event/query instruments are
fixed. E: integrable applies to every queried random variable and coherent holds almost surely.
The mean probability read is derived without an independence assumption. Named parameters and
hypotheses: `Ω`, `_inst`, `C`, `_inst_1`, `μ`, `_inst_extra_5`, `read`, `integrable`,
`coherent`. Existing source: FourReads.coherent_mean. -/
@[clause "19.22" 23]
theorem result_19_22_coherent_mean
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {C : Type u_2} [_inst_1 : Fintype C]
      (μ : MeasureTheory.Measure Ω) [_inst_extra_5 : MeasureTheory.IsProbabilityMeasure μ] (read : Ω → Finset C → ℝ)
      (integrable : ∀ (S : Finset C), MeasureTheory.Integrable (fun (ω : Ω) => read ω S) μ)
      (coherent : ∀ᵐ (ω : Ω) ∂μ, MindFormal.FourReads.IsProbabilityRead (read ω)) :
    MindFormal.FourReads.IsProbabilityRead fun (S : Finset C) => ∫ (ω : Ω), read ω S ∂μ :=
  @MindFormal.FourReads.coherent_mean Ω _inst C _inst_1 μ _inst_extra_5 read integrable coherent

/-- 19.22; ORDER L33. P: E is an admitted own-noise experiment at the ordinary floor; all protocol
times, ports, units and meanings are fixed before its draw. P: chi,t,atoms,p fix the comparison.
E: calibrated is its almost-sure exact calibration. Integrability follows from equality to the
fixed frequencies, and is not a supplied mean conclusion. Named parameters and hypotheses: `Ω`,
`_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `χ`, `t`, `atoms`, `p`,
`calibrated`. Existing source: FourReads.trialwise_implies_mean. -/
@[clause "19.22" 24]
theorem result_19_22_trialwise_implies_mean
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (χ t : ℝ) (atoms : Finset (Fin N)) (p : Fin N → ℝ)
      (calibrated :
        ∀ᵐ (ω : Ω) ∂E.ground.μ, ∀ i ∈ atoms, MindFormal.FourReads.likelihood (E.supportHistory ω).x χ t i = p i) :
    MindFormal.FourReads.MeanCalibrated E χ t atoms p :=
  @MindFormal.FourReads.trialwise_implies_mean Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E χ t atoms p calibrated

/-- 19.22; ORDER L33. P: E is an admitted own-noise experiment at the ordinary floor; all protocol
times, ports, units and meanings are fixed before its draw. P: H and i declare the deadline and
selected utility act. The first record retains no-act mass; the equivalence is exactly
probability-one agreement with its almost-sure event. Named parameters and hypotheses: `Ω`,
`_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `H`, `i`. Existing
source: FourReads.exact_utility_iff. -/
@[clause "19.22" 25]
theorem result_19_22_exact_utility_iff
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (H : NNReal) (i : Fin N) :
    (∀ᵐ (ω : Ω) ∂E.ground.μ,
          (MindFormal.FourReads.firstMark fun (k : ℕ) => E.supportRecord H Bool.false k ω) = Option.some i) ↔
        (MindFormal.FourReads.firstLaw E H).mass (Option.some i) = OfNat.ofNat 1 :=
  @MindFormal.FourReads.exact_utility_iff Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E H i

/-- 19.22; ORDER L33. P: E is an admitted own-noise experiment at the ordinary floor; all protocol
times, ports, units and meanings are fixed before its draw. P: H,menu,utility fix the
comparison, including ties. The support convention is distinguished from exact agreement and
majority; no missing or off-menu mass is discarded. Named parameters and hypotheses: `Ω`,
`_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `H`, `menu`, `utility`.
Existing source: FourReads.maximizer_support_iff. -/
@[clause "19.22" 26]
theorem result_19_22_maximizer_support_iff
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (H : NNReal) (menu : Finset (Fin N)) (utility : Fin N → ℝ) :
    (∀ᵐ (ω : Ω) ∂E.ground.μ,
          ∃ i ∈ MindFormal.FourReads.maximizers menu utility,
            (MindFormal.FourReads.firstMark fun (k : ℕ) => E.supportRecord H Bool.false k ω) = Option.some i) ↔
        ∑ i ∈ MindFormal.FourReads.maximizers menu utility, (MindFormal.FourReads.firstLaw E H).mass (Option.some i) =
          OfNat.ofNat 1 :=
  @MindFormal.FourReads.maximizer_support_iff Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E H menu utility

/-- 19.22; ORDER L33. P: the finite content order, tested menu family and selected table are given.
Existence of one common utility vector is outside all menus; strict inequalities against
earlier-priority rivals remain part of the equivalence. Named parameters and hypotheses: `N`,
`Q`, `menu`, `selected`. Existing source: FourReads.utility_feasibility. -/
@[clause "19.22" 27]
theorem result_19_22_utility_feasibility
    {N : ℕ} {Q : Type u_1} (menu : Q → Finset (Fin N)) (selected : Q → Fin N) :
    (∃ (utility : Fin N → ℝ),
          ∀ (q : Q),
            selected q ∈ menu q ∧
              (∀ j ∈ menu q, utility j ≤ utility (selected q)) ∧
                ∀ j ∈ menu q, utility j = utility (selected q) → selected q ≤ j) ↔
        ∃ (utility : Fin N → ℝ),
          ∀ (q : Q),
            selected q ∈ menu q ∧
              ∀ j ∈ menu q, utility j ≤ utility (selected q) ∧ (j < selected q → utility j < utility (selected q)) :=
  @MindFormal.FourReads.utility_feasibility N Q menu selected

/-- 19.22; ORDER L33. P: W is the specified HomogeneousGroupWorld, with admitted members,
ConstantInstanceNoise, completed Brownian ground, starts, finite common menus and native
completion instruments. E: all displayed measurability, selected invariant/reached-law, moment
and positive free-mass conditions are the entry's settling holds. This is entry-only: constant
loading and this finite-source memory/restart world interface are narrower than the universal
causal-world Claim; dependent-menu transport is not supplied. The law is reached by the
completed native instrument and keeps missing/off-menu mass as invalid. Named parameters and
hypotheses: `Ω`, `_inst`, `J`, `_inst_1`, `A`, `_inst_2`, `_inst_3`, `K`, `d`, `U`, `V`,
`_inst_4`, `_inst_5`, `I`, `G`, `W`, `admission`, `constant`, `complete`, `start`, `C`, `D`,
`_inst_6`, `_inst_7`, `_inst_8`, `_inst_9`, `_inst_10`, `_inst_11`, `_inst_12`, `preparation`,
`H`, `participants`, `free`, `feedback`, `hf`, `hd`, `decode`, `nullRecord`, `game`, `fallback`,
`r`. Existing source: FourReads.native_nash_iff. -/
@[clause "19.22"]
theorem result_19_22_native_nash_iff
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {J : Type u_2} [_inst_1 : Fintype J]
      {A : Type u_3} [_inst_2 : Fintype A] [_inst_3 : Nonempty A] {K d : A → ℕ} {U : A → Type u_4} {V : A → Type u_5}
      [_inst_4 : (a : A) → Fintype (U a)] [_inst_5 : (a : A) → Fintype (V a)]
      {I : (a : A) → MindFormal.EquationInstance (K a) (d a) (U a) (V a) J} {G : MindFormal.EquationGround Ω J}
      (W : MindFormal.HomogeneousGroupWorld I G) (admission : ∀ (a : A), MindFormal.InstanceAdmission (I a))
      (constant : (a : A) → MindFormal.ConstantInstanceNoise (I a)) (complete : MindFormal.CompletedEquationGround G)
      (start : (a : A) → MindFormal.EquationStart G (K a) (d a) (U a) (V a)) {C : Type u_6} {D : Type u_7}
      [_inst_6 : Fintype C] [_inst_7 : Fintype D] [_inst_8 : LinearOrder C] [_inst_9 : DecidableEq A]
      [_inst_10 : MeasurableSpace D] [_inst_11 : MeasurableSingletonClass D] [_inst_12 : DecidableEq D]
      (preparation : MindFormal.GroupPreparation G) (H : NNReal) (participants : List A)
      (free : (W.program admission constant complete start H).Record × NNReal → Bool)
      (feedback : (W.program admission constant complete start H).Record × NNReal → A → D) (hf : Measurable free)
      (hd : Measurable feedback) (decode : (a : A) → Fin (K a) → Option C) (nullRecord : D)
      (game : MindFormal.Games.StageComparison A C) (fallback : C)
      (r :
        W.ReachedStage admission constant complete start preparation H participants
          (MindFormal.FourReads.completedMark W admission constant complete start H free feedback)
          (MindFormal.FourReads.completedMark_measurable W admission constant complete start H free feedback hf hd)
          (MindFormal.FourReads.nativeInstrument decode nullRecord)) :
    have S : MindFormal.StageFlow (MindFormal.FourReads.NativeMark A K D) A (Option C) D :=
        W.reachedStage admission constant complete start r;
      MindFormal.Games.EquilibriumLabel.nash ∈
          MindFormal.Games.declaredLabels S (MindFormal.Games.GameDeclaration.original game fallback) ↔
        (∀ (s : A → Option C), (∃ (a : A), s a = Option.none) → S.joint s = OfNat.ofNat 0) ∧
          MindFormal.Games.ProductLaw (S.originalView fallback).joint (S.originalView fallback).marginal ∧
            ∀ (a : A),
              Finset.univ.sup' (Exists.intro fallback (Finset.mem_univ fallback))
                    (MindFormal.Games.gamePayoff (S.originalView fallback).marginal game.payoff a) -
                  MindFormal.FiniteDecision.mean ((S.originalView fallback).marginal a)
                    (MindFormal.Games.gamePayoff (S.originalView fallback).marginal game.payoff a) =
                OfNat.ofNat 0 :=
  @MindFormal.FourReads.native_nash_iff Ω _inst J _inst_1 A _inst_2 _inst_3 K d U V _inst_4 _inst_5 I G W admission constant complete start C D _inst_6 _inst_7 _inst_8 _inst_9 _inst_10 _inst_11 _inst_12 preparation H participants free feedback hf hd decode nullRecord game fallback r

/-- 19.22; ORDER L33. P: W is the specified HomogeneousGroupWorld, with admitted members,
ConstantInstanceNoise, completed Brownian ground, starts, finite common menus and native
completion instruments. E: all displayed measurability, selected invariant/reached-law, moment
and positive free-mass conditions are the entry's settling holds. This is entry-only: constant
loading and this finite-source memory/restart world interface are narrower than the universal
causal-world Claim; dependent-menu transport is not supplied. P: the battery, minorizing
probability and block length are fixed. E: epsilon is nonzero and at most one, block length
positive, and minor bounds the actual completed kernel. The invariant law is constructed rather
than supplied. Named parameters and hypotheses: `Ω`, `_inst`, `J`, `_inst_1`, `A`, `_inst_2`,
`_inst_3`, `K`, `d`, `U`, `V`, `_inst_4`, `_inst_5`, `I`, `G`, `W`, `admission`, `constant`,
`complete`, `start`, `C`, `D`, `_inst_6`, `_inst_7`, `_inst_8`, `_inst_9`, `_inst_10`,
`_inst_11`, `_inst_12`, `M`, `B`, `preparation`, `H`, `participants`, `free`, `feedback`, `hf`,
`hd`, `decode`, `nullRecord`, `ν`, `_inst_extra_40`, `ε`, `hε`, `hpos`, `m`, `hm`, `minor`.
Existing source: FourReads.battery_equilibrium_exists. -/
@[clause "19.22"]
theorem result_19_22_battery_equilibrium_exists
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {J : Type u_2}
      [_inst_1 : Fintype J] {A : Type u_3} [_inst_2 : Fintype A] [_inst_3 : Nonempty A] {K d : A → ℕ} {U : A → Type u_4}
      {V : A → Type u_5} [_inst_4 : (a : A) → Fintype (U a)] [_inst_5 : (a : A) → Fintype (V a)]
      {I : (a : A) → MindFormal.EquationInstance (K a) (d a) (U a) (V a) J} {G : MindFormal.EquationGround Ω J}
      (W : MindFormal.HomogeneousGroupWorld I G) (admission : ∀ (a : A), MindFormal.InstanceAdmission (I a))
      (constant : (a : A) → MindFormal.ConstantInstanceNoise (I a)) (complete : MindFormal.CompletedEquationGround G)
      (start : (a : A) → MindFormal.EquationStart G (K a) (d a) (U a) (V a)) {C : Type u_6} {D : Type u_7}
      [_inst_6 : Fintype C] [_inst_7 : Fintype D] [_inst_8 : LinearOrder C] [_inst_9 : DecidableEq A]
      [_inst_10 : MeasurableSpace D] [_inst_11 : MeasurableSingletonClass D] [_inst_12 : DecidableEq D] {M : ℕ}
      (B : MindFormal.FourReads.Battery M A C) (preparation : MindFormal.GroupPreparation G) (H : NNReal)
      (participants : List A) (free : (W.program admission constant complete start H).Record × NNReal → Bool)
      (feedback : (W.program admission constant complete start H).Record × NNReal → A → D) (hf : Measurable free)
      (hd : Measurable feedback) (decode : (a : A) → Fin (K a) → Option C) (nullRecord : D)
      (ν : MeasureTheory.Measure (W.program admission constant complete start H).State)
      [_inst_extra_40 : MeasureTheory.IsProbabilityMeasure ν] (ε : ENNReal) (hε : ε ≤ OfNat.ofNat 1) (hpos : ε ≠ OfNat.ofNat 0) (m : ℕ)
      (hm : OfNat.ofNat 0 < m)
      (minor :
        ∀ (x : (W.program admission constant complete start H).State),
          ε • ν ≤
            DFunLike.coe
              (MindFormal.MinorizedInvariant.power
                (W.completedKernel admission constant complete start H (MindFormal.CompletionMenu.fixed participants)) m)
              x) :
    ∃ (π : MeasureTheory.Measure (W.program admission constant complete start H).State) (_hp :
        MeasureTheory.IsProbabilityMeasure π),
        W.completedReached admission constant complete start preparation.time H participants π ∧
          (OfNat.ofNat 0 <
              (W.completedMarkedLaw admission constant complete start H (MindFormal.CompletionMenu.fixed participants) π
                    (MindFormal.FourReads.completedMark W admission constant complete start H free feedback)
                    (MindFormal.FourReads.completedMark_measurable W admission constant complete start H free feedback hf
                      hd)).accepted
                (MindFormal.FourReads.nativeInstrument decode nullRecord).free →
            ∃ (v :
              MeasureTheory.Measure (W.program admission constant complete start H).State ×
                MindFormal.Games.StageClassification (MindFormal.FourReads.NativeMark A K D) A C D),
              W.equilibriumMap admission constant complete start preparation H participants
                    (MindFormal.FourReads.completedMark W admission constant complete start H free feedback)
                    (MindFormal.FourReads.completedMark_measurable W admission constant complete start H free feedback hf
                      hd)
                    (MindFormal.FourReads.nativeInstrument decode nullRecord) B.game =
                  {v} ∧
                v.1 = π) :=
  @MindFormal.FourReads.battery_equilibrium_exists Ω _inst J _inst_1 A _inst_2 _inst_3 K d U V _inst_4 _inst_5 I G W admission constant complete start C D _inst_6 _inst_7 _inst_8 _inst_9 _inst_10 _inst_11 _inst_12 M B preparation H participants free feedback hf hd decode nullRecord ν _inst_extra_40 ε hε hpos m hm minor

/-- 19.22; ORDER L33. P: G,hG give any completed Brownian ground; the fixed four-content
PreparedLogic kit, six words, partition, unit one and read at ten specify this existential
witness. Word membership selects the battery. Every drift, loading, zero-start, margin and event
check is proved from its data. The first two conjuncts prove exact majority consequence and
normalization probability below one half; read_event retains native focus, primary delivery and
acts on nonempty words. The same mind and its nonconstant gain, unequal live value rates and
positive own noise are certified. Constant positive loading is permitted for this existence
sentence. Named parameters and hypotheses: `Ω`, `_inst`, `G`, `hG`, `w`, `_hw`, `i`, `b`, `v`,
`σ`, `g`, `α`, `W`, `race`, `hD`. Existing source: PreparedLogic.majority_exact,
PreparedLogic.normalization_fails, PreparedLogic.read_event, PreparedLogic.same_mind,
ReadWitness.mechanisms. -/
@[clause "19.22" 33]
theorem result_19_22_moving_separation :
    (∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω]
      (G : MindFormal.EquationGround Ω Unit) (hG : MindFormal.CompletedEquationGround G) (w : List (Fin (OfNat.ofNat 4)))
      (_hw : w ∈ MindFormal.PreparedLogic.battery) (i : Fin (OfNat.ofNat 4)),
      MindFormal.Logic.Majority
          (MindFormal.Logic.verdictProbability (MindFormal.PreparedLogic.trial G hG)
            (MindFormal.PreparedLogic.deadline G hG) (OfNat.ofNat 1 / OfNat.ofNat 100000))
          w i ↔
        MindFormal.Logic.groupRelation MindFormal.PreparedLogic.partition w i) ∧
    (∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω]
      (G : MindFormal.EquationGround Ω Unit) (hG : MindFormal.CompletedEquationGround G) (b : Fin (OfNat.ofNat 6)),
      G.μ.real
            {ω : Ω |
              ∑ i ∈ MindFormal.PreparedLogic.atoms,
                  ((MindFormal.PreparedLogic.trial G hG (MindFormal.PreparedLogic.word b)).supportHistory ω).x
                    (OfNat.ofNat 10) i =
                MindFormal.PreparedLogic.unit} ≤
          (MindFormal.PreparedLogic.ownBox G hG b).errorProbability ∧
        (MindFormal.PreparedLogic.ownBox G hG b).errorProbability < OfNat.ofNat 1 / OfNat.ofNat 2) ∧
    (∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω]
      (G : MindFormal.EquationGround Ω Unit) (hG : MindFormal.CompletedEquationGround G) (b : Fin (OfNat.ofNat 6)),
      ∃ (good : Set Ω),
        MeasurableSet good ∧
          OfNat.ofNat 1 - OfNat.ofNat 2 * (MindFormal.PreparedLogic.ownBox G hG b).errorProbability ≤ G.μ.real good ∧
            ∀ ω ∈ good,
              (∀ (i : Fin (OfNat.ofNat 4)),
                  OfNat.ofNat 1 / OfNat.ofNat 100000 ≤
                      ((MindFormal.PreparedLogic.trial G hG (MindFormal.PreparedLogic.word b)).supportHistory ω).x
                        (OfNat.ofNat 10) i ↔
                    MindFormal.Logic.groupRelation MindFormal.PreparedLogic.partition (MindFormal.PreparedLogic.word b) i) ∧
                ∑ i ∈ MindFormal.PreparedLogic.atoms,
                      ((MindFormal.PreparedLogic.trial G hG (MindFormal.PreparedLogic.word b)).supportHistory ω).x
                        (OfNat.ofNat 10) i <
                    OfNat.ofNat 1 - OfNat.ofNat 1 / OfNat.ofNat 1000000 / OfNat.ofNat 2 ∧
                  (MindFormal.PreparedLogic.word b ≠ [] →
                    (∃ s ∈ Set.Icc (OfNat.ofNat 0) (OfNat.ofNat 10),
                        ∃ (j : Fin (OfNat.ofNat 4)),
                          (MindFormal.PreparedLogic.trial G hG (MindFormal.PreparedLogic.word b)).supportRecord
                              (OfNat.ofNat 10) Bool.true (OfNat.ofNat 0) ω =
                            (s, Sum.inl j)) ∧
                      (MindFormal.PreparedLogic.trial G hG (MindFormal.PreparedLogic.word b)).supportRecord (OfNat.ofNat 10)
                            Bool.false (OfNat.ofNat 0) ω =
                          (OfNat.ofNat 0, Sum.inl (0 : Fin 4)) ∧
                        ∀ t ∈ Set.Icc (OfNat.ofNat 0) (OfNat.ofNat 10),
                          ∀ (c : Fin (OfNat.ofNat 2)),
                            OfNat.ofNat 0 <
                              ((MindFormal.PreparedLogic.trial G hG (MindFormal.PreparedLogic.word b)).supportHistory
                                    ω).reward
                                t c)) ∧
    (∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] (G : MindFormal.EquationGround Ω Unit)
      (hG : MindFormal.CompletedEquationGround G) (w v : List (Fin (OfNat.ofNat 4))),
      (MindFormal.PreparedLogic.trial G hG w).mind = (MindFormal.PreparedLogic.trial G hG v).mind) ∧
    (∀ {σ g α : ℚ} {W : Fin (OfNat.ofNat 4) → Fin (OfNat.ofNat 4) → ℚ}
      {v : Fin (OfNat.ofNat 4) → Fin (OfNat.ofNat 2) → ℚ} {race : Bool}
      (hD : (MindFormal.ReadWitness.data σ g α W v race).Admissible),
      (((MindFormal.ReadWitness.mind hD).gain fun (_x : Unit) (_x_1 : Fin (OfNat.ofNat 2)) => OfNat.ofNat 0) <
          (MindFormal.ReadWitness.mind hD).gain fun (_x : Unit) (_x_1 : Fin (OfNat.ofNat 2)) => OfNat.ofNat 1) ∧
        (MindFormal.ReadWitness.mind hD).η (0 : Fin 2) <
            (MindFormal.ReadWitness.mind hD).η (1 : Fin 2) ∧
          (MindFormal.ReadWitness.mind hD).drive (OfNat.ofNat 0) (OfNat.ofNat 0) (OfNat.ofNat 0) <
              (MindFormal.ReadWitness.mind hD).drive (OfNat.ofNat 0) (OfNat.ofNat 1) (OfNat.ofNat 0) ∧
            (∀ (z : MindFormal.InstanceArguments (OfNat.ofNat 4) (OfNat.ofNat 2) Unit Unit) (i : Fin (OfNat.ofNat 4)),
                OfNat.ofNat 0 < (MindFormal.ReadWitness.mind hD).amplitude z (Sum.inr (Sum.inl i)) ()) ∧
              (∀ (z : MindFormal.InstanceArguments (OfNat.ofNat 4) (OfNat.ofNat 2) Unit Unit) (i j : Fin (OfNat.ofNat 4)),
                  OfNat.ofNat 0 < (MindFormal.ReadWitness.mind hD).amplitude z (Sum.inl (i, j)) ()) ∧
                ∀ (z : MindFormal.InstanceArguments (OfNat.ofNat 4) (OfNat.ofNat 2) Unit Unit) (i : Fin (OfNat.ofNat 4))
                  (b : Fin (OfNat.ofNat 2)),
                  OfNat.ofNat 0 < (MindFormal.ReadWitness.mind hD).amplitude z (Sum.inr (Sum.inr (Sum.inl (i, b, ())))) ()) :=
  ⟨@MindFormal.PreparedLogic.majority_exact, @MindFormal.PreparedLogic.normalization_fails, @MindFormal.PreparedLogic.read_event, @MindFormal.PreparedLogic.same_mind, @MindFormal.ReadWitness.mechanisms⟩

/-- 19.22; ORDER L33. P: E is an admitted own-noise experiment at the ordinary floor; all protocol
times, ports, units and meanings are fixed before its draw. P: omega,t,i and alpha select the
same port/time. E: chi is positive. This compatibility does not identify separate field
standards. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`,
`_inst_2`, `_inst_3`, `E`, `ω`, `χ`, `bar`, `t`, `hχ`, `i`. Existing source:
FourReads.aware_likelihood_own_floor_corner. -/
@[clause "19.22" 34]
theorem result_19_22_aware_likelihood_own_floor_corner
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ}
      {T : Type u_2} {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (χ bar t : ℝ) (hχ : OfNat.ofNat 0 < χ) (i : Fin N) :
    i ∈ E.aware ω t bar ↔ bar / χ ≤ MindFormal.FourReads.likelihood (E.supportHistory ω).x χ t i :=
  @MindFormal.FourReads.aware_likelihood_own_floor_corner Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω χ bar t hχ i

/-- 19.22; ORDER L33. P: E is an admitted own-noise experiment at the ordinary floor; all protocol
times, ports, units and meanings are fixed before its draw. P: omega,t,i,alpha,p fix the
declared read. E: hchi is positive and hcal is exactly the entry's frequency-calibration
comparison hold. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`,
`_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`, `χ`, `bar`, `t`, `hχ`, `i`, `p`,
`frequencyCalibration`. Existing source: FourReads.calibrated_awareness_iff. -/
@[clause "19.22" 35]
theorem result_19_22_calibrated_awareness_iff
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (χ bar t : ℝ) (hχ : OfNat.ofNat 0 < χ) (i : Fin N) (p : ℝ)
      (frequencyCalibration : MindFormal.FourReads.likelihood (E.supportHistory ω).x χ t i = p) :
    i ∈ E.aware ω t bar ↔ bar / χ ≤ p :=
  @MindFormal.FourReads.calibrated_awareness_iff Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω χ bar t hχ i p frequencyCalibration

/-- 19.22; ORDER L33. P: E is an admitted own-noise experiment at the ordinary floor; all protocol
times, ports, units and meanings are fixed before its draw. P: B is the existing OwnBox, atom
subset and positive offset are fixed. E: horizon is inside E, initial activities are zero and
the total raw innovation allowance is below the displayed half-offset margin. This proves the
event deficit and bounds exact unit-one normalization by its failure bill. Named parameters and
hypotheses: `N`, `n`, `T`, `Λ`, `_inst`, `_inst_1`, `Ω`, `_inst_2`, `J`, `_inst_3`, `E`, `H`,
`B`, `hH`, `zero`, `small`. Existing source: FourReads.normalization_deficit. -/
@[clause "19.22"]
theorem result_19_22_normalization_deficit
    {N n : ℕ} {T : Type u_1} {Λ : Type u_2} [_inst : Fintype T]
      [_inst_1 : Fintype Λ] {Ω : Type u_3} [_inst_2 : MeasurableSpace Ω] {J : Type u_4} [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) {H : NNReal} (B : MindFormal.OwnBox E H) (hH : H ≤ E.horizon)
      (zero : ∀ (ω : Ω) (i : Fin N), (E.supportHistory ω).x (OfNat.ofNat 0) i = OfNat.ofNat 0)
      (small : OfNat.ofNat 2 * ∑ i : Fin N, B.allowance (Sum.inr (Sum.inl i)) < E.mind.drift.activity.g / OfNat.ofNat 2) :
    ∃ (good : Set Ω),
        MeasurableSet good ∧
          OfNat.ofNat 1 - B.errorProbability ≤ E.ground.μ.real good ∧
            (∀ ω ∈ good,
                ∀ (atoms : Finset (Fin N)),
                  ∑ i ∈ atoms, (E.supportHistory ω).x H.toReal i <
                    OfNat.ofNat 1 - E.mind.drift.activity.g / OfNat.ofNat 2) ∧
              ∀ (atoms : Finset (Fin N)),
                E.ground.μ.real {ω : Ω | ∑ i ∈ atoms, (E.supportHistory ω).x H.toReal i = OfNat.ofNat 1} ≤
                  B.errorProbability :=
  @MindFormal.FourReads.normalization_deficit N n T Λ _inst _inst_1 Ω _inst_2 J _inst_3 E H B hH zero small

/-- 19.22; ORDER L33. P: E is an own-noise experiment; B,C,R are the existing OwnBox, LoadComparison
and OutputComparison where used. E: the displayed horizon, stream, coefficient, score, release
and strict margin checks apply. The native gain, vector values, attention and returned acts
remain live. The original joint event and its full failure bill are retained.  Named parameters
and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`,
`H`, `B`, `hH`. Existing source: OwnBox.event. -/
@[clause "19.22"]
theorem result_19_22_box_event
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2} {Λ : Type u_3}
      {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      {E : MindFormal.StateExperiment Ω N n T Λ J} {H : NNReal} (B : MindFormal.OwnBox E H) (hH : H ≤ E.horizon) :
    ∃ (good : Set Ω),
        MeasurableSet good ∧
          good ⊆ B.stream ∧
            OfNat.ofNat 1 - B.errorProbability ≤ E.ground.μ.real good ∧
              ∀ ω ∈ good,
                E.own.data.toPhysicalNoiseData.Good ω ∧
                  ∀ t ∈ Set.Icc (OfNat.ofNat 0) H.toReal,
                    MindFormal.InCorridorBox (E.start.state ω).val B.X B.Xr B.ρW B.ρv
                        (DFunLike.coe (E.supportHistory ω).state t) ∧
                      ∀ (c : MindFormal.CoordinateIndex (Fin N) n T Λ),
                        |DFunLike.coe (E.supportHistory ω).driver t.toNNReal c| < B.allowance c :=
  @MindFormal.OwnBox.event Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E H B hH

/-- 19.22; ORDER L33. P: E is an own-noise experiment; B,C,R are the existing OwnBox, LoadComparison
and OutputComparison where used. E: the displayed horizon, stream, coefficient, score, release
and strict margin checks apply. The native gain, vector values, attention and returned acts
remain live. The original joint event and its full failure bill are retained.  Named parameters
and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`,
`H`, `B`, `C`, `hH`. Existing source: LoadComparison.event. -/
@[clause "19.22"]
theorem result_19_22_activity_event
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2} {Λ : Type u_3}
      {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      {E : MindFormal.StateExperiment Ω N n T Λ J} {H : NNReal} {B : MindFormal.OwnBox E H}
      (C : MindFormal.LoadComparison B) (hH : H ≤ E.horizon) :
    ∃ (good : Set Ω),
        MeasurableSet good ∧
          good ⊆ B.stream ∧
            OfNat.ofNat 1 - B.errorProbability ≤ E.ground.μ.real good ∧
              ∀ ω ∈ good,
                ∀ t ∈ Set.Icc (OfNat.ofNat 0) H.toReal,
                  ∀ (i : Fin N), |(E.supportHistory ω).x t i - C.reference i t| ≤ C.activityError i t :=
  @MindFormal.LoadComparison.event Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E H B C hH

/-- 19.22; ORDER L33. P: E is an own-noise experiment; B,C,R are the existing OwnBox, LoadComparison
and OutputComparison where used. E: the displayed horizon, stream, coefficient, score, release
and strict margin checks apply. The native gain, vector values, attention and returned acts
remain live. The original joint event and its full failure bill are retained.  Named parameters
and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`,
`H`, `B`, `C`, `hH`, `t`, `α`, `ht`, `i`, `failure`, `margin`. Existing source:
FourReads.majority_comparison. -/
@[clause "19.22"]
theorem result_19_22_majority_certificate
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      {E : MindFormal.StateExperiment Ω N n T Λ J} {H : NNReal} {B : MindFormal.OwnBox E H}
      (C : MindFormal.LoadComparison B) (hH : H ≤ E.horizon) {t α : ℝ} (ht : t ∈ Set.Icc (OfNat.ofNat 0) H.toReal)
      (i : Fin N) (failure : B.errorProbability < OfNat.ofNat 1 / OfNat.ofNat 2)
      (margin : C.activityError i t < |C.reference i t - α|) :
    OfNat.ofNat 1 / OfNat.ofNat 2 < E.ground.μ.real {ω : Ω | α ≤ (E.supportHistory ω).x t i} ↔ α ≤ C.reference i t :=
  @MindFormal.FourReads.majority_comparison Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E H B C hH t α ht i failure margin

/-- 19.22; ORDER L33. P: E is an own-noise experiment; B,C,R are the existing OwnBox, LoadComparison
and OutputComparison where used. E: the displayed horizon, stream, coefficient, score, release
and strict margin checks apply. The native gain, vector values, attention and returned acts
remain live. The original joint event and its full failure bill are retained.  Named parameters
and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`,
`H`, `B`, `A`, `_inst_4`, `C`, `hH`, `χ`, `hχ`, `label`, `time`, `γ`, `htime`, `p`, `ε`.
Existing source: FourReads.contrast_tolerance. -/
@[clause "19.22"]
theorem result_19_22_tolerance_certificate
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      {E : MindFormal.StateExperiment Ω N n T Λ J} {H : NNReal} {B : MindFormal.OwnBox E H} {A : Type u_5}
      [_inst_4 : Fintype A] (C : MindFormal.LoadComparison B) (hH : H ≤ E.horizon) (χ : ℝ) (hχ : OfNat.ofNat 0 < χ)
      (label : A → Fin N) (time γ : A → ℝ) (htime : ∀ (a : A), time a ∈ Set.Icc (OfNat.ofNat 0) H.toReal) (p ε : ℝ) :
    have ref : ℝ := ∑ a : A, γ a * (C.reference (label a) (time a) / χ);
      have bill : ℝ := ∑ a : A, |γ a| * (C.activityError (label a) (time a) / χ);
      have actual : (ω : Ω) → ℝ := fun (ω : Ω) => ∑ a : A, γ a * ((E.supportHistory ω).x (time a) (label a) / χ);
      ∃ (good : Set Ω),
        MeasurableSet good ∧
          OfNat.ofNat 1 - B.errorProbability ≤ E.ground.μ.real good ∧
            ∀ ω ∈ good, (|ref - p| + bill ≤ ε → |actual ω - p| ≤ ε) ∧ (ε < |ref - p| - bill → ε < |actual ω - p|) :=
  @MindFormal.FourReads.contrast_tolerance Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E H B A _inst_4 C hH χ hχ label time γ htime p ε

/-- 19.22; ORDER L33. P: E is an own-noise experiment; B,C,R are the existing OwnBox, LoadComparison
and OutputComparison where used. E: the displayed horizon, stream, coefficient, score, release
and strict margin checks apply. The native gain, vector values, attention and returned acts
remain live. The original joint event and its full failure bill are retained.  Named parameters
and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`,
`H`, `B`, `A`, `_inst_4`, `C`, `hH`, `χ`, `hχ`, `label`, `time`, `γ`, `htime`, `p`, `ε`.
Existing source: FourReads.contrast_tolerance. -/
@[clause "19.22"]
theorem result_19_22_inaccuracy_certificate
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      {E : MindFormal.StateExperiment Ω N n T Λ J} {H : NNReal} {B : MindFormal.OwnBox E H} {A : Type u_5}
      [_inst_4 : Fintype A] (C : MindFormal.LoadComparison B) (hH : H ≤ E.horizon) (χ : ℝ) (hχ : OfNat.ofNat 0 < χ)
      (label : A → Fin N) (time γ : A → ℝ) (htime : ∀ (a : A), time a ∈ Set.Icc (OfNat.ofNat 0) H.toReal) (p ε : ℝ) :
    have ref : ℝ := ∑ a : A, γ a * (C.reference (label a) (time a) / χ);
      have bill : ℝ := ∑ a : A, |γ a| * (C.activityError (label a) (time a) / χ);
      have actual : (ω : Ω) → ℝ := fun (ω : Ω) => ∑ a : A, γ a * ((E.supportHistory ω).x (time a) (label a) / χ);
      ∃ (good : Set Ω),
        MeasurableSet good ∧
          OfNat.ofNat 1 - B.errorProbability ≤ E.ground.μ.real good ∧
            ∀ ω ∈ good, (|ref - p| + bill ≤ ε → |actual ω - p| ≤ ε) ∧ (ε < |ref - p| - bill → ε < |actual ω - p|) :=
  @MindFormal.FourReads.contrast_tolerance Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E H B A _inst_4 C hH χ hχ label time γ htime p ε

/-- 19.22; ORDER L33. P: E is an own-noise experiment; B,C,R are the existing OwnBox, LoadComparison
and OutputComparison where used. E: the displayed horizon, stream, coefficient, score, release
and strict margin checks apply. The native gain, vector values, attention and returned acts
remain live. The original joint event and its full failure bill are retained. The reference
value bank is fixed. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`,
`_inst_1`, `_inst_2`, `_inst_3`, `E`, `H`, `B`, `C`, `R`, `hH`, `k`, `w`, `dmin`, `dmax`, `L`,
`U`, `hd`, `hL`, `hLU`, `hdU`, `hU`, `release`, `hw`, `before`, `qualifies`, `dominates`,
`failure`. Existing source: FourReads.release_majority. -/
@[clause "19.22"]
theorem result_19_22_first_certificate
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      {E : MindFormal.StateExperiment Ω N n T Λ J} {H : NNReal} {B : MindFormal.OwnBox E H}
      (C : MindFormal.LoadComparison B) (R : MindFormal.OutputComparison C) (hH : H ≤ E.horizon) (k : ℕ) (w : Fin N)
      {dmin dmax L U : ℝ} (hd : OfNat.ofNat 0 ≤ dmin) (hL : OfNat.ofNat 0 ≤ L) (hLU : L ≤ U) (hdU : dmax ≤ U)
      (hU : U ≤ H.toReal)
      (release : ∀ ω ∈ B.stream, ((E.supportHistory ω).native H.toReal Bool.false).release k ∈ Set.Icc dmin dmax)
      (hw : E.mind.reads.outputs w = Bool.true)
      (before :
        ∀ t ∈ Set.Ico dmin L,
          ∀ (j : Fin N), E.mind.reads.outputs j = Bool.true → R.score t j + R.error t j < E.mind.reads.actionBar)
      (qualifies : E.mind.reads.actionBar ≤ R.score U w - R.error U w)
      (dominates :
        ∀ t ∈ Set.Icc L U,
          ∀ (j : Fin N), j ≠ w → E.mind.reads.outputs j = Bool.true → R.score t j + R.error t j < R.score t w - R.error t w)
      (failure : B.errorProbability < OfNat.ofNat 1 / OfNat.ofNat 2) :
    OfNat.ofNat 1 / OfNat.ofNat 2 <
        E.ground.μ.real {ω : Ω | ∃ t ∈ Set.Icc L U, E.supportRecord H Bool.false k ω = (t, Sum.inl w)} :=
  @MindFormal.FourReads.release_majority Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E H B C R hH k w dmin dmax L U hd hL hLU hdU hU release hw before qualifies dominates failure

/-- 19.22; ORDER L33. P: S is a native search with fixed mask, bar, held targets/requirements and
comparison parameters. E: cleared release, positive rate/pool/requirements, nonnegative
horizon/error, all-time score enclosure and complete raised/lowered deadline and rival
inequalities. This is exactly the entry's held comparison with its stated uniform-score-error
premise. Named parameters and hypotheses: `N`, `mask`, `bar`, `ν`, `H`, `E`, `g`, `P`, `z`,
`need`, `score`, `S`, `hg`, `hP`, `hν`, `hH`, `hE`, `hn`, `enclosure`, `w`, `hw`, `deadline`,
`pairs`. Existing source: LoadRegions.inner_region. -/
@[clause "19.22" 43]
theorem result_19_22_inner_region
    {N : ℕ} (mask : Fin N → Bool) (bar ν H E g P : ℝ) (z need : Fin N → ℝ)
      (score : ℝ → Fin N → ℝ)
      (S :
        MindFormal.NativeSearch (fun (t : ℝ) (i : Fin N) => if mask i = Bool.true then score t i - bar else -OfNat.ofNat 1)
          score (OfNat.ofNat 0) H)
      (hg : OfNat.ofNat 0 < g) (hP : OfNat.ofNat 0 < P) (hν : OfNat.ofNat 0 < ν) (hH : OfNat.ofNat 0 < H)
      (hE : OfNat.ofNat 0 ≤ E) (hn : ∀ (j : Fin N), E < need j)
      (enclosure :
        ∀ t ∈ Set.Icc (OfNat.ofNat 0) H,
          ∀ (j : Fin N),
            |score t j - (MindFormal.LoadRegions.activity g P (MindFormal.LoadRegions.rise ν t) (z j) + bar - need j)| ≤ E)
      (w : Fin N) (hw : mask w = Bool.true)
      (deadline : need w + E < MindFormal.LoadRegions.activity g P (MindFormal.LoadRegions.rise ν H) (z w))
      (pairs :
        ∀ (j : Fin N),
          j ≠ w → mask j = Bool.true → P < z j / g → (need w + E) * (z j / P - g) < (need j - E) * (z w / P - g)) :
    ∃ t ∈ Set.Icc (OfNat.ofNat 0) H, S.event = Option.some (t, w) :=
  @MindFormal.LoadRegions.inner_region N mask bar ν H E g P z need score S hg hP hν hH hE hn enclosure w hw deadline pairs

/-- 19.22; ORDER L33. P: E is an admitted own-noise experiment at the ordinary floor; all protocol
times, ports, units and meanings are fixed before its draw. P: omega,t select the actual state
for a pointwise coefficient test. This equivalence does not assert that the run stays there; it
includes all activity targets, D4 traces and both complete writers. Named parameters and
hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`,
`t`. Existing source: Judgment.pointwise_balance_own. -/
@[clause "19.22" 48]
theorem result_19_22_pointwise_balance_own
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ) :
    have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
      have s : MindFormal.MindState (Fin N) n T Λ := DFunLike.coe G.state t;
      MindFormal.assembledDrift E.mind.drift (G.input t) (G.pulse t) s = OfNat.ofNat 0 ↔
        (∀ (i : Fin N),
            MindFormal.mindActivity s i =
              MindFormal.normalizedTarget E.mind.activity.σ E.mind.activity.g
                (MindFormal.assembledInputs E.mind.drift (G.input t) (G.pulse t) s) i) ∧
          (∀ (i : Fin N) (l : Λ), MindFormal.mindTrace s i l = MindFormal.mindActivity s i) ∧
            (∀ (i j : Fin N), MindFormal.structuralBracket E.mind.drift (G.input t) (G.pulse t) s i j = OfNat.ofNat 0) ∧
              ∀ (i : Fin N) (b : Fin n) (a : T),
                E.mind.presence (MindFormal.mindTrace s i) *
                    E.mind.response
                      (fun (b' : Fin n) =>
                        E.mind.drift.reward (G.input t) b' -
                          ∑ j : Fin N,
                            E.mind.presence (MindFormal.mindTrace s j) / E.mind.τ a * MindFormal.mindValue s j b' a)
                      b =
                  OfNat.ofNat 0 :=
  @MindFormal.Judgment.pointwise_balance_own Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω t

/-- 19.22; ORDER L33. P: W is the specified HomogeneousGroupWorld, with admitted members,
ConstantInstanceNoise, completed Brownian ground, starts, finite common menus and native
completion instruments. E: all displayed measurability, selected invariant/reached-law, moment
and positive free-mass conditions are the entry's settling holds. This is entry-only: constant
loading and this finite-source memory/restart world interface are narrower than the universal
causal-world Claim; dependent-menu transport is not supplied. All displayed coordinate, drift
and regulator moments remain named E holds. Named parameters and hypotheses: `Ω`, `A`, `_inst`,
`_inst_1`, `_inst_2`, `N`, `n`, `T`, `Λ`, `_inst_3`, `_inst_4`, `J`, `_inst_5`, `I`, `G`, `W`,
`admission`, `constant`, `complete`, `start`, `H`, `participants`, `π`, `_inst_extra_22`,
`invariant`, `positive`, `a`, `i`, `h0`, `hx`, `hT`, `hp`. Existing source:
HomogeneousGroupWorld.completed_activity_occupation_balance. -/
@[clause "19.22"]
theorem result_19_22_completed_activity_occupation_balance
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

/-- 19.22; ORDER L33. P: all displayed instance, input, pulse, state or actual own-noise experiment
data and selected coordinates specify the same-state comparison. E: the named sign,
positive-denominator, active-branch or pulse-handoff checks are exactly the displayed local
domain conditions. The formula gives the complete immediate effect; no later learned episode is
held or ordered. Named parameters and hypotheses: `z`, `z'`, `other`, `g`, `hz`, `hother`,
`increase`, `active`. Existing source: FourReads.own_support_strict. -/
@[clause "19.22" 50]
theorem result_19_22_own_support
    {z z' other g : ℝ} (hz : OfNat.ofNat 0 ≤ z)
      (hother : OfNat.ofNat 0 < other) (increase : z < z') (active : g < z / (z + other)) :
    Max.max (z / (z + other) - g) (OfNat.ofNat 0) < Max.max (z' / (z' + other) - g) (OfNat.ofNat 0) :=
  @MindFormal.FourReads.own_support_strict z z' other g hz hother increase active

/-- 19.22; ORDER L33. P: all displayed instance, input, pulse, state or actual own-noise experiment
data and selected coordinates specify the same-state comparison. E: the named sign,
positive-denominator, active-branch or pulse-handoff checks are exactly the displayed local
domain conditions. The formula gives the complete immediate effect; no later learned episode is
held or ordered. Named parameters and hypotheses: `z`, `P`, `P'`, `g`, `hz`, `hP`, `increase`.
Existing source: FourReads.other_support_antitone. -/
@[clause "19.22" 51]
theorem result_19_22_rival_support
    {z P P' g : ℝ} (hz : OfNat.ofNat 0 ≤ z) (hP : OfNat.ofNat 0 < P)
      (increase : P ≤ P') :
    Max.max (z / P' - g) (OfNat.ofNat 0) ≤ Max.max (z / P - g) (OfNat.ofNat 0) :=
  @MindFormal.FourReads.other_support_antitone z P P' g hz hP increase

/-- 19.22; ORDER L33. P: all displayed instance, input, pulse, state or actual own-noise experiment
data and selected coordinates specify the same-state comparison. E: the named sign,
positive-denominator, active-branch or pulse-handoff checks are exactly the displayed local
domain conditions. The formula gives the complete immediate effect; no later learned episode is
held or ordered. Named parameters and hypotheses: `z`, `P`, `P'`, `g`, `hz`, `hP`, `increase`,
`active`. Existing source: FourReads.floor_support_strict. -/
@[clause "19.22" 52]
theorem result_19_22_floor_support
    {z P P' g : ℝ} (hz : OfNat.ofNat 0 < z) (hP : OfNat.ofNat 0 < P)
      (increase : P < P') (active : g < z / P') :
    Max.max (z / P' - g) (OfNat.ofNat 0) < Max.max (z / P - g) (OfNat.ofNat 0) :=
  @MindFormal.FourReads.floor_support_strict z P P' g hz hP increase active

/-- 19.22; ORDER L33. P: all displayed instance, input, pulse, state or actual own-noise experiment
data and selected coordinates specify the same-state comparison. E: the named sign,
positive-denominator, active-branch or pulse-handoff checks are exactly the displayed local
domain conditions. The formula gives the complete immediate effect; no later learned episode is
held or ordered. Named parameters and hypotheses: `N`, `n`, `T`, `Λ`, `_inst`, `J`, `I`, `M2`,
`u`, `q`, `s`. Existing source: gain_write_change. -/
@[clause "19.22" 53]
theorem result_19_22_gain_direction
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

/-- 19.22; ORDER L33. P: all displayed instance, input, pulse, state or actual own-noise experiment
data and selected coordinates specify the same-state comparison. E: the named sign,
positive-denominator, active-branch or pulse-handoff checks are exactly the displayed local
domain conditions. The formula gives the complete immediate effect; no later learned episode is
held or ordered. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`,
`_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`, `t`, `arrive`, `depart`, `hne`, `harrive`, `hdepart`.
Existing source: Transactions.pulse_handoff_own. -/
@[clause "19.22" 54]
theorem result_19_22_focus_direction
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

/-- 19.22; ORDER L33. P: all displayed instance, input, pulse, state or actual own-noise experiment
data and selected coordinates specify the same-state comparison. E: the named sign,
positive-denominator, active-branch or pulse-handoff checks are exactly the displayed local
domain conditions. The formula gives the complete immediate effect; no later learned episode is
held or ordered. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`,
`_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`, `t`, `u'`, `i`, `b`, `a`. Existing source:
Transactions.delivery_contribution_own. -/
@[clause "19.22" 55]
theorem result_19_22_delivery_direction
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

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: G,hG are any completed Brownian ground; PreparedLoad supplies the same
four-content mind at pools 3,31/10,18/5,9/2,11/2 by changing its third presented input. The
declared annotation, diffuse probability unit, tolerance, action read and deadline remain fixed.
All finite writer, own positive loading, awareness, release, race and failure checks are proved.
The event retains primary delivery and native attention/acts; this is the permitted existential
witness, not a universal comparison between arbitrary minds. Named parameters and hypotheses:
`Ω`, `_inst`, `G`, `hG`, `a`, `b`. Existing source: PreparedLoad.remaining_changes,
PreparedLoad.read_event, PreparedLoad.same_mind. -/
@[clause "19.27" 1]
theorem result_19_27_lose_valid :
    (∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω]
      (G : MindFormal.EquationGround Ω Unit) (hG : MindFormal.CompletedEquationGround G),
      MindFormal.PreparedLoad.annotation (1 : Fin 4) = Bool.true ∧
        MindFormal.PreparedLoad.annotation (0 : Fin 4) = Bool.false ∧
          OfNat.ofNat 1 / OfNat.ofNat 2 <
              G.μ.real
                {ω : Ω |
                  OfNat.ofNat 1 / OfNat.ofNat 5 ≤
                    ((MindFormal.PreparedLoad.trial G hG (1 : Fin 5)).supportHistory ω).x
                      (OfNat.ofNat 3) (1 : Fin 4)} ∧
            ¬OfNat.ofNat 1 / OfNat.ofNat 2 <
                  G.μ.real
                    {ω : Ω |
                      OfNat.ofNat 1 / OfNat.ofNat 5 ≤
                        ((MindFormal.PreparedLoad.trial G hG (2 : Fin 5)).supportHistory ω).x
                          (OfNat.ofNat 3) (1 : Fin 4)} ∧
              OfNat.ofNat 1 / OfNat.ofNat 2 <
                  G.μ.real
                    {ω : Ω |
                      (MindFormal.FourReads.firstMark fun (k : ℕ) =>
                          (MindFormal.PreparedLoad.trial G hG (2 : Fin 5)).supportRecord
                            (OfNat.ofNat 3) Bool.false k ω) =
                        Option.some (1 : Fin 4)} ∧
                OfNat.ofNat 1 / OfNat.ofNat 2 <
                    G.μ.real
                      {ω : Ω |
                        (MindFormal.FourReads.firstMark fun (k : ℕ) =>
                            (MindFormal.PreparedLoad.trial G hG (3 : Fin 5)).supportRecord
                              (OfNat.ofNat 3) Bool.false k ω) =
                          Option.some (0 : Fin 4)} ∧
                  OfNat.ofNat 1 / OfNat.ofNat 2 <
                      G.μ.real
                        {ω : Ω |
                          OfNat.ofNat 1 / OfNat.ofNat 5 ≤
                            ((MindFormal.PreparedLoad.trial G hG (3 : Fin 5)).supportHistory
                                  ω).x
                              (OfNat.ofNat 3) (0 : Fin 4)} ∧
                    ¬OfNat.ofNat 1 / OfNat.ofNat 2 <
                        G.μ.real
                          {ω : Ω |
                            OfNat.ofNat 1 / OfNat.ofNat 5 ≤
                              ((MindFormal.PreparedLoad.trial G hG
                                        (4 : Fin 5)).supportHistory
                                    ω).x
                                (OfNat.ofNat 3) (0 : Fin 4)}) ∧
    (∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] (G : MindFormal.EquationGround Ω Unit)
      (hG : MindFormal.CompletedEquationGround G) (a : Fin (OfNat.ofNat 5)),
      ∃ (good : Set Ω),
        MeasurableSet good ∧
          OfNat.ofNat 1 - (MindFormal.PreparedLoad.ownBox G hG a).errorProbability ≤ G.μ.real good ∧
            ∀ ω ∈ good,
              (∀ (i : Fin (OfNat.ofNat 2)),
                  OfNat.ofNat 1 / OfNat.ofNat 5 ≤
                      ((MindFormal.PreparedLoad.trial G hG a).supportHistory ω).x (OfNat.ofNat 3)
                        (Fin.castLE
                          (by decide)
                          i) ↔
                    if i = (0 : Fin 2) then a.val < OfNat.ofNat 4
                    else a.val < OfNat.ofNat 2) ∧
                (∃ s ∈ Set.Icc (OfNat.ofNat 0) (OfNat.ofNat 3),
                    ∃ (j : Fin (OfNat.ofNat 4)),
                      (MindFormal.PreparedLoad.trial G hG a).supportRecord (OfNat.ofNat 10) Bool.true (OfNat.ofNat 0) ω =
                        (s, Sum.inl j)) ∧
                  (∀ t ∈ Set.Icc (OfNat.ofNat 0) (OfNat.ofNat 3),
                      ∀ (c : Fin (OfNat.ofNat 2)),
                        OfNat.ofNat 0 < ((MindFormal.PreparedLoad.trial G hG a).supportHistory ω).reward t c) ∧
                    (a.val < OfNat.ofNat 4 →
                        ∃ t ∈ Set.Icc (OfNat.ofNat 0) (OfNat.ofNat 3),
                          (MindFormal.PreparedLoad.trial G hG a).supportRecord (OfNat.ofNat 3) Bool.false (OfNat.ofNat 0)
                              ω =
                            (t, Sum.inl (MindFormal.PreparedLoad.winner a))) ∧
                      (a = (4 : Fin 5) →
                          (MindFormal.PreparedLoad.trial G hG a).supportRecord (OfNat.ofNat 3) Bool.false (OfNat.ofNat 0)
                              ω =
                            MindFormal.emptyActionSlot (Fin (OfNat.ofNat 4))) ∧
                        (a = (0 : Fin 5) →
                            (∀ (i : Fin (OfNat.ofNat 2)),
                                |((MindFormal.PreparedLoad.trial G hG a).supportHistory ω).x (OfNat.ofNat 3)
                                          (Fin.castLE
                                            (by decide)
                                            i) /
                                        MindFormal.PreparedLoad.unit -
                                      (MindFormal.PreparedLoad.frequency i).cast| ≤
                                  MindFormal.PreparedLoad.tolerance) ∧
                              |(((MindFormal.PreparedLoad.trial G hG a).supportHistory ω).x (OfNat.ofNat 3)
                                          (0 : Fin 4) +
                                        ((MindFormal.PreparedLoad.trial G hG a).supportHistory ω).x (OfNat.ofNat 3)
                                          (1 : Fin 4)) /
                                      MindFormal.PreparedLoad.unit -
                                    OfNat.ofNat 1| ≤
                                MindFormal.PreparedLoad.tolerance) ∧
                          (a = (1 : Fin 5) →
                            MindFormal.PreparedLoad.tolerance <
                                |((MindFormal.PreparedLoad.trial G hG a).supportHistory ω).x (OfNat.ofNat 3)
                                        (0 : Fin 4) /
                                      MindFormal.PreparedLoad.unit -
                                    (MindFormal.PreparedLoad.frequency (0 : Fin 2)).cast| ∧
                              MindFormal.PreparedLoad.tolerance <
                                |(((MindFormal.PreparedLoad.trial G hG a).supportHistory ω).x (OfNat.ofNat 3)
                                          (0 : Fin 4) +
                                        ((MindFormal.PreparedLoad.trial G hG a).supportHistory ω).x (OfNat.ofNat 3)
                                          (1 : Fin 4)) /
                                      MindFormal.PreparedLoad.unit -
                                    OfNat.ofNat 1|)) ∧
    (∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] (G : MindFormal.EquationGround Ω Unit)
      (hG : MindFormal.CompletedEquationGround G) (a b : Fin (OfNat.ofNat 5)),
      (MindFormal.PreparedLoad.trial G hG a).mind = (MindFormal.PreparedLoad.trial G hG b).mind) :=
  ⟨@MindFormal.PreparedLoad.remaining_changes, @MindFormal.PreparedLoad.read_event, @MindFormal.PreparedLoad.same_mind⟩

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: G,hG are any completed Brownian ground; PreparedLoad supplies the same
four-content mind at pools 3,31/10,18/5,9/2,11/2 by changing its third presented input. The
declared annotation, diffuse probability unit, tolerance, action read and deadline remain fixed.
All finite writer, own positive loading, awareness, release, race and failure checks are proved.
The event retains primary delivery and native attention/acts; this is the permitted existential
witness, not a universal comparison between arbitrary minds. Named parameters and hypotheses:
`Ω`, `_inst`, `G`, `hG`, `a`, `b`. Existing source: PreparedLoad.remaining_changes,
PreparedLoad.read_event, PreparedLoad.same_mind. -/
@[clause "19.27" 2]
theorem result_19_27_remove_false :
    (∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω]
      (G : MindFormal.EquationGround Ω Unit) (hG : MindFormal.CompletedEquationGround G),
      MindFormal.PreparedLoad.annotation (1 : Fin 4) = Bool.true ∧
        MindFormal.PreparedLoad.annotation (0 : Fin 4) = Bool.false ∧
          OfNat.ofNat 1 / OfNat.ofNat 2 <
              G.μ.real
                {ω : Ω |
                  OfNat.ofNat 1 / OfNat.ofNat 5 ≤
                    ((MindFormal.PreparedLoad.trial G hG (1 : Fin 5)).supportHistory ω).x
                      (OfNat.ofNat 3) (1 : Fin 4)} ∧
            ¬OfNat.ofNat 1 / OfNat.ofNat 2 <
                  G.μ.real
                    {ω : Ω |
                      OfNat.ofNat 1 / OfNat.ofNat 5 ≤
                        ((MindFormal.PreparedLoad.trial G hG (2 : Fin 5)).supportHistory ω).x
                          (OfNat.ofNat 3) (1 : Fin 4)} ∧
              OfNat.ofNat 1 / OfNat.ofNat 2 <
                  G.μ.real
                    {ω : Ω |
                      (MindFormal.FourReads.firstMark fun (k : ℕ) =>
                          (MindFormal.PreparedLoad.trial G hG (2 : Fin 5)).supportRecord
                            (OfNat.ofNat 3) Bool.false k ω) =
                        Option.some (1 : Fin 4)} ∧
                OfNat.ofNat 1 / OfNat.ofNat 2 <
                    G.μ.real
                      {ω : Ω |
                        (MindFormal.FourReads.firstMark fun (k : ℕ) =>
                            (MindFormal.PreparedLoad.trial G hG (3 : Fin 5)).supportRecord
                              (OfNat.ofNat 3) Bool.false k ω) =
                          Option.some (0 : Fin 4)} ∧
                  OfNat.ofNat 1 / OfNat.ofNat 2 <
                      G.μ.real
                        {ω : Ω |
                          OfNat.ofNat 1 / OfNat.ofNat 5 ≤
                            ((MindFormal.PreparedLoad.trial G hG (3 : Fin 5)).supportHistory
                                  ω).x
                              (OfNat.ofNat 3) (0 : Fin 4)} ∧
                    ¬OfNat.ofNat 1 / OfNat.ofNat 2 <
                        G.μ.real
                          {ω : Ω |
                            OfNat.ofNat 1 / OfNat.ofNat 5 ≤
                              ((MindFormal.PreparedLoad.trial G hG
                                        (4 : Fin 5)).supportHistory
                                    ω).x
                                (OfNat.ofNat 3) (0 : Fin 4)}) ∧
    (∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] (G : MindFormal.EquationGround Ω Unit)
      (hG : MindFormal.CompletedEquationGround G) (a : Fin (OfNat.ofNat 5)),
      ∃ (good : Set Ω),
        MeasurableSet good ∧
          OfNat.ofNat 1 - (MindFormal.PreparedLoad.ownBox G hG a).errorProbability ≤ G.μ.real good ∧
            ∀ ω ∈ good,
              (∀ (i : Fin (OfNat.ofNat 2)),
                  OfNat.ofNat 1 / OfNat.ofNat 5 ≤
                      ((MindFormal.PreparedLoad.trial G hG a).supportHistory ω).x (OfNat.ofNat 3)
                        (Fin.castLE
                          (by decide)
                          i) ↔
                    if i = (0 : Fin 2) then a.val < OfNat.ofNat 4
                    else a.val < OfNat.ofNat 2) ∧
                (∃ s ∈ Set.Icc (OfNat.ofNat 0) (OfNat.ofNat 3),
                    ∃ (j : Fin (OfNat.ofNat 4)),
                      (MindFormal.PreparedLoad.trial G hG a).supportRecord (OfNat.ofNat 10) Bool.true (OfNat.ofNat 0) ω =
                        (s, Sum.inl j)) ∧
                  (∀ t ∈ Set.Icc (OfNat.ofNat 0) (OfNat.ofNat 3),
                      ∀ (c : Fin (OfNat.ofNat 2)),
                        OfNat.ofNat 0 < ((MindFormal.PreparedLoad.trial G hG a).supportHistory ω).reward t c) ∧
                    (a.val < OfNat.ofNat 4 →
                        ∃ t ∈ Set.Icc (OfNat.ofNat 0) (OfNat.ofNat 3),
                          (MindFormal.PreparedLoad.trial G hG a).supportRecord (OfNat.ofNat 3) Bool.false (OfNat.ofNat 0)
                              ω =
                            (t, Sum.inl (MindFormal.PreparedLoad.winner a))) ∧
                      (a = (4 : Fin 5) →
                          (MindFormal.PreparedLoad.trial G hG a).supportRecord (OfNat.ofNat 3) Bool.false (OfNat.ofNat 0)
                              ω =
                            MindFormal.emptyActionSlot (Fin (OfNat.ofNat 4))) ∧
                        (a = (0 : Fin 5) →
                            (∀ (i : Fin (OfNat.ofNat 2)),
                                |((MindFormal.PreparedLoad.trial G hG a).supportHistory ω).x (OfNat.ofNat 3)
                                          (Fin.castLE
                                            (by decide)
                                            i) /
                                        MindFormal.PreparedLoad.unit -
                                      (MindFormal.PreparedLoad.frequency i).cast| ≤
                                  MindFormal.PreparedLoad.tolerance) ∧
                              |(((MindFormal.PreparedLoad.trial G hG a).supportHistory ω).x (OfNat.ofNat 3)
                                          (0 : Fin 4) +
                                        ((MindFormal.PreparedLoad.trial G hG a).supportHistory ω).x (OfNat.ofNat 3)
                                          (1 : Fin 4)) /
                                      MindFormal.PreparedLoad.unit -
                                    OfNat.ofNat 1| ≤
                                MindFormal.PreparedLoad.tolerance) ∧
                          (a = (1 : Fin 5) →
                            MindFormal.PreparedLoad.tolerance <
                                |((MindFormal.PreparedLoad.trial G hG a).supportHistory ω).x (OfNat.ofNat 3)
                                        (0 : Fin 4) /
                                      MindFormal.PreparedLoad.unit -
                                    (MindFormal.PreparedLoad.frequency (0 : Fin 2)).cast| ∧
                              MindFormal.PreparedLoad.tolerance <
                                |(((MindFormal.PreparedLoad.trial G hG a).supportHistory ω).x (OfNat.ofNat 3)
                                          (0 : Fin 4) +
                                        ((MindFormal.PreparedLoad.trial G hG a).supportHistory ω).x (OfNat.ofNat 3)
                                          (1 : Fin 4)) /
                                      MindFormal.PreparedLoad.unit -
                                    OfNat.ofNat 1|)) ∧
    (∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] (G : MindFormal.EquationGround Ω Unit)
      (hG : MindFormal.CompletedEquationGround G) (a b : Fin (OfNat.ofNat 5)),
      (MindFormal.PreparedLoad.trial G hG a).mind = (MindFormal.PreparedLoad.trial G hG b).mind) :=
  ⟨@MindFormal.PreparedLoad.remaining_changes, @MindFormal.PreparedLoad.read_event, @MindFormal.PreparedLoad.same_mind⟩

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: G,hG are any completed Brownian ground; PreparedLoad supplies the same
four-content mind at pools 3,31/10,18/5,9/2,11/2 by changing its third presented input. The
declared annotation, diffuse probability unit, tolerance, action read and deadline remain fixed.
All finite writer, own positive loading, awareness, release, race and failure checks are proved.
The event retains primary delivery and native attention/acts; this is the permitted existential
witness, not a universal comparison between arbitrary minds. Named parameters and hypotheses:
`Ω`, `_inst`, `G`, `hG`, `a`, `b`. Existing source: PreparedLoad.calibration_change,
PreparedLoad.read_event, PreparedLoad.same_mind. -/
@[clause "19.27" 3]
theorem result_19_27_lose_calibration :
    (∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω]
      (G : MindFormal.EquationGround Ω Unit) (hG : MindFormal.CompletedEquationGround G),
      OfNat.ofNat 1 / OfNat.ofNat 2 <
          G.μ.real
            {ω : Ω |
              (∀ (i : Fin (OfNat.ofNat 2)),
                  |((MindFormal.PreparedLoad.trial G hG (0 : Fin 5)).supportHistory ω).x
                            (OfNat.ofNat 3)
                            (Fin.castLE
                              (by decide)
                              i) /
                          MindFormal.PreparedLoad.unit -
                        (MindFormal.PreparedLoad.frequency i).cast| ≤
                    MindFormal.PreparedLoad.tolerance) ∧
                |(((MindFormal.PreparedLoad.trial G hG (0 : Fin 5)).supportHistory ω).x
                            (OfNat.ofNat 3) (0 : Fin 4) +
                          ((MindFormal.PreparedLoad.trial G hG (0 : Fin 5)).supportHistory
                                ω).x
                            (OfNat.ofNat 3) (1 : Fin 4)) /
                        MindFormal.PreparedLoad.unit -
                      OfNat.ofNat 1| ≤
                  MindFormal.PreparedLoad.tolerance} ∧
        OfNat.ofNat 1 / OfNat.ofNat 2 <
          G.μ.real
            {ω : Ω |
              MindFormal.PreparedLoad.tolerance <
                  |((MindFormal.PreparedLoad.trial G hG (1 : Fin 5)).supportHistory ω).x
                          (OfNat.ofNat 3) (0 : Fin 4) /
                        MindFormal.PreparedLoad.unit -
                      (MindFormal.PreparedLoad.frequency (0 : Fin 2)).cast| ∧
                MindFormal.PreparedLoad.tolerance <
                  |(((MindFormal.PreparedLoad.trial G hG (1 : Fin 5)).supportHistory ω).x
                            (OfNat.ofNat 3) (0 : Fin 4) +
                          ((MindFormal.PreparedLoad.trial G hG (1 : Fin 5)).supportHistory
                                ω).x
                            (OfNat.ofNat 3) (1 : Fin 4)) /
                        MindFormal.PreparedLoad.unit -
                      OfNat.ofNat 1|}) ∧
    (∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] (G : MindFormal.EquationGround Ω Unit)
      (hG : MindFormal.CompletedEquationGround G) (a : Fin (OfNat.ofNat 5)),
      ∃ (good : Set Ω),
        MeasurableSet good ∧
          OfNat.ofNat 1 - (MindFormal.PreparedLoad.ownBox G hG a).errorProbability ≤ G.μ.real good ∧
            ∀ ω ∈ good,
              (∀ (i : Fin (OfNat.ofNat 2)),
                  OfNat.ofNat 1 / OfNat.ofNat 5 ≤
                      ((MindFormal.PreparedLoad.trial G hG a).supportHistory ω).x (OfNat.ofNat 3)
                        (Fin.castLE
                          (by decide)
                          i) ↔
                    if i = (0 : Fin 2) then a.val < OfNat.ofNat 4
                    else a.val < OfNat.ofNat 2) ∧
                (∃ s ∈ Set.Icc (OfNat.ofNat 0) (OfNat.ofNat 3),
                    ∃ (j : Fin (OfNat.ofNat 4)),
                      (MindFormal.PreparedLoad.trial G hG a).supportRecord (OfNat.ofNat 10) Bool.true (OfNat.ofNat 0) ω =
                        (s, Sum.inl j)) ∧
                  (∀ t ∈ Set.Icc (OfNat.ofNat 0) (OfNat.ofNat 3),
                      ∀ (c : Fin (OfNat.ofNat 2)),
                        OfNat.ofNat 0 < ((MindFormal.PreparedLoad.trial G hG a).supportHistory ω).reward t c) ∧
                    (a.val < OfNat.ofNat 4 →
                        ∃ t ∈ Set.Icc (OfNat.ofNat 0) (OfNat.ofNat 3),
                          (MindFormal.PreparedLoad.trial G hG a).supportRecord (OfNat.ofNat 3) Bool.false (OfNat.ofNat 0)
                              ω =
                            (t, Sum.inl (MindFormal.PreparedLoad.winner a))) ∧
                      (a = (4 : Fin 5) →
                          (MindFormal.PreparedLoad.trial G hG a).supportRecord (OfNat.ofNat 3) Bool.false (OfNat.ofNat 0)
                              ω =
                            MindFormal.emptyActionSlot (Fin (OfNat.ofNat 4))) ∧
                        (a = (0 : Fin 5) →
                            (∀ (i : Fin (OfNat.ofNat 2)),
                                |((MindFormal.PreparedLoad.trial G hG a).supportHistory ω).x (OfNat.ofNat 3)
                                          (Fin.castLE
                                            (by decide)
                                            i) /
                                        MindFormal.PreparedLoad.unit -
                                      (MindFormal.PreparedLoad.frequency i).cast| ≤
                                  MindFormal.PreparedLoad.tolerance) ∧
                              |(((MindFormal.PreparedLoad.trial G hG a).supportHistory ω).x (OfNat.ofNat 3)
                                          (0 : Fin 4) +
                                        ((MindFormal.PreparedLoad.trial G hG a).supportHistory ω).x (OfNat.ofNat 3)
                                          (1 : Fin 4)) /
                                      MindFormal.PreparedLoad.unit -
                                    OfNat.ofNat 1| ≤
                                MindFormal.PreparedLoad.tolerance) ∧
                          (a = (1 : Fin 5) →
                            MindFormal.PreparedLoad.tolerance <
                                |((MindFormal.PreparedLoad.trial G hG a).supportHistory ω).x (OfNat.ofNat 3)
                                        (0 : Fin 4) /
                                      MindFormal.PreparedLoad.unit -
                                    (MindFormal.PreparedLoad.frequency (0 : Fin 2)).cast| ∧
                              MindFormal.PreparedLoad.tolerance <
                                |(((MindFormal.PreparedLoad.trial G hG a).supportHistory ω).x (OfNat.ofNat 3)
                                          (0 : Fin 4) +
                                        ((MindFormal.PreparedLoad.trial G hG a).supportHistory ω).x (OfNat.ofNat 3)
                                          (1 : Fin 4)) /
                                      MindFormal.PreparedLoad.unit -
                                    OfNat.ofNat 1|)) ∧
    (∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] (G : MindFormal.EquationGround Ω Unit)
      (hG : MindFormal.CompletedEquationGround G) (a b : Fin (OfNat.ofNat 5)),
      (MindFormal.PreparedLoad.trial G hG a).mind = (MindFormal.PreparedLoad.trial G hG b).mind) :=
  ⟨@MindFormal.PreparedLoad.calibration_change, @MindFormal.PreparedLoad.read_event, @MindFormal.PreparedLoad.same_mind⟩

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: G,hG are any completed Brownian ground; PreparedLoad supplies the same
four-content mind at pools 3,31/10,18/5,9/2,11/2 by changing its third presented input. The
declared annotation, diffuse probability unit, tolerance, action read and deadline remain fixed.
All finite writer, own positive loading, awareness, release, race and failure checks are proved.
The event retains primary delivery and native attention/acts; this is the permitted existential
witness, not a universal comparison between arbitrary minds. Named parameters and hypotheses:
`Ω`, `_inst`, `G`, `hG`, `a`, `b`. Existing source: PreparedLoad.remaining_changes,
PreparedLoad.read_event, PreparedLoad.same_mind. -/
@[clause "19.27" 4]
theorem result_19_27_reverse_act :
    (∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω]
      (G : MindFormal.EquationGround Ω Unit) (hG : MindFormal.CompletedEquationGround G),
      MindFormal.PreparedLoad.annotation (1 : Fin 4) = Bool.true ∧
        MindFormal.PreparedLoad.annotation (0 : Fin 4) = Bool.false ∧
          OfNat.ofNat 1 / OfNat.ofNat 2 <
              G.μ.real
                {ω : Ω |
                  OfNat.ofNat 1 / OfNat.ofNat 5 ≤
                    ((MindFormal.PreparedLoad.trial G hG (1 : Fin 5)).supportHistory ω).x
                      (OfNat.ofNat 3) (1 : Fin 4)} ∧
            ¬OfNat.ofNat 1 / OfNat.ofNat 2 <
                  G.μ.real
                    {ω : Ω |
                      OfNat.ofNat 1 / OfNat.ofNat 5 ≤
                        ((MindFormal.PreparedLoad.trial G hG (2 : Fin 5)).supportHistory ω).x
                          (OfNat.ofNat 3) (1 : Fin 4)} ∧
              OfNat.ofNat 1 / OfNat.ofNat 2 <
                  G.μ.real
                    {ω : Ω |
                      (MindFormal.FourReads.firstMark fun (k : ℕ) =>
                          (MindFormal.PreparedLoad.trial G hG (2 : Fin 5)).supportRecord
                            (OfNat.ofNat 3) Bool.false k ω) =
                        Option.some (1 : Fin 4)} ∧
                OfNat.ofNat 1 / OfNat.ofNat 2 <
                    G.μ.real
                      {ω : Ω |
                        (MindFormal.FourReads.firstMark fun (k : ℕ) =>
                            (MindFormal.PreparedLoad.trial G hG (3 : Fin 5)).supportRecord
                              (OfNat.ofNat 3) Bool.false k ω) =
                          Option.some (0 : Fin 4)} ∧
                  OfNat.ofNat 1 / OfNat.ofNat 2 <
                      G.μ.real
                        {ω : Ω |
                          OfNat.ofNat 1 / OfNat.ofNat 5 ≤
                            ((MindFormal.PreparedLoad.trial G hG (3 : Fin 5)).supportHistory
                                  ω).x
                              (OfNat.ofNat 3) (0 : Fin 4)} ∧
                    ¬OfNat.ofNat 1 / OfNat.ofNat 2 <
                        G.μ.real
                          {ω : Ω |
                            OfNat.ofNat 1 / OfNat.ofNat 5 ≤
                              ((MindFormal.PreparedLoad.trial G hG
                                        (4 : Fin 5)).supportHistory
                                    ω).x
                                (OfNat.ofNat 3) (0 : Fin 4)}) ∧
    (∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] (G : MindFormal.EquationGround Ω Unit)
      (hG : MindFormal.CompletedEquationGround G) (a : Fin (OfNat.ofNat 5)),
      ∃ (good : Set Ω),
        MeasurableSet good ∧
          OfNat.ofNat 1 - (MindFormal.PreparedLoad.ownBox G hG a).errorProbability ≤ G.μ.real good ∧
            ∀ ω ∈ good,
              (∀ (i : Fin (OfNat.ofNat 2)),
                  OfNat.ofNat 1 / OfNat.ofNat 5 ≤
                      ((MindFormal.PreparedLoad.trial G hG a).supportHistory ω).x (OfNat.ofNat 3)
                        (Fin.castLE
                          (by decide)
                          i) ↔
                    if i = (0 : Fin 2) then a.val < OfNat.ofNat 4
                    else a.val < OfNat.ofNat 2) ∧
                (∃ s ∈ Set.Icc (OfNat.ofNat 0) (OfNat.ofNat 3),
                    ∃ (j : Fin (OfNat.ofNat 4)),
                      (MindFormal.PreparedLoad.trial G hG a).supportRecord (OfNat.ofNat 10) Bool.true (OfNat.ofNat 0) ω =
                        (s, Sum.inl j)) ∧
                  (∀ t ∈ Set.Icc (OfNat.ofNat 0) (OfNat.ofNat 3),
                      ∀ (c : Fin (OfNat.ofNat 2)),
                        OfNat.ofNat 0 < ((MindFormal.PreparedLoad.trial G hG a).supportHistory ω).reward t c) ∧
                    (a.val < OfNat.ofNat 4 →
                        ∃ t ∈ Set.Icc (OfNat.ofNat 0) (OfNat.ofNat 3),
                          (MindFormal.PreparedLoad.trial G hG a).supportRecord (OfNat.ofNat 3) Bool.false (OfNat.ofNat 0)
                              ω =
                            (t, Sum.inl (MindFormal.PreparedLoad.winner a))) ∧
                      (a = (4 : Fin 5) →
                          (MindFormal.PreparedLoad.trial G hG a).supportRecord (OfNat.ofNat 3) Bool.false (OfNat.ofNat 0)
                              ω =
                            MindFormal.emptyActionSlot (Fin (OfNat.ofNat 4))) ∧
                        (a = (0 : Fin 5) →
                            (∀ (i : Fin (OfNat.ofNat 2)),
                                |((MindFormal.PreparedLoad.trial G hG a).supportHistory ω).x (OfNat.ofNat 3)
                                          (Fin.castLE
                                            (by decide)
                                            i) /
                                        MindFormal.PreparedLoad.unit -
                                      (MindFormal.PreparedLoad.frequency i).cast| ≤
                                  MindFormal.PreparedLoad.tolerance) ∧
                              |(((MindFormal.PreparedLoad.trial G hG a).supportHistory ω).x (OfNat.ofNat 3)
                                          (0 : Fin 4) +
                                        ((MindFormal.PreparedLoad.trial G hG a).supportHistory ω).x (OfNat.ofNat 3)
                                          (1 : Fin 4)) /
                                      MindFormal.PreparedLoad.unit -
                                    OfNat.ofNat 1| ≤
                                MindFormal.PreparedLoad.tolerance) ∧
                          (a = (1 : Fin 5) →
                            MindFormal.PreparedLoad.tolerance <
                                |((MindFormal.PreparedLoad.trial G hG a).supportHistory ω).x (OfNat.ofNat 3)
                                        (0 : Fin 4) /
                                      MindFormal.PreparedLoad.unit -
                                    (MindFormal.PreparedLoad.frequency (0 : Fin 2)).cast| ∧
                              MindFormal.PreparedLoad.tolerance <
                                |(((MindFormal.PreparedLoad.trial G hG a).supportHistory ω).x (OfNat.ofNat 3)
                                          (0 : Fin 4) +
                                        ((MindFormal.PreparedLoad.trial G hG a).supportHistory ω).x (OfNat.ofNat 3)
                                          (1 : Fin 4)) /
                                      MindFormal.PreparedLoad.unit -
                                    OfNat.ofNat 1|)) ∧
    (∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] (G : MindFormal.EquationGround Ω Unit)
      (hG : MindFormal.CompletedEquationGround G) (a b : Fin (OfNat.ofNat 5)),
      (MindFormal.PreparedLoad.trial G hG a).mind = (MindFormal.PreparedLoad.trial G hG b).mind) :=
  ⟨@MindFormal.PreparedLoad.remaining_changes, @MindFormal.PreparedLoad.read_event, @MindFormal.PreparedLoad.same_mind⟩

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: G,hG are any completed Brownian ground; PreparedLoad supplies the same
four-content mind at pools 3,31/10,18/5,9/2,11/2 by changing its third presented input. The
declared annotation, diffuse probability unit, tolerance, action read and deadline remain fixed.
All finite writer, own positive loading, awareness, release, race and failure checks are proved.
The event retains primary delivery and native attention/acts; this is the permitted existential
witness, not a universal comparison between arbitrary minds. Named parameters and hypotheses:
`Ω`, `_inst`, `G`, `hG`, `a`, `b`. Existing source: PreparedLoad.distinct_intervals,
PreparedLoad.read_event, PreparedLoad.same_mind. -/
@[clause "19.27" 5]
theorem result_19_27_distinct_intervals :
    (StrictMono MindFormal.PreparedLoad.pools ∧
      Function.Injective fun (k : Fin (OfNat.ofNat 4)) =>
        (MindFormal.PreparedLoad.pools k.castSucc, MindFormal.PreparedLoad.pools k.succ)) ∧
    (∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] (G : MindFormal.EquationGround Ω Unit)
      (hG : MindFormal.CompletedEquationGround G) (a : Fin (OfNat.ofNat 5)),
      ∃ (good : Set Ω),
        MeasurableSet good ∧
          OfNat.ofNat 1 - (MindFormal.PreparedLoad.ownBox G hG a).errorProbability ≤ G.μ.real good ∧
            ∀ ω ∈ good,
              (∀ (i : Fin (OfNat.ofNat 2)),
                  OfNat.ofNat 1 / OfNat.ofNat 5 ≤
                      ((MindFormal.PreparedLoad.trial G hG a).supportHistory ω).x (OfNat.ofNat 3)
                        (Fin.castLE
                          (by decide)
                          i) ↔
                    if i = (0 : Fin 2) then a.val < OfNat.ofNat 4
                    else a.val < OfNat.ofNat 2) ∧
                (∃ s ∈ Set.Icc (OfNat.ofNat 0) (OfNat.ofNat 3),
                    ∃ (j : Fin (OfNat.ofNat 4)),
                      (MindFormal.PreparedLoad.trial G hG a).supportRecord (OfNat.ofNat 10) Bool.true (OfNat.ofNat 0) ω =
                        (s, Sum.inl j)) ∧
                  (∀ t ∈ Set.Icc (OfNat.ofNat 0) (OfNat.ofNat 3),
                      ∀ (c : Fin (OfNat.ofNat 2)),
                        OfNat.ofNat 0 < ((MindFormal.PreparedLoad.trial G hG a).supportHistory ω).reward t c) ∧
                    (a.val < OfNat.ofNat 4 →
                        ∃ t ∈ Set.Icc (OfNat.ofNat 0) (OfNat.ofNat 3),
                          (MindFormal.PreparedLoad.trial G hG a).supportRecord (OfNat.ofNat 3) Bool.false (OfNat.ofNat 0)
                              ω =
                            (t, Sum.inl (MindFormal.PreparedLoad.winner a))) ∧
                      (a = (4 : Fin 5) →
                          (MindFormal.PreparedLoad.trial G hG a).supportRecord (OfNat.ofNat 3) Bool.false (OfNat.ofNat 0)
                              ω =
                            MindFormal.emptyActionSlot (Fin (OfNat.ofNat 4))) ∧
                        (a = (0 : Fin 5) →
                            (∀ (i : Fin (OfNat.ofNat 2)),
                                |((MindFormal.PreparedLoad.trial G hG a).supportHistory ω).x (OfNat.ofNat 3)
                                          (Fin.castLE
                                            (by decide)
                                            i) /
                                        MindFormal.PreparedLoad.unit -
                                      (MindFormal.PreparedLoad.frequency i).cast| ≤
                                  MindFormal.PreparedLoad.tolerance) ∧
                              |(((MindFormal.PreparedLoad.trial G hG a).supportHistory ω).x (OfNat.ofNat 3)
                                          (0 : Fin 4) +
                                        ((MindFormal.PreparedLoad.trial G hG a).supportHistory ω).x (OfNat.ofNat 3)
                                          (1 : Fin 4)) /
                                      MindFormal.PreparedLoad.unit -
                                    OfNat.ofNat 1| ≤
                                MindFormal.PreparedLoad.tolerance) ∧
                          (a = (1 : Fin 5) →
                            MindFormal.PreparedLoad.tolerance <
                                |((MindFormal.PreparedLoad.trial G hG a).supportHistory ω).x (OfNat.ofNat 3)
                                        (0 : Fin 4) /
                                      MindFormal.PreparedLoad.unit -
                                    (MindFormal.PreparedLoad.frequency (0 : Fin 2)).cast| ∧
                              MindFormal.PreparedLoad.tolerance <
                                |(((MindFormal.PreparedLoad.trial G hG a).supportHistory ω).x (OfNat.ofNat 3)
                                          (0 : Fin 4) +
                                        ((MindFormal.PreparedLoad.trial G hG a).supportHistory ω).x (OfNat.ofNat 3)
                                          (1 : Fin 4)) /
                                      MindFormal.PreparedLoad.unit -
                                    OfNat.ofNat 1|)) ∧
    (∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] (G : MindFormal.EquationGround Ω Unit)
      (hG : MindFormal.CompletedEquationGround G) (a b : Fin (OfNat.ofNat 5)),
      (MindFormal.PreparedLoad.trial G hG a).mind = (MindFormal.PreparedLoad.trial G hG b).mind) :=
  ⟨@MindFormal.PreparedLoad.distinct_intervals, @MindFormal.PreparedLoad.read_event, @MindFormal.PreparedLoad.same_mind⟩

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: E is the complete admitted own-noise experiment at its ordinary floor,
B,C,R the existing finite box/load/output certificates where used. E: all displayed horizon,
coefficient, input, clock and strict read margins are named. Every native writer, focus and
action return continues. P: omega,t,i select the realized history. E: t is nonnegative. The full
unknown support course and reflected innovation remain; this identity is not a closed form for
its distribution. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`,
`_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`, `i`, `t`, `ht`. Existing source:
StateExperiment.support_integrating_factor. -/
@[clause "19.27"]
theorem result_19_27_support_integrating_factor
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ}
      {T : Type u_2} {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N) (t : ℝ) (ht : OfNat.ofNat 0 ≤ t) :
    have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
      G.x t i =
        MindFormal.expConv G.data.activity.ν (G.x (OfNat.ofNat 0) i)
            (fun (s : ℝ) => G.target i s - E.supportInnovation ω i s) t +
          E.supportInnovation ω i t :=
  @MindFormal.StateExperiment.support_integrating_factor Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω i t ht

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: E is the complete admitted own-noise experiment at its ordinary floor,
B,C,R the existing finite box/load/output certificates where used. E: all displayed horizon,
coefficient, input, clock and strict read margins are named. Every native writer, focus and
action return continues. E: hgood,hstream,hbox,hk,ht supply the existing coefficient-box event,
cell and time domain. The formula pairs the own lower bound with all rival upper bounds, and
conversely. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`,
`_inst_2`, `_inst_3`, `E`, `H`, `B`, `C`, `ω`, `hω`, `hs`, `hb`, `k`, `hk`, `t`, `ht`, `i`.
Existing source: FourReads.target_rectangle_own. -/
@[clause "19.27"]
theorem result_19_27_target_rectangle_own
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      {E : MindFormal.StateExperiment Ω N n T Λ J} {H : NNReal} {B : MindFormal.OwnBox E H}
      (C : MindFormal.LoadComparison B) {ω : Ω} (hω : E.own.data.toPhysicalNoiseData.Good ω) (hs : ω ∈ B.stream)
      (hb :
        ∀ t ∈ Set.Icc (OfNat.ofNat 0) H.toReal,
          MindFormal.InCorridorBox (E.start.state ω).val B.X B.Xr B.ρW B.ρv (DFunLike.coe (E.supportHistory ω).state t))
      {k : ℕ} (hk : k < C.cells) {t : ℝ} (ht : t ∈ Set.Ioo (C.cut k) (C.cut (k + OfNat.ofNat 1))) (i : Fin N) :
    MindFormal.FourReads.targetLower C k i ≤ (E.supportHistory ω).target i t ∧
        (E.supportHistory ω).target i t ≤ MindFormal.FourReads.targetUpper C k i :=
  @MindFormal.FourReads.target_rectangle_own Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E H B C ω hω hs hb k hk t ht i

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: E is the complete admitted own-noise experiment at its ordinary floor,
B,C,R the existing finite box/load/output certificates where used. E: all displayed horizon,
coefficient, input, clock and strict read margins are named. Every native writer, focus and
action return continues. The same event carries every port and every time without an
independence assumption. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`,
`_inst_1`, `_inst_2`, `_inst_3`, `E`, `H`, `B`, `C`, `hH`. Existing source:
FourReads.monotone_event. -/
@[clause "19.27"]
theorem result_19_27_monotone_event
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      {E : MindFormal.StateExperiment Ω N n T Λ J} {H : NNReal} {B : MindFormal.OwnBox E H}
      (C : MindFormal.LoadComparison B) (hH : H ≤ E.horizon) :
    ∃ (good : Set Ω),
        MeasurableSet good ∧
          OfNat.ofNat 1 - B.errorProbability ≤ E.ground.μ.real good ∧
            ∀ ω ∈ good,
              ∀ t ∈ Set.Icc (OfNat.ofNat 0) H.toReal,
                ∀ (i : Fin N),
                  MindFormal.FourReads.activityLower C i t ≤ (E.supportHistory ω).x t i ∧
                    (E.supportHistory ω).x t i ≤ MindFormal.FourReads.activityUpper C i t :=
  @MindFormal.FourReads.monotone_event Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E H B C hH

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: E is the complete admitted own-noise experiment at its ordinary floor,
B,C,R the existing finite box/load/output certificates where used. E: all displayed horizon,
coefficient, input, clock and strict read margins are named. Every native writer, focus and
action return continues. E: the one-cell hold, positive adjusted requirement, strict floor
inequality and failure below one half are retained; positive parts are not silently dropped
outside the stated domain. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`,
`J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `H`, `B`, `C`, `hH`, `one`, `hH0`, `i`, `α`,
`failure`, `hr`, `floor`. Existing source: FourReads.positive_floor_majority. -/
@[clause "19.27"]
theorem result_19_27_positive_floor_majority
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      {E : MindFormal.StateExperiment Ω N n T Λ J} {H : NNReal} {B : MindFormal.OwnBox E H}
      (C : MindFormal.LoadComparison B) (hH : H ≤ E.horizon) (one : C.cells = OfNat.ofNat 1) (hH0 : OfNat.ofNat 0 < H)
      (i : Fin N) (α : ℝ) (failure : B.errorProbability < OfNat.ofNat 1 / OfNat.ofNat 2)
      (hr :
        OfNat.ofNat 0 <
          α - Real.exp (-E.mind.activity.ν * H.toReal) * (C.start i - C.startError i) +
            OfNat.ofNat 2 * B.allowance (Sum.inr (Sum.inl i)))
      (floor :
        E.mind.activity.σ <
          MindFormal.FourReads.supportLower C (OfNat.ofNat 0) i *
                (OfNat.ofNat 1 -
                  (E.mind.activity.g +
                    (α - Real.exp (-E.mind.activity.ν * H.toReal) * (C.start i - C.startError i) +
                        OfNat.ofNat 2 * B.allowance (Sum.inr (Sum.inl i))) /
                      MindFormal.LoadRegions.rise E.mind.activity.ν H.toReal)) /
              (E.mind.activity.g +
                (α - Real.exp (-E.mind.activity.ν * H.toReal) * (C.start i - C.startError i) +
                    OfNat.ofNat 2 * B.allowance (Sum.inr (Sum.inl i))) /
                  MindFormal.LoadRegions.rise E.mind.activity.ν H.toReal) -
            ∑ j ∈ Finset.univ.erase i, MindFormal.FourReads.supportUpper C (OfNat.ofNat 0) j) :
    OfNat.ofNat 1 / OfNat.ofNat 2 < E.ground.μ.real {ω : Ω | α ≤ (E.supportHistory ω).x H.toReal i} :=
  @MindFormal.FourReads.positive_floor_majority Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E H B C hH one hH0 i α failure hr floor

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: E is the complete admitted own-noise experiment at its ordinary floor,
B,C,R the existing finite box/load/output certificates where used. E: all displayed horizon,
coefficient, input, clock and strict read margins are named. Every native writer, focus and
action return continues. E: the one-cell hold, positive adjusted requirement, strict floor
inequality and failure below one half are retained; positive parts are not silently dropped
outside the stated domain. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`,
`J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `H`, `B`, `C`, `hH`, `one`, `hH0`, `i`, `α`,
`failure`, `hr`, `floor`. Existing source: FourReads.negative_floor_majority. -/
@[clause "19.27"]
theorem result_19_27_negative_floor_majority
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      {E : MindFormal.StateExperiment Ω N n T Λ J} {H : NNReal} {B : MindFormal.OwnBox E H}
      (C : MindFormal.LoadComparison B) (hH : H ≤ E.horizon) (one : C.cells = OfNat.ofNat 1) (hH0 : OfNat.ofNat 0 < H)
      (i : Fin N) (α : ℝ) (failure : B.errorProbability < OfNat.ofNat 1 / OfNat.ofNat 2)
      (hr :
        OfNat.ofNat 0 <
          α - Real.exp (-E.mind.activity.ν * H.toReal) * (C.start i + C.startError i) -
            OfNat.ofNat 2 * B.allowance (Sum.inr (Sum.inl i)))
      (floor :
        MindFormal.FourReads.supportUpper C (OfNat.ofNat 0) i *
                (OfNat.ofNat 1 -
                  (E.mind.activity.g +
                    (α - Real.exp (-E.mind.activity.ν * H.toReal) * (C.start i + C.startError i) -
                        OfNat.ofNat 2 * B.allowance (Sum.inr (Sum.inl i))) /
                      MindFormal.LoadRegions.rise E.mind.activity.ν H.toReal)) /
              (E.mind.activity.g +
                (α - Real.exp (-E.mind.activity.ν * H.toReal) * (C.start i + C.startError i) -
                    OfNat.ofNat 2 * B.allowance (Sum.inr (Sum.inl i))) /
                  MindFormal.LoadRegions.rise E.mind.activity.ν H.toReal) -
            ∑ j ∈ Finset.univ.erase i, MindFormal.FourReads.supportLower C (OfNat.ofNat 0) j <
          E.mind.activity.σ) :
    E.ground.μ.real {ω : Ω | α ≤ (E.supportHistory ω).x H.toReal i} < OfNat.ofNat 1 / OfNat.ofNat 2 :=
  @MindFormal.FourReads.negative_floor_majority Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E H B C hH one hH0 i α failure hr floor

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: E is the complete admitted own-noise experiment at its ordinary floor,
B,C,R the existing finite box/load/output certificates where used. E: all displayed horizon,
coefficient, input, clock and strict read margins are named. Every native writer, focus and
action return continues. P: t,i are arbitrary. Nonnegative floor activity proves the zero-bar
event directly, with no finite certificate or loading restriction. Named parameters and
hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `t`,
`i`. Existing source: FourReads.zero_bar_majority. -/
@[clause "19.27" 11]
theorem result_19_27_zero_bar_majority
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (t : ℝ) (i : Fin N) :
    E.ground.μ.real {ω : Ω | OfNat.ofNat 0 ≤ (E.supportHistory ω).x t i} = OfNat.ofNat 1 :=
  @MindFormal.FourReads.zero_bar_majority Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E t i

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: E is the complete admitted own-noise experiment at its ordinary floor,
B,C,R the existing finite box/load/output certificates where used. E: all displayed horizon,
coefficient, input, clock and strict read margins are named. Every native writer, focus and
action return continues. P: the complete finite signed coefficient/time battery and positive
reporting unit are declared. Both conclusions use the same summed activity bill. Named
parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`,
`_inst_3`, `E`, `H`, `B`, `A`, `_inst_4`, `C`, `hH`, `χ`, `hχ`, `label`, `time`, `γ`, `htime`,
`p`, `ε`. Existing source: FourReads.contrast_tolerance. -/
@[clause "19.27"]
theorem result_19_27_probability_certificate
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      {E : MindFormal.StateExperiment Ω N n T Λ J} {H : NNReal} {B : MindFormal.OwnBox E H} {A : Type u_5}
      [_inst_4 : Fintype A] (C : MindFormal.LoadComparison B) (hH : H ≤ E.horizon) (χ : ℝ) (hχ : OfNat.ofNat 0 < χ)
      (label : A → Fin N) (time γ : A → ℝ) (htime : ∀ (a : A), time a ∈ Set.Icc (OfNat.ofNat 0) H.toReal) (p ε : ℝ) :
    have ref : ℝ := ∑ a : A, γ a * (C.reference (label a) (time a) / χ);
      have bill : ℝ := ∑ a : A, |γ a| * (C.activityError (label a) (time a) / χ);
      have actual : (ω : Ω) → ℝ := fun (ω : Ω) => ∑ a : A, γ a * ((E.supportHistory ω).x (time a) (label a) / χ);
      ∃ (good : Set Ω),
        MeasurableSet good ∧
          OfNat.ofNat 1 - B.errorProbability ≤ E.ground.μ.real good ∧
            ∀ ω ∈ good, (|ref - p| + bill ≤ ε → |actual ω - p| ≤ ε) ∧ (ε < |ref - p| - bill → ε < |actual ω - p|) :=
  @MindFormal.FourReads.contrast_tolerance Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E H B A _inst_4 C hH χ hχ label time γ htime p ε

/-- 19.27; ORDER L33. P: E is the complete admitted own-noise experiment at its ordinary floor,
B,C,R the existing finite box/load/output certificates where used. E: all displayed horizon,
coefficient, input, clock and strict read margins are named. Every native writer, focus and
action return continues. P: the complete finite signed coefficient/time battery and positive
reporting unit are declared. Both conclusions use the same summed activity bill. Named
parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`,
`_inst_3`, `E`, `H`, `B`, `A`, `_inst_4`, `C`, `hH`, `χ`, `hχ`, `label`, `time`, `γ`, `htime`,
`p`, `ε`. Existing source: FourReads.contrast_tolerance. -/
@[clause "19.27"]
theorem result_19_27_probability_violation_certificate
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      {E : MindFormal.StateExperiment Ω N n T Λ J} {H : NNReal} {B : MindFormal.OwnBox E H} {A : Type u_5}
      [_inst_4 : Fintype A] (C : MindFormal.LoadComparison B) (hH : H ≤ E.horizon) (χ : ℝ) (hχ : OfNat.ofNat 0 < χ)
      (label : A → Fin N) (time γ : A → ℝ) (htime : ∀ (a : A), time a ∈ Set.Icc (OfNat.ofNat 0) H.toReal) (p ε : ℝ) :
    have ref : ℝ := ∑ a : A, γ a * (C.reference (label a) (time a) / χ);
      have bill : ℝ := ∑ a : A, |γ a| * (C.activityError (label a) (time a) / χ);
      have actual : (ω : Ω) → ℝ := fun (ω : Ω) => ∑ a : A, γ a * ((E.supportHistory ω).x (time a) (label a) / χ);
      ∃ (good : Set Ω),
        MeasurableSet good ∧
          OfNat.ofNat 1 - B.errorProbability ≤ E.ground.μ.real good ∧
            ∀ ω ∈ good, (|ref - p| + bill ≤ ε → |actual ω - p| ≤ ε) ∧ (ε < |ref - p| - bill → ε < |actual ω - p|) :=
  @MindFormal.FourReads.contrast_tolerance Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E H B A _inst_4 C hH χ hχ label time γ htime p ε

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: E is the complete admitted own-noise experiment at its ordinary floor,
B,C,R the existing finite box/load/output certificates where used. E: all displayed horizon,
coefficient, input, clock and strict read margins are named. Every native writer, focus and
action return continues. The earliest/latest release, every earlier enabled rival, winner
qualification and interval-wide dominance are retained. Named parameters and hypotheses: `Ω`,
`_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `H`, `B`, `C`, `R`,
`hH`, `k`, `w`, `dmin`, `dmax`, `L`, `U`, `hd`, `hL`, `hLU`, `hdU`, `hU`, `release`, `hw`,
`before`, `qualifies`, `dominates`, `failure`. Existing source: FourReads.release_majority. -/
@[clause "19.27"]
theorem result_19_27_utility_certificate
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      {E : MindFormal.StateExperiment Ω N n T Λ J} {H : NNReal} {B : MindFormal.OwnBox E H}
      (C : MindFormal.LoadComparison B) (R : MindFormal.OutputComparison C) (hH : H ≤ E.horizon) (k : ℕ) (w : Fin N)
      {dmin dmax L U : ℝ} (hd : OfNat.ofNat 0 ≤ dmin) (hL : OfNat.ofNat 0 ≤ L) (hLU : L ≤ U) (hdU : dmax ≤ U)
      (hU : U ≤ H.toReal)
      (release : ∀ ω ∈ B.stream, ((E.supportHistory ω).native H.toReal Bool.false).release k ∈ Set.Icc dmin dmax)
      (hw : E.mind.reads.outputs w = Bool.true)
      (before :
        ∀ t ∈ Set.Ico dmin L,
          ∀ (j : Fin N), E.mind.reads.outputs j = Bool.true → R.score t j + R.error t j < E.mind.reads.actionBar)
      (qualifies : E.mind.reads.actionBar ≤ R.score U w - R.error U w)
      (dominates :
        ∀ t ∈ Set.Icc L U,
          ∀ (j : Fin N), j ≠ w → E.mind.reads.outputs j = Bool.true → R.score t j + R.error t j < R.score t w - R.error t w)
      (failure : B.errorProbability < OfNat.ofNat 1 / OfNat.ofNat 2) :
    OfNat.ofNat 1 / OfNat.ofNat 2 <
        E.ground.μ.real {ω : Ω | ∃ t ∈ Set.Icc L U, E.supportRecord H Bool.false k ω = (t, Sum.inl w)} :=
  @MindFormal.FourReads.release_majority Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E H B C R hH k w dmin dmax L U hd hL hLU hdU hU release hw before qualifies dominates failure

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: W is the existing HomogeneousGroupWorld with constant member loading,
completed ground, admissions, starts and native completion instrument. E: every displayed
selected invariant, duration-positive, moment and integrability condition is the entry's
stationary hold. This is entry-only because both loading and world realization are narrower than
the universal Claim. Named parameters and hypotheses: `Ω`, `A`, `_inst`, `_inst_1`, `_inst_2`,
`N`, `n`, `T`, `Λ`, `_inst_3`, `_inst_4`, `J`, `_inst_5`, `I`, `G`, `W`, `admission`,
`constant`, `complete`, `start`, `H`, `participants`, `π`, `_inst_extra_22`, `invariant`,
`positive`, `a`, `i`, `j`, `h0`, `hW`, `hC`, `hE`. Existing source:
HomogeneousGroupWorld.completed_relation_occupation_balance. -/
@[clause "19.27"]
theorem result_19_27_stationary_relation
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

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: W is the existing HomogeneousGroupWorld with constant member loading,
completed ground, admissions, starts and native completion instrument. E: every displayed
selected invariant, duration-positive, moment and integrability condition is the entry's
stationary hold. This is entry-only because both loading and world realization are narrower than
the universal Claim. Named parameters and hypotheses: `Ω`, `A`, `_inst`, `_inst_1`, `_inst_2`,
`N`, `n`, `T`, `Λ`, `_inst_3`, `_inst_4`, `J`, `_inst_5`, `I`, `G`, `W`, `admission`,
`constant`, `complete`, `start`, `H`, `participants`, `π`, `_inst_extra_22`, `invariant`,
`positive`, `a`, `i`, `b`, `t`, `h0`, `hf`. Existing source:
HomogeneousGroupWorld.completed_value_occupation_balance. -/
@[clause "19.27"]
theorem result_19_27_stationary_value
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

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: W is the existing HomogeneousGroupWorld with constant member loading,
completed ground, admissions, starts and native completion instrument. E: every displayed
selected invariant, duration-positive, moment and integrability condition is the entry's
stationary hold. This is entry-only because both loading and world realization are narrower than
the universal Claim. Named parameters and hypotheses: `Ω`, `A`, `_inst`, `_inst_1`, `_inst_2`,
`N`, `n`, `T`, `Λ`, `_inst_3`, `_inst_4`, `J`, `_inst_5`, `I`, `G`, `W`, `admission`,
`constant`, `complete`, `start`, `H`, `participants`, `π`, `_inst_extra_22`, `invariant`,
`positive`, `a`, `i`, `l`, `h0`, `hx`, `hr`. Existing source:
HomogeneousGroupWorld.completed_trace_occupation_balance. -/
@[clause "19.27"]
theorem result_19_27_stationary_trace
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

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: W is the existing HomogeneousGroupWorld with constant member loading,
completed ground, admissions, starts and native completion instrument. E: every displayed
selected invariant, duration-positive, moment and integrability condition is the entry's
stationary hold. This is entry-only because both loading and world realization are narrower than
the universal Claim. Named parameters and hypotheses: `Ω`, `A`, `_inst`, `_inst_1`, `_inst_2`,
`N`, `n`, `T`, `Λ`, `_inst_3`, `_inst_4`, `J`, `_inst_5`, `I`, `G`, `W`, `admission`,
`constant`, `complete`, `start`, `H`, `participants`, `π`, `_inst_extra_22`, `invariant`,
`positive`, `a`, `i`, `h0`, `hx`, `hT`, `hp`. Existing source:
HomogeneousGroupWorld.completed_activity_occupation_balance. -/
@[clause "19.27"]
theorem result_19_27_stationary_activity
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

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: the finite mark/player/action/deviation types, real mass functions,
declared projections and payoff ranges are fixed. The displayed probability/equal-total-mass and
bounded-payoff hypotheses describe those laws and the fixed missing event. E: any named uniform
discrepancy is the comparison hold. These are abstract finite-law error bounds, retain missing
marks, and assert tolerance or exclusion rather than exact native equilibrium. Named parameters
and hypotheses: `M`, `_inst`, `p`, `q`, `S`, `mass`. Existing source: MarkError.event_mass. -/
@[clause "19.27" 19]
theorem result_19_27_event_mass
    {M : Type u_1} [_inst : Fintype M] (p q : M → ℝ) (S : Finset M)
      (mass : ∑ m : M, p m = ∑ m : M, q m) :
    |∑ m ∈ S, p m - ∑ m ∈ S, q m| ≤ MindFormal.MarkError.tv p q :=
  @MindFormal.MarkError.event_mass M _inst p q S mass

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: the finite mark/player/action/deviation types, real mass functions,
declared projections and payoff ranges are fixed. The displayed probability/equal-total-mass and
bounded-payoff hypotheses describe those laws and the declared member projections. E: any named
uniform discrepancy is the comparison hold. These are abstract finite-law error bounds, retain
missing marks, and assert tolerance or exclusion rather than exact native equilibrium. Named
parameters and hypotheses: `M`, `A`, `C`, `_inst`, `_inst_1`, `_inst_2`, `p`, `q`, `f`, `hp`,
`hq`. Existing source: MarkError.marginal_product_distance. -/
@[clause "19.27" 20]
theorem result_19_27_marginal_product_distance
    {M : Type u_1} {A : Type u_2} {C : Type u_3} [_inst : Fintype M]
      [_inst_1 : Fintype A] [_inst_2 : Fintype C] (p q : M → ℝ) (f : M → A → C) (hp : MindFormal.FiniteDecision.Probability p)
      (hq : MindFormal.FiniteDecision.Probability q) :
    MindFormal.MarkError.tv (MindFormal.MarkError.product fun (i : A) => MindFormal.MarkError.push p fun (m : M) => f m i)
          (MindFormal.MarkError.product fun (i : A) => MindFormal.MarkError.push q fun (m : M) => f m i) ≤
        (Fintype.card A).cast * MindFormal.MarkError.tv p q :=
  @MindFormal.MarkError.marginal_product_distance M A C _inst _inst_1 _inst_2 p q f hp hq

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: the finite mark/player/action/deviation types, real mass functions,
declared projections and payoff ranges are fixed. The displayed probability/equal-total-mass and
bounded-payoff hypotheses describe those laws and the original law and product of all marginals.
E: any named uniform discrepancy is the comparison hold. These are abstract finite-law error
bounds, retain missing marks, and assert tolerance or exclusion rather than exact native
equilibrium. Named parameters and hypotheses: `M`, `A`, `C`, `_inst`, `_inst_1`, `_inst_2`, `p`,
`q`, `f`, `hp`, `hq`. Existing source: MarkError.product_defect. -/
@[clause "19.27" 21]
theorem result_19_27_product_defect
    {M : Type u_1} {A : Type u_2} {C : Type u_3} [_inst : Fintype M]
      [_inst_1 : Fintype A] [_inst_2 : Fintype C] (p q : M → ℝ) (f : M → A → C) (hp : MindFormal.FiniteDecision.Probability p)
      (hq : MindFormal.FiniteDecision.Probability q) :
    |MindFormal.MarkError.tv (MindFormal.MarkError.push p f)
              (MindFormal.MarkError.product fun (i : A) => MindFormal.MarkError.push p fun (m : M) => f m i) -
            MindFormal.MarkError.tv (MindFormal.MarkError.push q f)
              (MindFormal.MarkError.product fun (i : A) => MindFormal.MarkError.push q fun (m : M) => f m i)| ≤
        ((Fintype.card A).cast + OfNat.ofNat 1) * MindFormal.MarkError.tv p q :=
  @MindFormal.MarkError.product_defect M A C _inst _inst_1 _inst_2 p q f hp hq

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: the finite mark/player/action/deviation types, real mass functions,
declared projections and payoff ranges are fixed. The displayed probability/equal-total-mass and
bounded-payoff hypotheses describe those laws and the bounded deviation and stay payoff family.
E: any named uniform discrepancy is the comparison hold. These are abstract finite-law error
bounds, retain missing marks, and assert tolerance or exclusion rather than exact native
equilibrium. Named parameters and hypotheses: `M`, `A`, `C`, `D`, `_inst`, `_inst_1`, `_inst_2`,
`_inst_3`, `_inst_4`, `p`, `q`, `f`, `hp`, `hq`, `u`, `stay`, `l`, `r`, `Δ`, `hr`, `hΔ`, `hu`,
`hs`. Existing source: MarkError.product_regret. -/
@[clause "19.27" 22]
theorem result_19_27_product_regret
    {M : Type u_1} {A : Type u_2} {C : Type u_3} {D : Type u_4} [_inst : Fintype M]
      [_inst_1 : Fintype A] [_inst_2 : Fintype C] [_inst_3 : Fintype D] [_inst_4 : Nonempty D] (p q : M → ℝ) (f : M → A → C)
      (hp : MindFormal.FiniteDecision.Probability p) (hq : MindFormal.FiniteDecision.Probability q) (u : D → (A → C) → ℝ)
      (stay : (A → C) → ℝ) {l r Δ : ℝ} (hr : l ≤ r) (hΔ : MindFormal.MarkError.tv p q ≤ Δ)
      (hu : ∀ (d : D) (s : A → C), l ≤ u d s ∧ u d s ≤ r) (hs : ∀ (s : A → C), l ≤ stay s ∧ stay s ≤ r) :
    |MindFormal.MarkError.regret
              (MindFormal.MarkError.product fun (i : A) => MindFormal.MarkError.push p fun (m : M) => f m i) u stay -
            MindFormal.MarkError.regret
              (MindFormal.MarkError.product fun (i : A) => MindFormal.MarkError.push q fun (m : M) => f m i) u stay| ≤
        OfNat.ofNat 2 * (Fintype.card A).cast * (r - l) * Δ :=
  @MindFormal.MarkError.product_regret M A C D _inst _inst_1 _inst_2 _inst_3 _inst_4 p q f hp hq u stay l r Δ hr hΔ hu hs

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: the finite mark/player/action/deviation types, real mass functions,
declared projections and payoff ranges are fixed. The displayed probability/equal-total-mass and
bounded-payoff hypotheses describe those laws and the complete joint-law payoff tests. E: any
named uniform discrepancy is the comparison hold. These are abstract finite-law error bounds,
retain missing marks, and assert tolerance or exclusion rather than exact native equilibrium.
Named parameters and hypotheses: `M`, `D`, `_inst`, `_inst_1`, `_inst_2`, `p`, `q`, `u`, `stay`,
`l`, `r`, `mass`, `hu`, `hs`. Existing source: MarkError.joint_regret. -/
@[clause "19.27" 23]
theorem result_19_27_joint_regret
    {M : Type u_1} {D : Type u_2} [_inst : Fintype M] [_inst_1 : Fintype D]
      [_inst_2 : Nonempty D] (p q : M → ℝ) (u : D → M → ℝ) (stay : M → ℝ) {l r : ℝ} (mass : ∑ m : M, p m = ∑ m : M, q m)
      (hu : ∀ (d : D) (m : M), l ≤ u d m ∧ u d m ≤ r) (hs : ∀ (m : M), l ≤ stay m ∧ stay m ≤ r) :
    |MindFormal.MarkError.regret p u stay - MindFormal.MarkError.regret q u stay| ≤
        OfNat.ofNat 2 * (r - l) * MindFormal.MarkError.tv p q :=
  @MindFormal.MarkError.joint_regret M D _inst _inst_1 _inst_2 p q u stay l r mass hu hs

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: all displayed finite supports, complete pool, offset, units, frequencies,
priorities and requirements are fixed comparison data. E: the entry's zero-start, noise-free
held-support and held-value comparison is used, with initially eligible release; every displayed
positive-domain, branch, order and differentiability condition is retained. This is a comparison
formula, not the mean of the native learner.  Named parameters and hypotheses: `ν`, `H`, `g`,
`P`, `z`. Existing source: LoadRegions.activity_reference. -/
@[clause "19.27" 24]
theorem result_19_27_activity_reference
    (ν H g P z : ℝ) :
    MindFormal.referenceActivity ν (Max.max (z / P - g) (OfNat.ofNat 0)) (OfNat.ofNat 0) H =
        MindFormal.LoadRegions.activity g P (MindFormal.LoadRegions.rise ν H) z :=
  @MindFormal.LoadRegions.activity_reference ν H g P z

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: all displayed finite supports, complete pool, offset, units, frequencies,
priorities and requirements are fixed comparison data. E: the entry's zero-start, noise-free
held-support and held-value comparison is used, with initially eligible release; every displayed
positive-domain, branch, order and differentiability condition is retained. This is a comparison
formula, not the mean of the native learner.  Named parameters and hypotheses: `g`, `P`, `h`,
`z`, `α`, `hg`, `hP`, `hh`, `hα`. Existing source: LoadRegions.awareness_iff. -/
@[clause "19.27" 25]
theorem result_19_27_awareness_iff
    {g P h z α : ℝ} (hg : OfNat.ofNat 0 ≤ g) (hP : OfNat.ofNat 0 < P)
      (hh : OfNat.ofNat 0 < h) (hα : OfNat.ofNat 0 < α) :
    α ≤ MindFormal.LoadRegions.activity g P h z ↔ P ≤ z / (g + α / h) :=
  @MindFormal.LoadRegions.awareness_iff g P h z α hg hP hh hα

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: all displayed finite supports, complete pool, offset, units, frequencies,
priorities and requirements are fixed comparison data. E: the entry's zero-start, noise-free
held-support and held-value comparison is used, with initially eligible release; every displayed
positive-domain, branch, order and differentiability condition is retained. This is a comparison
formula, not the mean of the native learner.  Named parameters and hypotheses: `g`, `h`, `z`,
`α`, `hh`, `hθ`. Existing source: LoadRegions.cutoff_derivative. -/
@[clause "19.27" 26]
theorem result_19_27_cutoff_derivative
    {g h z α : ℝ} (hh : h ≠ OfNat.ofNat 0) (hθ : g + α / h ≠ OfNat.ofNat 0) :
    HasDerivAt (fun (a : ℝ) => z / (g + a / h)) (-z / (h * (g + α / h) ^ OfNat.ofNat 2)) α :=
  @MindFormal.LoadRegions.cutoff_derivative g h z α hh hθ

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: all displayed finite supports, complete pool, offset, units, frequencies,
priorities and requirements are fixed comparison data. E: the entry's zero-start, noise-free
held-support and held-value comparison is used, with initially eligible release; every displayed
positive-domain, branch, order and differentiability condition is retained. This is a comparison
formula, not the mean of the native learner.  Named parameters and hypotheses: `Q`, `battery`,
`desired`, `z`, `base`, `h`, `g`, `α`, `L`, `hg`, `hα`, `hh`, `hP`. Existing source:
LoadRegions.awareness_region_iff. -/
@[clause "19.27" 27]
theorem result_19_27_awareness_region_iff
    {Q : Type u_1} (battery : Finset Q) (desired : Q → Bool)
      (z base h : Q → ℝ) {g α L : ℝ} (hg : OfNat.ofNat 0 ≤ g) (hα : OfNat.ofNat 0 < α)
      (hh : ∀ q ∈ battery, OfNat.ofNat 0 < h q) (hP : ∀ q ∈ battery, OfNat.ofNat 0 < base q + L) :
    (OfNat.ofNat 0 ≤ L ∧
          ∀ q ∈ battery, α ≤ MindFormal.LoadRegions.activity g (base q + L) (h q) (z q) ↔ desired q = Bool.true) ↔
        OfNat.ofNat 0 ≤ L ∧
          (MindFormal.LoadRegions.lower battery desired fun (q : Q) => z q / (g + α / h q) - base q) < L.toEReal ∧
            L.toEReal ≤ MindFormal.LoadRegions.upper battery desired fun (q : Q) => z q / (g + α / h q) - base q :=
  @MindFormal.LoadRegions.awareness_region_iff Q battery desired z base h g α L hg hα hh hP

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: all displayed finite supports, complete pool, offset, units, frequencies,
priorities and requirements are fixed comparison data. E: the entry's zero-start, noise-free
held-support and held-value comparison is used, with initially eligible release; every displayed
positive-domain, branch, order and differentiability condition is retained. This is a comparison
formula, not the mean of the native learner.  Named parameters and hypotheses: `C`, `_inst`,
`p`, `z`, `g`, `P`, `h`, `χ`, `L`, `hp`, `hs`, `hP`, `hh`, `hχ`, `hL`, `total`. Existing source:
LoadRegions.positive_calibration_iff. -/
@[clause "19.27" 28]
theorem result_19_27_positive_calibration_iff
    {C : Type u_1} [_inst : Fintype C] (p z : C → ℝ) {g P h χ L : ℝ}
      (hp : ∀ (i : C), OfNat.ofNat 0 < p i) (hs : ∑ i : C, p i = OfNat.ofNat 1) (hP : OfNat.ofNat 0 < P)
      (hh : OfNat.ofNat 0 < h) (hχ : OfNat.ofNat 0 < χ) (hL : OfNat.ofNat 0 < L) (total : P = L + ∑ i : C, z i) :
    (∀ (i : C), MindFormal.LoadRegions.activity g P h (z i) / χ = p i) ↔
        (Fintype.card C).cast * g + χ / h < OfNat.ofNat 1 ∧
          P = L / (OfNat.ofNat 1 - (Fintype.card C).cast * g - χ / h) ∧
            ∀ (i : C), z i = L * (g + χ * p i / h) / (OfNat.ofNat 1 - (Fintype.card C).cast * g - χ / h) :=
  @MindFormal.LoadRegions.positive_calibration_iff C _inst p z g P h χ L hp hs hP hh hχ hL total

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: all displayed finite supports, complete pool, offset, units, frequencies,
priorities and requirements are fixed comparison data. E: the entry's zero-start, noise-free
held-support and held-value comparison is used, with initially eligible release; every displayed
positive-domain, branch, order and differentiability condition is retained. This is a comparison
formula, not the mean of the native learner.  Named parameters and hypotheses: `g`, `P`, `h`,
`z`, `hP`, `hh`. Existing source: LoadRegions.activity_zero_iff. -/
@[clause "19.27" 29]
theorem result_19_27_activity_zero_iff
    {g P h z : ℝ} (hP : OfNat.ofNat 0 < P) (hh : OfNat.ofNat 0 < h) :
    MindFormal.LoadRegions.activity g P h z = OfNat.ofNat 0 ↔ z ≤ g * P :=
  @MindFormal.LoadRegions.activity_zero_iff g P h z hP hh

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: all displayed finite supports, complete pool, offset, units, frequencies,
priorities and requirements are fixed comparison data. E: the entry's zero-start, noise-free
held-support and held-value comparison is used, with initially eligible release; every displayed
positive-domain, branch, order and differentiability condition is retained. This is a comparison
formula, not the mean of the native learner.  Named parameters and hypotheses: `C`, `_inst`,
`z`, `g`, `P`, `h`, `χ`, `hg`, `hP`, `hh`, `hχ`, `active`. Existing source:
LoadRegions.normalization_iff. -/
@[clause "19.27" 30]
theorem result_19_27_normalization_iff
    {C : Type u_1} [_inst : Fintype C] (z : C → ℝ) {g P h χ : ℝ}
      (hg : OfNat.ofNat 0 ≤ g) (hP : OfNat.ofNat 0 < P) (hh : OfNat.ofNat 0 < h) (hχ : OfNat.ofNat 0 < χ)
      (active : ∀ (i : C), g * P ≤ z i) :
    ∑ i : C, MindFormal.LoadRegions.activity g P h (z i) = χ ↔ P = (∑ i : C, z i) / ((Fintype.card C).cast * g + χ / h) :=
  @MindFormal.LoadRegions.normalization_iff C _inst z g P h χ hg hP hh hχ active

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: all displayed finite supports, complete pool, offset, units, frequencies,
priorities and requirements are fixed comparison data. E: the entry's zero-start, noise-free
held-support and held-value comparison is used, with initially eligible release; every displayed
positive-domain, branch, order and differentiability condition is retained. This is a comparison
formula, not the mean of the native learner.  Named parameters and hypotheses: `C`, `S`, `z`,
`g`, `P`, `h`, `named`, `hP`, `hh`, `active`, `hnamed`. Existing source:
LoadRegions.named_union_iff. -/
@[clause "19.27" 31]
theorem result_19_27_named_union_iff
    {C : Type u_1} (S : Finset C) (z : C → ℝ) {g P h named : ℝ}
      (hP : OfNat.ofNat 0 < P) (hh : h ≠ OfNat.ofNat 0) (active : ∀ i ∈ S, g * P ≤ z i) (hnamed : g * P ≤ named) :
    MindFormal.LoadRegions.activity g P h named = ∑ i ∈ S, MindFormal.LoadRegions.activity g P h (z i) ↔
        named = ∑ i ∈ S, z i - (S.card.cast - OfNat.ofNat 1) * g * P :=
  @MindFormal.LoadRegions.named_union_iff C S z g P h named hP hh active hnamed

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: all displayed finite supports, complete pool, offset, units, frequencies,
priorities and requirements are fixed comparison data. E: the entry's zero-start, noise-free
held-support and held-value comparison is used, with initially eligible release; every displayed
positive-domain, branch, order and differentiability condition is retained. This is a comparison
formula, not the mean of the native learner.  Named parameters and hypotheses: `g`, `P`, `h`,
`z`, `χ`, `p`, `hg`, `hP`, `hh`, `hχ`, `hp`. Existing source: LoadRegions.exact_pool. -/
@[clause "19.27" 32]
theorem result_19_27_exact_pool
    {g P h z χ p : ℝ} (hg : OfNat.ofNat 0 ≤ g) (hP : OfNat.ofNat 0 < P)
      (hh : OfNat.ofNat 0 < h) (hχ : OfNat.ofNat 0 < χ) (hp : OfNat.ofNat 0 < p) :
    MindFormal.LoadRegions.activity g P h z / χ = p ↔ P = z / (g + χ * p / h) :=
  @MindFormal.LoadRegions.exact_pool g P h z χ p hg hP hh hχ hp

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: all displayed finite supports, complete pool, offset, units, frequencies,
priorities and requirements are fixed comparison data. E: the entry's zero-start, noise-free
held-support and held-value comparison is used, with initially eligible release; every displayed
positive-domain, branch, order and differentiability condition is retained. This is a comparison
formula, not the mean of the native learner.  Named parameters and hypotheses: `g`, `P`, `h`,
`z`, `χ`, `p`, `ε`, `hg`, `hP`, `hh`, `hχ`, `hp`, `hε`. Existing source:
LoadRegions.tolerance_iff. -/
@[clause "19.27" 33]
theorem result_19_27_tolerance_iff
    {g P h z χ p ε : ℝ} (hg : OfNat.ofNat 0 < g) (hP : OfNat.ofNat 0 < P)
      (hh : OfNat.ofNat 0 < h) (hχ : OfNat.ofNat 0 < χ) (hp : OfNat.ofNat 0 ≤ p) (hε : OfNat.ofNat 0 ≤ ε) :
    |MindFormal.LoadRegions.activity g P h z / χ - p| ≤ ε ↔
        z / (g + χ * (p + ε) / h) ≤ P ∧ (ε < p → P ≤ z / (g + χ * (p - ε) / h)) :=
  @MindFormal.LoadRegions.tolerance_iff g P h z χ p ε hg hP hh hχ hp hε

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: all displayed finite supports, complete pool, offset, units, frequencies,
priorities and requirements are fixed comparison data. E: the entry's zero-start, noise-free
held-support and held-value comparison is used, with initially eligible release; every displayed
positive-domain, branch, order and differentiability condition is retained. This is a comparison
formula, not the mean of the native learner.  Named parameters and hypotheses: `N`, `z`, `need`,
`g`, `P`, `ν`, `H`, `hg`, `hP`, `hν`, `hH`, `hn`, `i`. Existing source:
LoadRegions.winner_region_iff. -/
@[clause "19.27" 34]
theorem result_19_27_winner_region_iff
    {N : ℕ} (z need : Fin N → ℝ) {g P ν H : ℝ} (hg : OfNat.ofNat 0 < g)
      (hP : OfNat.ofNat 0 < P) (hν : OfNat.ofNat 0 < ν) (hH : OfNat.ofNat 0 < H)
      (hn : ∀ (i : Fin N), OfNat.ofNat 0 < need i) (i : Fin N) :
    (∃ t ≤ H,
          MindFormal.FirstAt
            (fun (j : Fin N) => MindFormal.referenceActivity ν (Max.max (z j / P - g) (OfNat.ofNat 0)) (OfNat.ofNat 0)) need
            t i) ↔
        P ≤ z i / (g + need i / MindFormal.LoadRegions.rise ν H) ∧
          P < z i / g ∧
            ∀ (j : Fin N),
              P < z j / g →
                OfNat.ofNat 0 ≤ MindFormal.LoadRegions.raceMargin g P (z i) (z j) (need i) (need j) ∧
                  (MindFormal.LoadRegions.raceMargin g P (z i) (z j) (need i) (need j) = OfNat.ofNat 0 → i ≤ j) :=
  @MindFormal.LoadRegions.winner_region_iff N z need g P ν H hg hP hν hH hn i

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: all displayed finite supports, complete pool, offset, units, frequencies,
priorities and requirements are fixed comparison data. E: the entry's zero-start, noise-free
held-support and held-value comparison is used, with initially eligible release; every displayed
positive-domain, branch, order and differentiability condition is retained. This is a comparison
formula, not the mean of the native learner.  Named parameters and hypotheses: `N`, `i`, `j`,
`D`. Existing source: LoadRegions.priority_margin_iff. -/
@[clause "19.27" 35]
theorem result_19_27_priority_margin_iff
    {N : ℕ} (i j : Fin N) (D : ℝ) :
    OfNat.ofNat 0 ≤ D ∧ (D = OfNat.ofNat 0 → i ≤ j) ↔ OfNat.ofNat 0 ≤ D ∧ (j < i → OfNat.ofNat 0 < D) :=
  @MindFormal.LoadRegions.priority_margin_iff N i j D

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: all displayed finite supports, complete pool, offset, units, frequencies,
priorities and requirements are fixed comparison data. E: the entry's zero-start, noise-free
held-support and held-value comparison is used, with initially eligible release; every displayed
positive-domain, branch, order and differentiability condition is retained. This is a comparison
formula, not the mean of the native learner.  Named parameters and hypotheses: `ν`, `T`, `b`.
Existing source: LoadRegions.hit_time. -/
@[clause "19.27" 36]
theorem result_19_27_hit_time
    (ν T b : ℝ) :
    MindFormal.passageTime ν T (OfNat.ofNat 0) b = ν⁻¹ * Real.log (T / (T - b)) :=
  @MindFormal.LoadRegions.hit_time ν T b

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: all displayed finite supports, complete pool, offset, units, frequencies,
priorities and requirements are fixed comparison data. E: the entry's zero-start, noise-free
held-support and held-value comparison is used, with initially eligible release; every displayed
positive-domain, branch, order and differentiability condition is retained. This is a comparison
formula, not the mean of the native learner.  Named parameters and hypotheses: `ν`, `T`, `b`,
`c`, `hν`, `hb`, `hbc`, `hc`. Existing source: LoadRegions.hit_time_strict. -/
@[clause "19.27" 37]
theorem result_19_27_hit_time_strict
    {ν T b c : ℝ} (hν : OfNat.ofNat 0 < ν) (hb : OfNat.ofNat 0 < b)
      (hbc : b < c) (hc : c < T) :
    MindFormal.passageTime ν T (OfNat.ofNat 0) b < MindFormal.passageTime ν T (OfNat.ofNat 0) c :=
  @MindFormal.LoadRegions.hit_time_strict ν T b c hν hb hbc hc

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: all displayed finite supports, complete pool, offset, units, frequencies,
priorities and requirements are fixed comparison data. E: the entry's zero-start, noise-free
held-support and held-value comparison is used, with initially eligible release; every displayed
positive-domain, branch, order and differentiability condition is retained. This is a comparison
formula, not the mean of the native learner.  Named parameters and hypotheses: `g`, `P`, `zi`,
`zj`, `bi`, `bj`, `hg`, `hb`. Existing source: LoadRegions.race_boundary_iff. -/
@[clause "19.27" 38]
theorem result_19_27_race_boundary_iff
    {g P zi zj bi bj : ℝ} (hg : g ≠ OfNat.ofNat 0) (hb : bj ≠ bi) :
    MindFormal.LoadRegions.raceMargin g P zi zj bi bj = OfNat.ofNat 0 ↔ P = (bj * zi - bi * zj) / (g * (bj - bi)) :=
  @MindFormal.LoadRegions.race_boundary_iff g P zi zj bi bj hg hb

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: all displayed finite supports, complete pool, offset, units, frequencies,
priorities and requirements are fixed comparison data. E: the entry's zero-start, noise-free
held-support and held-value comparison is used, with initially eligible release; every displayed
positive-domain, branch, order and differentiability condition is retained. This is a comparison
formula, not the mean of the native learner.  Named parameters and hypotheses: `g`, `P`, `zi`,
`zj`, `bi`, `bj`. Existing source: LoadRegions.race_derivative. -/
@[clause "19.27" 39]
theorem result_19_27_race_derivative
    (g P zi zj bi bj : ℝ) :
    HasDerivAt (fun (q : ℝ) => MindFormal.LoadRegions.raceMargin g q zi zj bi bj) (-g * (bj - bi)) P :=
  @MindFormal.LoadRegions.race_derivative g P zi zj bi bj

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: all displayed finite supports, complete pool, offset, units, frequencies,
priorities and requirements are fixed comparison data. E: the entry's zero-start, noise-free
held-support and held-value comparison is used, with initially eligible release; every displayed
positive-domain, branch, order and differentiability condition is retained. This is a comparison
formula, not the mean of the native learner.  Named parameters and hypotheses: `g`, `P`, `zi`,
`zj`, `b`. Existing source: LoadRegions.equal_requirement. -/
@[clause "19.27" 40]
theorem result_19_27_equal_requirement
    (g P zi zj b : ℝ) :
    MindFormal.LoadRegions.raceMargin g P zi zj b b = b * (zi - zj) :=
  @MindFormal.LoadRegions.equal_requirement g P zi zj b

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: all displayed finite supports, complete pool, offset, units, frequencies,
priorities and requirements are fixed comparison data. E: the entry's zero-start, noise-free
held-support and held-value comparison is used, with initially eligible release; every displayed
positive-domain, branch, order and differentiability condition is retained. This is a comparison
formula, not the mean of the native learner.  Named parameters and hypotheses: `A`, `C`,
`_inst`, `_inst_1`, `_inst_2`, `W`, `u`. Existing source: LoadRegions.repeated_nash_region. -/
@[clause "19.27"]
theorem result_19_27_repeated_nash_region
    {A : Type u_1} {C : Type u_2} [_inst : Fintype A] [_inst_1 : Fintype C]
      [_inst_2 : DecidableEq A] (W : A → C → Set ℝ) (u : A → (A → C) → ℝ) :
    {P : A → ℝ |
          ∃ (a : A → C),
            (∀ (j : A), P j ∈ W j (a j)) ∧
              MindFormal.Games.NashTest (MindFormal.LoadRegions.point a) (fun (j : A) => MindFormal.LoadRegions.point (a j))
                (MindFormal.Games.gamePayoff (fun (j : A) => MindFormal.LoadRegions.point (a j)) u)} =
        ⋃ a ∈ {a : A → C | ∀ (i : A) (d : C), u i (Function.update a i d) ≤ u i a}, Set.univ.pi fun (j : A) => W j (a j) :=
  @MindFormal.LoadRegions.repeated_nash_region A C _inst _inst_1 _inst_2 W u

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: all displayed finite supports, complete pool, offset, units, frequencies,
priorities and requirements are fixed comparison data. E: the entry's zero-start, noise-free
held-support and held-value comparison is used, with initially eligible release; every displayed
positive-domain, branch, order and differentiability condition is retained. This is a comparison
formula, not the mean of the native learner.  Named parameters and hypotheses: `P`, `z`,
`other`, `dz`, `do'`, `g`, `dg`, `hP`, `hP'`, `total`. Existing source:
LoadRegions.target_change. -/
@[clause "19.27" 42]
theorem result_19_27_target_change
    {P z other dz do' g dg : ℝ} (hP : P ≠ OfNat.ofNat 0)
      (hP' : P + dz + do' ≠ OfNat.ofNat 0) (total : P = z + other) :
    (z + dz) / (P + dz + do') - (g + dg) - (z / P - g) = (other * dz - z * do') / (P * (P + dz + do')) - dg :=
  @MindFormal.LoadRegions.target_change P z other dz do' g dg hP hP' total

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: all displayed finite supports, complete pool, offset, units, frequencies,
priorities and requirements are fixed comparison data. E: the entry's zero-start, noise-free
held-support and held-value comparison is used, with initially eligible release; every displayed
positive-domain, branch, order and differentiability condition is retained. This is a comparison
formula, not the mean of the native learner.  Named parameters and hypotheses: `P`, `z`, `dz`,
`do'`, `θ`, `dθ`. Existing source: LoadRegions.margin_change. -/
@[clause "19.27" 43]
theorem result_19_27_margin_change
    (P z dz do' θ dθ : ℝ) :
    z + dz - (θ + dθ) * (P + dz + do') - (z - θ * P) = (OfNat.ofNat 1 - θ) * dz - θ * do' - P * dθ - dθ * (dz + do') :=
  @MindFormal.LoadRegions.margin_change P z dz do' θ dθ

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: all displayed finite supports, complete pool, offset, units, frequencies,
priorities and requirements are fixed comparison data. E: the entry's zero-start, noise-free
held-support and held-value comparison is used, with initially eligible release; every displayed
positive-domain, branch, order and differentiability condition is retained. This is a comparison
formula, not the mean of the native learner.  Named parameters and hypotheses: `z`, `other`,
`g`, `dz`, `do'`, `dg`, `t`, `hz`, `ho`, `hg`, `hP`, `active`. Existing source:
LoadRegions.clipped_target_derivative. -/
@[clause "19.27" 44]
theorem result_19_27_clipped_target_derivative
    {z other g : ℝ → ℝ} {dz do' dg t : ℝ} (hz : HasDerivAt z dz t)
      (ho : HasDerivAt other do' t) (hg : HasDerivAt g dg t) (hP : z t + other t ≠ OfNat.ofNat 0)
      (active : OfNat.ofNat 0 < z t / (z t + other t) - g t) :
    HasDerivAt (fun (s : ℝ) => Max.max (z s / (z s + other s) - g s) (OfNat.ofNat 0))
        ((other t * dz - z t * do') / (z t + other t) ^ OfNat.ofNat 2 - dg) t :=
  @MindFormal.LoadRegions.clipped_target_derivative z other g dz do' dg t hz ho hg hP active

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: all displayed finite supports, complete pool, offset, units, frequencies,
priorities and requirements are fixed comparison data. E: the entry's zero-start, noise-free
held-support and held-value comparison is used, with initially eligible release; every displayed
positive-domain, branch, order and differentiability condition is retained. This is a comparison
formula, not the mean of the native learner.  Named parameters and hypotheses: `z`, `other`,
`θ`, `dz`, `do'`, `dθ`, `t`, `hz`, `ho`, `hθ`. Existing source: LoadRegions.margin_derivative. -/
@[clause "19.27" 45]
theorem result_19_27_margin_derivative
    {z other θ : ℝ → ℝ} {dz do' dθ t : ℝ} (hz : HasDerivAt z dz t)
      (ho : HasDerivAt other do' t) (hθ : HasDerivAt θ dθ t) :
    HasDerivAt (fun (s : ℝ) => z s - θ s * (z s + other s))
        ((OfNat.ofNat 1 - θ t) * dz - θ t * do' - (z t + other t) * dθ) t :=
  @MindFormal.LoadRegions.margin_derivative z other θ dz do' dθ t hz ho hθ

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: all displayed finite supports, complete pool, offset, units, frequencies,
priorities and requirements are fixed comparison data. E: the entry's zero-start, noise-free
held-support and held-value comparison is used, with initially eligible release; every displayed
positive-domain, branch, order and differentiability condition is retained. This is a comparison
formula, not the mean of the native learner.  Named parameters and hypotheses: `C`, `_inst`,
`z`, `σ`, `θ`, `hσ`, `hz`, `hθ`. Existing source: LoadRegions.held_count_bound. -/
@[clause "19.27" 46]
theorem result_19_27_held_count_bound
    {C : Type u_1} [_inst : Fintype C] (z : C → ℝ) {σ θ : ℝ}
      (hσ : OfNat.ofNat 0 < σ) (hz : ∀ (i : C), OfNat.ofNat 0 ≤ z i) (hθ : OfNat.ofNat 0 < θ) :
    (Finset.univ.filter (fun (i : C) => θ * MindFormal.pool σ z ≤ z i)).card ≤ Min.min (Fintype.card C) (⌈OfNat.ofNat 1 / θ⌉₊ - OfNat.ofNat 1) :=
  @MindFormal.LoadRegions.held_count_bound C _inst z σ θ hσ hz hθ

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: all displayed finite supports, complete pool, offset, units, frequencies,
priorities and requirements are fixed comparison data. E: the entry's zero-start, noise-free
held-support and held-value comparison is used, with initially eligible release; every displayed
positive-domain, branch, order and differentiability condition is retained. This is a comparison
formula, not the mean of the native learner.  Named parameters and hypotheses: `N`, `z`,
`sorted`, `m`, `θ`, `hθ`, `P`. Existing source: LoadRegions.sorted_pool_iff. -/
@[clause "19.27" 47]
theorem result_19_27_sorted_pool_iff
    {N : ℕ} (z : Fin N → ℝ) (sorted : Antitone z) (m : Fin N) {θ : ℝ}
      (hθ : OfNat.ofNat 0 < θ) (P : ℝ) :
    m.val + OfNat.ofNat 1 ≤ (Finset.univ.filter (fun (i : Fin N) => θ * P ≤ z i)).card ↔ P ≤ z m / θ :=
  @MindFormal.LoadRegions.sorted_pool_iff N z sorted m θ hθ P

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: all displayed finite supports, complete pool, offset, units, frequencies,
priorities and requirements are fixed comparison data. E: the entry's zero-start, noise-free
held-support and held-value comparison is used, with initially eligible release; every displayed
positive-domain, branch, order and differentiability condition is retained. This is a comparison
formula, not the mean of the native learner.  Named parameters and hypotheses: `C`, `_inst`,
`z`, `θ`, `hθ`. Existing source: LoadRegions.count_antitone. -/
@[clause "19.27" 48]
theorem result_19_27_count_antitone
    {C : Type u_1} [_inst : Fintype C] (z : C → ℝ) {θ : ℝ}
      (hθ : OfNat.ofNat 0 ≤ θ) :
    Antitone fun (P : ℝ) => (Finset.univ.filter (fun (i : C) => θ * P ≤ z i)).card :=
  @MindFormal.LoadRegions.count_antitone C _inst z θ hθ

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: all displayed finite supports, complete pool, offset, units, frequencies,
priorities and requirements are fixed comparison data. E: the entry's zero-start, noise-free
held-support and held-value comparison is used, with initially eligible release; every displayed
positive-domain, branch, order and differentiability condition is retained. This is a comparison
formula, not the mean of the native learner.  Named parameters and hypotheses: `own`, `other`,
`g`, `need`, `hown`, `hother`, `hneed`. Existing source: LoadRegions.reach_iff. -/
@[clause "19.27" 49]
theorem result_19_27_reach_iff
    {own other g need : ℝ} (hown : OfNat.ofNat 0 ≤ own)
      (hother : OfNat.ofNat 0 < other) (hneed : OfNat.ofNat 0 < need) :
    need < Max.max (own / (own + other) - g) (OfNat.ofNat 0) ↔ (OfNat.ofNat 1 - (g + need)) * own > (g + need) * other :=
  @MindFormal.LoadRegions.reach_iff own other g need hown hother hneed

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: all displayed finite supports, complete pool, offset, units, frequencies,
priorities and requirements are fixed comparison data. E: the entry's zero-start, noise-free
held-support and held-value comparison is used, with initially eligible release; every displayed
positive-domain, branch, order and differentiability condition is retained. This is a comparison
formula, not the mean of the native learner.  Named parameters and hypotheses: `input`, `W`,
`sender`, `other`, `θ`, `hW`, `hother`, `hθ`, `hθ1`. Existing source:
LoadRegions.relu_sender_iff. -/
@[clause "19.27" 50]
theorem result_19_27_relu_sender_iff
    {input W sender other θ : ℝ} (hW : OfNat.ofNat 0 < W)
      (hother : OfNat.ofNat 0 < other) (hθ : OfNat.ofNat 0 < θ) (hθ1 : θ < OfNat.ofNat 1) :
    θ * other < (OfNat.ofNat 1 - θ) * Max.max (input + W * sender) (OfNat.ofNat 0) ↔
        (θ * other / (OfNat.ofNat 1 - θ) - input) / W < sender :=
  @MindFormal.LoadRegions.relu_sender_iff input W sender other θ hW hother hθ hθ1

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: all displayed finite supports, complete pool, offset, units, frequencies,
priorities and requirements are fixed comparison data. E: the entry's zero-start, noise-free
held-support and held-value comparison is used, with initially eligible release; every displayed
positive-domain, branch, order and differentiability condition is retained. This is a comparison
formula, not the mean of the native learner.  Named parameters and hypotheses: `other`, `input`,
`dother`, `dinput`, `θ`, `W`. Existing source: LoadRegions.sender_threshold_change. -/
@[clause "19.27" 51]
theorem result_19_27_sender_threshold_change
    (other input dother dinput θ W : ℝ) :
    (θ * (other + dother) / (OfNat.ofNat 1 - θ) - (input + dinput)) / W - (θ * other / (OfNat.ofNat 1 - θ) - input) / W =
        θ * dother / ((OfNat.ofNat 1 - θ) * W) - dinput / W :=
  @MindFormal.LoadRegions.sender_threshold_change other input dother dinput θ W

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: all displayed finite supports, complete pool, offset, units, frequencies,
priorities and requirements are fixed comparison data. E: the entry's zero-start, noise-free
held-support and held-value comparison is used, with initially eligible release; every displayed
positive-domain, branch, order and differentiability condition is retained. This is a comparison
formula, not the mean of the native learner.  Named parameters and hypotheses: `γ`, `g`, `x₀`,
`hγ`, `hg`, `hx`, `hne`, `d`. Existing source: LoadRegions.chain_closed. -/
@[clause "19.27" 52]
theorem result_19_27_chain_closed
    {γ g x₀ : ℝ} (hγ : OfNat.ofNat 0 ≤ γ) (hg : OfNat.ofNat 0 ≤ g)
      (hx : OfNat.ofNat 0 ≤ x₀) (hne : γ ≠ OfNat.ofNat 1) (d : ℕ) :
    MindFormal.LoadRegions.chain γ g x₀ d =
        Max.max (γ ^ d * (x₀ + g / (OfNat.ofNat 1 - γ)) - g / (OfNat.ofNat 1 - γ)) (OfNat.ofNat 0) :=
  @MindFormal.LoadRegions.chain_closed γ g x₀ hγ hg hx hne d

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: all displayed finite supports, complete pool, offset, units, frequencies,
priorities and requirements are fixed comparison data. E: the entry's zero-start, noise-free
held-support and held-value comparison is used, with initially eligible release; every displayed
positive-domain, branch, order and differentiability condition is retained. This is a comparison
formula, not the mean of the native learner.  Named parameters and hypotheses: `γ`, `g`, `x₀`,
`hg`, `d`, `k`, `zero`. Existing source: LoadRegions.chain_zero_tail. -/
@[clause "19.27" 53]
theorem result_19_27_chain_zero_tail
    {γ g x₀ : ℝ} (hg : OfNat.ofNat 0 ≤ g) (d k : ℕ)
      (zero : MindFormal.LoadRegions.chain γ g x₀ d = OfNat.ofNat 0) :
    MindFormal.LoadRegions.chain γ g x₀ (d + k) = OfNat.ofNat 0 :=
  @MindFormal.LoadRegions.chain_zero_tail γ g x₀ hg d k zero

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: all displayed finite supports, complete pool, offset, units, frequencies,
priorities and requirements are fixed comparison data. E: the entry's zero-start, noise-free
held-support and held-value comparison is used, with initially eligible release; every displayed
positive-domain, branch, order and differentiability condition is retained. This is a comparison
formula, not the mean of the native learner.  Named parameters and hypotheses: `γ`, `g`, `x₀`,
`need`, `hγ`, `hγ1`, `hg`, `hn`, `root`, `length`, `d`. Existing source:
LoadRegions.finite_chain_depth_iff. -/
@[clause "19.27" 54]
theorem result_19_27_finite_chain_depth_iff
    {γ g x₀ need : ℝ} (hγ : OfNat.ofNat 0 < γ) (hγ1 : γ < OfNat.ofNat 1)
      (hg : OfNat.ofNat 0 ≤ g) (hn : OfNat.ofNat 0 < need) (root : need ≤ x₀) (length d : ℕ) :
    d ≤ length ∧ need ≤ MindFormal.LoadRegions.chain γ g x₀ d ↔
        d ≤ length ∧ d.cast ≤ Real.log ((need + g / (OfNat.ofNat 1 - γ)) / (x₀ + g / (OfNat.ofNat 1 - γ))) / Real.log γ :=
  @MindFormal.LoadRegions.finite_chain_depth_iff γ g x₀ need hγ hγ1 hg hn root length d

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: all displayed finite supports, complete pool, offset, units, frequencies,
priorities and requirements are fixed comparison data. E: the entry's zero-start, noise-free
held-support and held-value comparison is used, with initially eligible release; every displayed
positive-domain, branch, order and differentiability condition is retained. This is a comparison
formula, not the mean of the native learner.  Named parameters and hypotheses: `g`, `x₀`,
`need`, `hg`, `hx`, `hn`, `length`, `d`. Existing source: LoadRegions.finite_chain_one_iff. -/
@[clause "19.27" 55]
theorem result_19_27_finite_chain_one_iff
    {g x₀ need : ℝ} (hg : OfNat.ofNat 0 < g) (hx : OfNat.ofNat 0 ≤ x₀)
      (hn : OfNat.ofNat 0 < need) (length d : ℕ) :
    d ≤ length ∧ need ≤ MindFormal.LoadRegions.chain (OfNat.ofNat 1) g x₀ d ↔ d ≤ length ∧ d.cast ≤ (x₀ - need) / g :=
  @MindFormal.LoadRegions.finite_chain_one_iff g x₀ need hg hx hn length d

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: all displayed finite supports, complete pool, offset, units, frequencies,
priorities and requirements are fixed comparison data. E: the entry's zero-start, noise-free
held-support and held-value comparison is used, with initially eligible release; every displayed
positive-domain, branch, order and differentiability condition is retained. This is a comparison
formula, not the mean of the native learner.  Named parameters and hypotheses: `g`, `input`,
`W`, `hW`, `i`. Existing source: LoadRegions.forward_antitone. -/
@[clause "19.27" 56]
theorem result_19_27_forward_antitone
    (g : ℝ) (input : ℕ → ℝ) (W : (i : ℕ) → Fin i → ℝ)
      (hW : ∀ (i : ℕ) (j : Fin i), OfNat.ofNat 0 ≤ W i j) (i : ℕ) :
    AntitoneOn (fun (P : ℝ) => MindFormal.LoadRegions.forward g P input W i) (Set.Ioi (OfNat.ofNat 0)) :=
  @MindFormal.LoadRegions.forward_antitone g input W hW i

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: all displayed finite supports, complete pool, offset, units, frequencies,
priorities and requirements are fixed comparison data. E: the entry's zero-start, noise-free
held-support and held-value comparison is used, with initially eligible release; every displayed
positive-domain, branch, order and differentiability condition is retained. This is a comparison
formula, not the mean of the native learner.  Named parameters and hypotheses: `N`, `σ`, `hσ`,
`g`, `input`, `W`, `hW`. Existing source: LoadRegions.fullPool_exists_unique. -/
@[clause "19.27" 57]
theorem result_19_27_fullPool_exists_unique
    (N : ℕ) {σ : ℝ} (hσ : OfNat.ofNat 0 < σ) (g : ℝ) (input : ℕ → ℝ)
      (W : (i : ℕ) → Fin i → ℝ) (hW : ∀ (i : ℕ) (j : Fin i), OfNat.ofNat 0 ≤ W i j) :
    ∃! P : ℝ, σ ≤ P ∧ MindFormal.LoadRegions.poolResidual N σ g P input W = OfNat.ofNat 0 :=
  @MindFormal.LoadRegions.fullPool_exists_unique N σ hσ g input W hW

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: all displayed finite supports, complete pool, offset, units, frequencies,
priorities and requirements are fixed comparison data. E: the entry's zero-start, noise-free
held-support and held-value comparison is used, with initially eligible release; every displayed
positive-domain, branch, order and differentiability condition is retained. This is a comparison
formula, not the mean of the native learner.  Named parameters and hypotheses: `N`, `σ`, `hσ`,
`g`, `input`, `W`, `hW`, `i`. Existing source: LoadRegions.fullPool_balanced. -/
@[clause "19.27" 58]
theorem result_19_27_fullPool_balanced
    (N : ℕ) {σ : ℝ} (hσ : OfNat.ofNat 0 < σ) (g : ℝ) (input : ℕ → ℝ)
      (W : (i : ℕ) → Fin i → ℝ) (hW : ∀ (i : ℕ) (j : Fin i), OfNat.ofNat 0 ≤ W i j) (i : Fin N) :
    MindFormal.LoadRegions.forward g (MindFormal.LoadRegions.fullPool N hσ g input W hW) input W i.val =
        MindFormal.normalizedTarget σ g
          (fun (j : Fin N) =>
            MindFormal.LoadRegions.forwardSupport g (MindFormal.LoadRegions.fullPool N hσ g input W hW) input W j.val)
          i :=
  @MindFormal.LoadRegions.fullPool_balanced N σ hσ g input W hW i

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: all displayed finite supports, complete pool, offset, units, frequencies,
priorities and requirements are fixed comparison data. E: the entry's zero-start, noise-free
held-support and held-value comparison is used, with initially eligible release; every displayed
positive-domain, branch, order and differentiability condition is retained. This is a comparison
formula, not the mean of the native learner.  Named parameters and hypotheses: `N`, `σ`, `σ'`,
`hσ`, `hσ'`, `increase`, `g`, `input`, `W`, `hW`. Existing source: LoadRegions.fullPool_strict. -/
@[clause "19.27" 59]
theorem result_19_27_fullPool_strict
    (N : ℕ) {σ σ' : ℝ} (hσ : OfNat.ofNat 0 < σ) (hσ' : OfNat.ofNat 0 < σ')
      (increase : σ < σ') (g : ℝ) (input : ℕ → ℝ) (W : (i : ℕ) → Fin i → ℝ)
      (hW : ∀ (i : ℕ) (j : Fin i), OfNat.ofNat 0 ≤ W i j) :
    MindFormal.LoadRegions.fullPool N hσ g input W hW < MindFormal.LoadRegions.fullPool N hσ' g input W hW :=
  @MindFormal.LoadRegions.fullPool_strict N σ σ' hσ hσ' increase g input W hW

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: all displayed finite supports, complete pool, offset, units, frequencies,
priorities and requirements are fixed comparison data. E: the entry's zero-start, noise-free
held-support and held-value comparison is used, with initially eligible release; every displayed
positive-domain, branch, order and differentiability condition is retained. This is a comparison
formula, not the mean of the native learner.  Named parameters and hypotheses: `N`, `σ`, `σ'`,
`hσ`, `hσ'`, `increase`, `g`, `input`, `W`, `hW`, `i`. Existing source:
LoadRegions.balanced_forward_antitone. -/
@[clause "19.27" 60]
theorem result_19_27_balanced_forward_antitone
    (N : ℕ) {σ σ' : ℝ} (hσ : OfNat.ofNat 0 < σ)
      (hσ' : OfNat.ofNat 0 < σ') (increase : σ ≤ σ') (g : ℝ) (input : ℕ → ℝ) (W : (i : ℕ) → Fin i → ℝ)
      (hW : ∀ (i : ℕ) (j : Fin i), OfNat.ofNat 0 ≤ W i j) (i : Fin N) :
    MindFormal.LoadRegions.forward g (MindFormal.LoadRegions.fullPool N hσ' g input W hW) input W i.val ≤
        MindFormal.LoadRegions.forward g (MindFormal.LoadRegions.fullPool N hσ g input W hW) input W i.val :=
  @MindFormal.LoadRegions.balanced_forward_antitone N σ σ' hσ hσ' increase g input W hW i

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: all displayed finite supports, complete pool, offset, units, frequencies,
priorities and requirements are fixed comparison data. E: the entry's zero-start, noise-free
held-support and held-value comparison is used, with initially eligible release; every displayed
positive-domain, branch, order and differentiability condition is retained. This is a comparison
formula, not the mean of the native learner.  Named parameters and hypotheses: `N`, `g`, `W`,
`I`, `hN`, `hg`, `hW`, `hcue`. Existing source: Tipping.width. -/
@[clause "19.27" 61]
theorem result_19_27_width
    {N g W I : ℝ} (hN : OfNat.ofNat 0 < N) (hg : OfNat.ofNat 0 < g) (hW : OfNat.ofNat 0 < W)
      (hcue : I < N * g * W * (OfNat.ofNat 1 - N * g)) :
    MindFormal.Tipping.leave N g W I - MindFormal.Tipping.enter N g I =
          (MindFormal.Tipping.Q N g W I - N * g * W) ^ OfNat.ofNat 2 / (g * W) ∧
        MindFormal.Tipping.enter N g I < MindFormal.Tipping.leave N g W I ∧ OfNat.ofNat 0 < MindFormal.Tipping.fold N g W I :=
  @MindFormal.Tipping.width N g W I hN hg hW hcue

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: all displayed finite supports, complete pool, offset, units, frequencies,
priorities and requirements are fixed comparison data. E: the entry's zero-start, noise-free
held-support and held-value comparison is used, with initially eligible release; every displayed
positive-domain, branch, order and differentiability condition is retained. This is a comparison
formula, not the mean of the native learner.  Named parameters and hypotheses: `N`, `g`, `W`,
`I`, `H`, `hN`, `hg`, `hW`, `hcue`. Existing source: Tipping.discriminant_zero_iff. -/
@[clause "19.27" 62]
theorem result_19_27_discriminant_zero_iff
    {N g W I H : ℝ} (hN : OfNat.ofNat 0 < N) (hg : OfNat.ofNat 0 < g)
      (hW : OfNat.ofNat 0 < W) (hcue : I < N * g * W * (OfNat.ofNat 1 - N * g)) :
    MindFormal.symD1 N I W H g ^ OfNat.ofNat 2 - OfNat.ofNat 4 * (N ^ OfNat.ofNat 2 * W) * MindFormal.symD0 N I H g =
          OfNat.ofNat 0 ↔
        H = MindFormal.Tipping.leave N g W I ∨ H = MindFormal.Tipping.otherFold N g W I :=
  @MindFormal.Tipping.discriminant_zero_iff N g W I H hN hg hW hcue

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: all displayed finite supports, complete pool, offset, units, frequencies,
priorities and requirements are fixed comparison data. E: the entry's zero-start, noise-free
held-support and held-value comparison is used, with initially eligible release; every displayed
positive-domain, branch, order and differentiability condition is retained. This is a comparison
formula, not the mean of the native learner.  Named parameters and hypotheses: `N`, `g`, `W`,
`I`, `hN`, `hg`, `hW`, `hcue`. Existing source: Tipping.fold_roots. -/
@[clause "19.27" 63]
theorem result_19_27_fold_roots
    {N g W I : ℝ} (hN : OfNat.ofNat 0 < N) (hg : OfNat.ofNat 0 < g)
      (hW : OfNat.ofNat 0 < W) (hcue : I < N * g * W * (OfNat.ofNat 1 - N * g)) :
    MindFormal.symRootLow N I W (MindFormal.Tipping.leave N g W I) g = MindFormal.Tipping.fold N g W I ∧
        MindFormal.symRootHigh N I W (MindFormal.Tipping.leave N g W I) g = MindFormal.Tipping.fold N g W I ∧
          OfNat.ofNat 0 < MindFormal.Tipping.fold N g W I ∧
            MindFormal.symRootLow N I W (MindFormal.Tipping.otherFold N g W I) g =
                -MindFormal.Tipping.Q N g W I / (N * W) - g ∧
              MindFormal.symRootHigh N I W (MindFormal.Tipping.otherFold N g W I) g =
                  -MindFormal.Tipping.Q N g W I / (N * W) - g ∧
                -MindFormal.Tipping.Q N g W I / (N * W) - g < OfNat.ofNat 0 :=
  @MindFormal.Tipping.fold_roots N g W I hN hg hW hcue

/-- 19.27; ORDER L33. P: all displayed finite supports, complete pool, offset, units, frequencies,
priorities and requirements are fixed comparison data. E: the entry's zero-start, noise-free
held-support and held-value comparison is used, with initially eligible release; every displayed
positive-domain, branch, order and differentiability condition is retained. This is a comparison
formula, not the mean of the native learner.  Named parameters and hypotheses: `N`, `g`, `W`,
`I`, `hN`, `hg`, `hW`, `hcue`. Existing source: Tipping.fold_roots. -/
@[clause "19.27" 65]
theorem result_19_27_upper_fold_negative
    {N g W I : ℝ} (hN : OfNat.ofNat 0 < N) (hg : OfNat.ofNat 0 < g)
      (hW : OfNat.ofNat 0 < W) (hcue : I < N * g * W * (OfNat.ofNat 1 - N * g)) :
    MindFormal.symRootLow N I W (MindFormal.Tipping.leave N g W I) g = MindFormal.Tipping.fold N g W I ∧
        MindFormal.symRootHigh N I W (MindFormal.Tipping.leave N g W I) g = MindFormal.Tipping.fold N g W I ∧
          OfNat.ofNat 0 < MindFormal.Tipping.fold N g W I ∧
            MindFormal.symRootLow N I W (MindFormal.Tipping.otherFold N g W I) g =
                -MindFormal.Tipping.Q N g W I / (N * W) - g ∧
              MindFormal.symRootHigh N I W (MindFormal.Tipping.otherFold N g W I) g =
                  -MindFormal.Tipping.Q N g W I / (N * W) - g ∧
                -MindFormal.Tipping.Q N g W I / (N * W) - g < OfNat.ofNat 0 :=
  @MindFormal.Tipping.fold_roots N g W I hN hg hW hcue

/-- 19.27; ORDER L33. P: all displayed finite supports, complete pool, offset, units, frequencies,
priorities and requirements are fixed comparison data. E: the entry's zero-start, noise-free
held-support and held-value comparison is used, with initially eligible release; every displayed
positive-domain, branch, order and differentiability condition is retained. This is a comparison
formula, not the mean of the native learner.  Named parameters and hypotheses: `N`, `g`, `W`,
`I`, `hN`, `hg`, `hW`, `hcue`. Existing source: Tipping.fold_roots. -/
@[clause "19.27" 64]
theorem result_19_27_lower_fold_positive
    {N g W I : ℝ} (hN : OfNat.ofNat 0 < N) (hg : OfNat.ofNat 0 < g)
      (hW : OfNat.ofNat 0 < W) (hcue : I < N * g * W * (OfNat.ofNat 1 - N * g)) :
    MindFormal.symRootLow N I W (MindFormal.Tipping.leave N g W I) g = MindFormal.Tipping.fold N g W I ∧
        MindFormal.symRootHigh N I W (MindFormal.Tipping.leave N g W I) g = MindFormal.Tipping.fold N g W I ∧
          OfNat.ofNat 0 < MindFormal.Tipping.fold N g W I ∧
            MindFormal.symRootLow N I W (MindFormal.Tipping.otherFold N g W I) g =
                -MindFormal.Tipping.Q N g W I / (N * W) - g ∧
              MindFormal.symRootHigh N I W (MindFormal.Tipping.otherFold N g W I) g =
                  -MindFormal.Tipping.Q N g W I / (N * W) - g ∧
                -MindFormal.Tipping.Q N g W I / (N * W) - g < OfNat.ofNat 0 :=
  @MindFormal.Tipping.fold_roots N g W I hN hg hW hcue

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: all displayed finite supports, complete pool, offset, units, frequencies,
priorities and requirements are fixed comparison data. E: the entry's zero-start, noise-free
held-support and held-value comparison is used, with initially eligible release; every displayed
positive-domain, branch, order and differentiability condition is retained. This is a comparison
formula, not the mean of the native learner.  Named parameters and hypotheses: `ν`, `N`, `g`,
`W`, `I`, `H`, `hν`, `hN`, `hg`, `hW`, `hI`, `hb`, `hcue`, `hH`, `hHl`. Existing source:
Tipping.coexistence. -/
@[clause "19.27" 66]
theorem result_19_27_coexistence
    {ν N g W I H : ℝ} (hν : OfNat.ofNat 0 < ν) (hN : OfNat.ofNat 1 ≤ N)
      (hg : OfNat.ofNat 0 < g) (hW : OfNat.ofNat 0 < W) (hI : OfNat.ofNat 0 < I)
      (hb : OfNat.ofNat 0 < OfNat.ofNat 1 - N * g) (hcue : I < N * g * W * (OfNat.ofNat 1 - N * g))
      (hH : MindFormal.Tipping.enter N g I < H) (hHl : H < MindFormal.Tipping.leave N g W I) :
    OfNat.ofNat 0 < MindFormal.symRootLow N I W H g ∧
        MindFormal.symRootLow N I W H g < MindFormal.symRootHigh N I W H g ∧
          MindFormal.symDrift ν N I W H g (OfNat.ofNat 0) = OfNat.ofNat 0 ∧
            MindFormal.symDrift ν N I W H g (MindFormal.symRootLow N I W H g) = OfNat.ofNat 0 ∧
              MindFormal.symDrift ν N I W H g (MindFormal.symRootHigh N I W H g) = OfNat.ofNat 0 ∧
                (∀ y ∈ Set.Ioo (OfNat.ofNat 0) (MindFormal.symRootLow N I W H g),
                    MindFormal.symDrift ν N I W H g y < OfNat.ofNat 0) ∧
                  (∀ y ∈ Set.Ioo (MindFormal.symRootLow N I W H g) (MindFormal.symRootHigh N I W H g),
                      OfNat.ofNat 0 < MindFormal.symDrift ν N I W H g y) ∧
                    ∀ (y : ℝ), MindFormal.symRootHigh N I W H g < y → MindFormal.symDrift ν N I W H g y < OfNat.ofNat 0 :=
  @MindFormal.Tipping.coexistence ν N g W I H hν hN hg hW hI hb hcue hH hHl

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: all displayed finite supports, complete pool, offset, units, frequencies,
priorities and requirements are fixed comparison data. E: the entry's zero-start, noise-free
held-support and held-value comparison is used, with initially eligible release; every displayed
positive-domain, branch, order and differentiability condition is retained. This is a comparison
formula, not the mean of the native learner.  Named parameters and hypotheses: `N`, `g`, `W`,
`I`, `H`, `α`, `hα`. Existing source: Tipping.bar_load_iff. -/
@[clause "19.27" 67]
theorem result_19_27_bar_load_iff
    {N g W I H α : ℝ} (hα : g + α ≠ OfNat.ofNat 0) :
    N ^ OfNat.ofNat 2 * W * α ^ OfNat.ofNat 2 + MindFormal.symD1 N I W H g * α + MindFormal.symD0 N I H g =
          OfNat.ofNat 0 ↔
        H = MindFormal.Tipping.barLoad N g W I α :=
  @MindFormal.Tipping.bar_load_iff N g W I H α hα

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: all displayed finite supports, complete pool, offset, units, frequencies,
priorities and requirements are fixed comparison data. E: the entry's zero-start, noise-free
held-support and held-value comparison is used, with initially eligible release; every displayed
positive-domain, branch, order and differentiability condition is retained. This is a comparison
formula, not the mean of the native learner.  Named parameters and hypotheses: `N`, `g`, `W`,
`I`, `α`, `hN`, `hg`, `hW`, `hcue`, `hl`. Existing source: Tipping.bar_upper_root. -/
@[clause "19.27" 68]
theorem result_19_27_bar_upper_root
    {N g W I α : ℝ} (hN : OfNat.ofNat 0 < N) (hg : OfNat.ofNat 0 < g)
      (hW : OfNat.ofNat 0 < W) (hcue : I < N * g * W * (OfNat.ofNat 1 - N * g)) (hl : MindFormal.Tipping.fold N g W I < α) :
    MindFormal.symRootHigh N I W (MindFormal.Tipping.barLoad N g W I α) g = α :=
  @MindFormal.Tipping.bar_upper_root N g W I α hN hg hW hcue hl

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: all displayed finite supports, complete pool, offset, units, frequencies,
priorities and requirements are fixed comparison data. E: the entry's zero-start, noise-free
held-support and held-value comparison is used, with initially eligible release; every displayed
positive-domain, branch, order and differentiability condition is retained. This is a comparison
formula, not the mean of the native learner.  Named parameters and hypotheses: `N`, `g`, `W`,
`I`, `α`, `hN`, `hg`, `hW`, `hcue`, `hl`, `hu`. Existing source: Tipping.bar_between. -/
@[clause "19.27" 69]
theorem result_19_27_bar_between
    {N g W I α : ℝ} (hN : OfNat.ofNat 0 < N) (hg : OfNat.ofNat 0 < g)
      (hW : OfNat.ofNat 0 < W) (hcue : I < N * g * W * (OfNat.ofNat 1 - N * g)) (hl : MindFormal.Tipping.fold N g W I < α)
      (hu : α < MindFormal.symRootHigh N I W (MindFormal.Tipping.enter N g I) g) :
    MindFormal.Tipping.enter N g I < MindFormal.Tipping.barLoad N g W I α ∧
        MindFormal.Tipping.barLoad N g W I α < MindFormal.Tipping.leave N g W I :=
  @MindFormal.Tipping.bar_between N g W I α hN hg hW hcue hl hu

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: all displayed finite supports, complete pool, offset, units, frequencies,
priorities and requirements are fixed comparison data. E: the entry's zero-start, noise-free
held-support and held-value comparison is used, with initially eligible release; every displayed
positive-domain, branch, order and differentiability condition is retained. This is a comparison
formula, not the mean of the native learner. P: S is the declared finite supported set. E: hS is
exactly the positive-bar support condition; the strict positive floor makes the total share
strictly below one. Named parameters and hypotheses: `C`, `_inst`, `σ`, `g`, `bar`, `J`, `hσ`,
`hJ`, `hbar`, `S`, `hS`. Existing source: SupportRead.supported_target_budget. -/
@[clause "19.27" 70]
theorem result_19_27_supported_target_budget
    {C : Type u_1} [_inst : Fintype C] (σ g bar : ℝ) (J : C → ℝ)
      (hσ : OfNat.ofNat 0 < σ) (hJ : ∀ (i : C), OfNat.ofNat 0 ≤ J i) (hbar : OfNat.ofNat 0 < bar) (S : Finset C)
      (hS : ∀ i ∈ S, bar ≤ MindFormal.normalizedTarget σ g J i) :
    S.card.cast * (bar + g) < OfNat.ofNat 1 :=
  @MindFormal.SupportRead.supported_target_budget C _inst σ g bar J hσ hJ hbar S hS

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: E is the complete admitted own-noise experiment at its ordinary floor,
B,C,R the existing finite box/load/output certificates where used. E: all displayed horizon,
coefficient, input, clock and strict read margins are named. Every native writer, focus and
action return continues. E: held fixes the score reference and its value bank, error bounds its
activity discrepancy, and every pair and deadline margin is retained. Named parameters and
hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `H`,
`B`, `C`, `R`, `hH`, `e`, `target`, `need`, `he`, `hn`, `held`, `error`, `w`, `hw`, `deadline`,
`pairs`. Existing source: FourReads.native_inner_region. -/
@[clause "19.27"]
theorem result_19_27_native_inner_region
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      {E : MindFormal.StateExperiment Ω N n T Λ J} {H : NNReal} {B : MindFormal.OwnBox E H}
      (C : MindFormal.LoadComparison B) (R : MindFormal.OutputComparison C) (hH : H ≤ E.horizon) (e target need : Fin N → ℝ)
      (he : ∀ (i : Fin N), OfNat.ofNat 0 ≤ e i) (hn : ∀ (i : Fin N), e i < need i)
      (held :
        ∀ t ∈ Set.Icc (OfNat.ofNat 0) H.toReal,
          ∀ (i : Fin N),
            R.score t i =
              MindFormal.referenceActivity E.mind.activity.ν (target i) (OfNat.ofNat 0) t + E.mind.reads.actionBar - need i)
      (error : ∀ t ∈ Set.Icc (OfNat.ofNat 0) H.toReal, ∀ (i : Fin N), R.error t i ≤ e i) (w : Fin N)
      (hw : E.mind.reads.outputs w = Bool.true)
      (deadline : need w + e w ≤ MindFormal.referenceActivity E.mind.activity.ν (target w) (OfNat.ofNat 0) H.toReal)
      (pairs :
        ∀ (j : Fin N),
          j ≠ w →
            E.mind.reads.outputs j = Bool.true →
              OfNat.ofNat 0 < target j → (need w + e w) * target j < (need j - e j) * target w) :
    OfNat.ofNat 1 - B.errorProbability ≤
        E.ground.μ.real
          {ω : Ω | (MindFormal.FourReads.firstMark fun (k : ℕ) => E.supportRecord H Bool.false k ω) = Option.some w} :=
  @MindFormal.FourReads.native_inner_region Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E H B C R hH e target need he hn held error w hw deadline pairs

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: E is the complete admitted own-noise experiment at its ordinary floor,
B,C,R the existing finite box/load/output certificates where used. E: all displayed horizon,
coefficient, input, clock and strict read margins are named. Every native writer, focus and
action return continues. E: held fixes the score reference and its value bank; all winning marks
on the same good event satisfy the relaxed deadline and pair margins. Named parameters and
hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `H`,
`B`, `C`, `R`, `hH`, `e`, `target`, `need`, `hn`, `held`, `error`. Existing source:
FourReads.native_outer_region. -/
@[clause "19.27"]
theorem result_19_27_native_outer_region
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      {E : MindFormal.StateExperiment Ω N n T Λ J} {H : NNReal} {B : MindFormal.OwnBox E H}
      (C : MindFormal.LoadComparison B) (R : MindFormal.OutputComparison C) (hH : H ≤ E.horizon) (e target need : Fin N → ℝ)
      (hn : ∀ (i : Fin N), e i < need i)
      (held :
        ∀ t ∈ Set.Icc (OfNat.ofNat 0) H.toReal,
          ∀ (i : Fin N),
            R.score t i =
              MindFormal.referenceActivity E.mind.activity.ν (target i) (OfNat.ofNat 0) t + E.mind.reads.actionBar - need i)
      (error : ∀ t ∈ Set.Icc (OfNat.ofNat 0) H.toReal, ∀ (i : Fin N), R.error t i ≤ e i) :
    ∃ (good : Set Ω),
        MeasurableSet good ∧
          OfNat.ofNat 1 - B.errorProbability ≤ E.ground.μ.real good ∧
            ∀ ω ∈ good,
              ∀ (t : ℝ) (w : Fin N),
                (((E.supportHistory ω).native H.toReal Bool.false).search (OfNat.ofNat 0)).event = Option.some (t, w) →
                  need w - e w ≤ MindFormal.referenceActivity E.mind.activity.ν (target w) (OfNat.ofNat 0) H.toReal ∧
                    ∀ (j : Fin N),
                      E.mind.reads.outputs j = Bool.true →
                        OfNat.ofNat 0 < target j → (need w - e w) * target j ≤ (need j + e j) * target w :=
  @MindFormal.FourReads.native_outer_region Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E H B C R hH e target need hn held error

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: G is any complete PhysicalGlobalData realization, with its original drift,
activity and driver. E: t is inside the nonnegative horizon and noise bounds each raw innovation
through it. The sum includes the exponentially retained initial activity and twice every
innovation allowance, with no held-target condition. Named parameters and hypotheses: `N`, `n`,
`T`, `Λ`, `_inst`, `_inst_1`, `G`, `H`, `t`, `ht`, `b`, `noise`. Existing source:
FourReads.activity_sum_own. -/
@[clause "19.27" 73]
theorem result_19_27_activity_sum_own
    {N n : ℕ} {T : Type u_1} {Λ : Type u_2} [_inst : Fintype T]
      [_inst_1 : Fintype Λ] (G : MindFormal.PhysicalGlobalData N n T Λ) {H t : ℝ} (ht : t ∈ Set.Icc (OfNat.ofNat 0) H)
      (b : Fin N → ℝ)
      (noise :
        ∀ (i : Fin N), ∀ s ∈ Set.Icc (OfNat.ofNat 0) H, |DFunLike.coe G.driver s.toNNReal (Sum.inr (Sum.inl i))| ≤ b i) :
    ∑ i : Fin N, G.x t i ≤
        Real.exp (-G.data.activity.ν * t) * ∑ i : Fin N, G.x (OfNat.ofNat 0) i +
            MindFormal.LoadRegions.rise G.data.activity.ν t * (OfNat.ofNat 1 - G.data.activity.g) +
          OfNat.ofNat 2 * ∑ i : Fin N, b i :=
  @MindFormal.FourReads.activity_sum_own N n T Λ _inst _inst_1 G H t ht b noise

end

section
attribute [local instance] Classical.propDecidable
/-- 19.27; ORDER L33. P: G,t,alpha specify any original complete own-noise realization and read.
Nonnegative activity supplies the finite-count inequality directly; this is distinct from the
simultaneous-target budget. Named parameters and hypotheses: `N`, `n`, `T`, `Λ`, `_inst`,
`_inst_1`, `G`, `t`, `α`. Existing source: FourReads.aware_count_own. -/
@[clause "19.27" 74]
theorem result_19_27_aware_count_own
    {N n : ℕ} {T : Type u_1} {Λ : Type u_2} [_inst : Fintype T]
      [_inst_1 : Fintype Λ] (G : MindFormal.PhysicalGlobalData N n T Λ) (t α : ℝ) :
    (Finset.univ.filter (fun (i : Fin N) => α ≤ G.x t i)).card.cast * α ≤ ∑ i : Fin N, G.x t i :=
  @MindFormal.FourReads.aware_count_own N n T Λ _inst _inst_1 G t α

end

/-- 19.28; ORDER L33. P: Z,regions,b,z specify an arbitrary family of four available tests.
Unavailable invariant tests are not assigned the empty region; the theorem identifies membership
with the four-bit label. Named parameters and hypotheses: `Z`, `regions`, `b`, `z`. Existing
source: ReadPatterns.cell_iff. -/
@[clause "19.28" 1]
theorem result_19_28_cell_iff
    {Z : Type u_1} (regions : Fin (OfNat.ofNat 4) → Set Z)
      (b : Fin (OfNat.ofNat 4) → Bool) (z : Z) :
    z ∈ MindFormal.ReadPatterns.cell regions b ↔ MindFormal.ReadPatterns.pattern regions z = b :=
  @MindFormal.ReadPatterns.cell_iff Z regions b z

/-- 19.28; ORDER L33. P: Z,regions,b specify the same available family and label. The existential
concerns this family only and does not assert native realizability. Named parameters and
hypotheses: `Z`, `regions`, `b`. Existing source: ReadPatterns.occurs_iff. -/
@[clause "19.28" 2]
theorem result_19_28_occurs_iff
    {Z : Type u_1} (regions : Fin (OfNat.ofNat 4) → Set Z)
      (b : Fin (OfNat.ofNat 4) → Bool) :
    (∃ (z : Z), MindFormal.ReadPatterns.pattern regions z = b) ↔ (MindFormal.ReadPatterns.cell regions b).Nonempty :=
  @MindFormal.ReadPatterns.occurs_iff Z regions b

/-- 19.28; ORDER L33. P: the fixed units, meanings, supports, dominant-act payoff and priority are
the comparison of KM1.2, not choices after the desired bits. E: the entry explicitly uses the
zero-start, noise-free held-support/held-value family and its displayed positive neighbourhood.
This is a comparison classification, not a census of moving native minds.  Named parameters and
hypotheses: `α`, `P`, `δ`, `h`. Existing source: ReadPatterns.logic_iff. -/
@[clause "19.28" 3]
theorem result_19_28_logic_iff
    {α P δ : ℝ} (h : MindFormal.ReadPatterns.neighbourhood α P δ) :
    α ≤
          MindFormal.LoadRegions.activity (OfNat.ofNat 1 / OfNat.ofNat 10) P
            (MindFormal.LoadRegions.rise (OfNat.ofNat 1) (OfNat.ofNat 3)) (OfNat.ofNat 7 / OfNat.ofNat 20) ↔
        OfNat.ofNat 0 ≤ MindFormal.ReadPatterns.logicResidual α P :=
  @MindFormal.ReadPatterns.logic_iff α P δ h

/-- 19.28; ORDER L33. P: the fixed units, meanings, supports, dominant-act payoff and priority are
the comparison of KM1.2, not choices after the desired bits. E: the entry explicitly uses the
zero-start, noise-free held-support/held-value family and its displayed positive neighbourhood.
This is a comparison classification, not a census of moving native minds. E: hP is the positive
pool. Both original atom equalities, the fixed positive unit and frequencies are retained. Named
parameters and hypotheses: `P`, `hP`. Existing source: ReadPatterns.calibration_iff. -/
@[clause "19.28" 4]
theorem result_19_28_calibration_iff
    {P : ℝ} (hP : OfNat.ofNat 0 < P) :
    MindFormal.LoadRegions.activity (OfNat.ofNat 1 / OfNat.ofNat 10) P
                (MindFormal.LoadRegions.rise (OfNat.ofNat 1) (OfNat.ofNat 3)) (OfNat.ofNat 8 / OfNat.ofNat 5) /
              (OfNat.ofNat 2 * MindFormal.LoadRegions.rise (OfNat.ofNat 1) (OfNat.ofNat 3) / OfNat.ofNat 3) =
            OfNat.ofNat 13 / OfNat.ofNat 20 ∧
          MindFormal.LoadRegions.activity (OfNat.ofNat 1 / OfNat.ofNat 10) P
                (MindFormal.LoadRegions.rise (OfNat.ofNat 1) (OfNat.ofNat 3)) (OfNat.ofNat 1) /
              (OfNat.ofNat 2 * MindFormal.LoadRegions.rise (OfNat.ofNat 1) (OfNat.ofNat 3) / OfNat.ofNat 3) =
            OfNat.ofNat 7 / OfNat.ofNat 20 ↔
        MindFormal.ReadPatterns.probabilityResidual P = OfNat.ofNat 0 :=
  @MindFormal.ReadPatterns.calibration_iff P hP

/-- 19.28; ORDER L33. P: the fixed units, meanings, supports, dominant-act payoff and priority are
the comparison of KM1.2, not choices after the desired bits. E: the entry explicitly uses the
zero-start, noise-free held-support/held-value family and its displayed positive neighbourhood.
This is a comparison classification, not a census of moving native minds. The same first-race
event retains its deadline and priority at equality. Named parameters and hypotheses: `α`, `P`,
`δ`, `h`. Existing source: ReadPatterns.first_zero_iff. -/
@[clause "19.28" 5]
theorem result_19_28_first_zero_iff
    {α P δ : ℝ} (h : MindFormal.ReadPatterns.neighbourhood α P δ) :
    (∃ t ≤ OfNat.ofNat 3,
          MindFormal.FirstAt
            (fun (j : Fin (OfNat.ofNat 2)) =>
              MindFormal.referenceActivity (OfNat.ofNat 1)
                (Max.max (MindFormal.LoadRegions.exampleSupport j / P - OfNat.ofNat 1 / OfNat.ofNat 10) (OfNat.ofNat 0))
                (OfNat.ofNat 0))
            (MindFormal.ReadPatterns.need δ) t (0 : Fin 2)) ↔
        OfNat.ofNat 0 ≤ MindFormal.ReadPatterns.utilityResidual P δ :=
  @MindFormal.ReadPatterns.first_zero_iff α P δ h

/-- 19.28; ORDER L33. P: the fixed units, meanings, supports, dominant-act payoff and priority are
the comparison of KM1.2, not choices after the desired bits. E: the entry explicitly uses the
zero-start, noise-free held-support/held-value family and its displayed positive neighbourhood.
This is a comparison classification, not a census of moving native minds. P: J is any nonempty
finite comparison player family. This is the explicitly computed product point law, not a
supplied stationary law. Named parameters and hypotheses: `J`, `_inst`, `_inst_1`,
`_inst_extra_3`, `P`, `δ`. Existing source: ReadPatterns.nash_utility_iff. -/
@[clause "19.28" 6]
theorem result_19_28_nash_utility_iff
    {J : Type u_1} [_inst : Fintype J] [_inst_1 : DecidableEq J] [_inst_extra_3 : Nonempty J]
      (P δ : ℝ) :
    MindFormal.Games.NashTest (MindFormal.LoadRegions.point fun (_x : J) => MindFormal.ReadPatterns.winner P δ)
          (fun (_x : J) => MindFormal.LoadRegions.point (MindFormal.ReadPatterns.winner P δ))
          (MindFormal.Games.gamePayoff (fun (_x : J) => MindFormal.LoadRegions.point (MindFormal.ReadPatterns.winner P δ))
            MindFormal.ReadPatterns.dominantPayoff) ↔
        OfNat.ofNat 0 ≤ MindFormal.ReadPatterns.utilityResidual P δ :=
  @MindFormal.ReadPatterns.nash_utility_iff J _inst _inst_1 _inst_extra_3 P δ

/-- 19.28; ORDER L33. P: the fixed units, meanings, supports, dominant-act payoff and priority are
the comparison of KM1.2, not choices after the desired bits. E: the entry explicitly uses the
zero-start, noise-free held-support/held-value family and its displayed positive neighbourhood.
This is a comparison classification, not a census of moving native minds. The conjunction
verifies the single centre, its domain and its coincident passage times. Named parameters and
hypotheses: . Existing source: ReadPatterns.centre. -/
@[clause "19.28" 7]
theorem result_19_28_centre :
    MindFormal.ReadPatterns.neighbourhood
        (MindFormal.LoadRegions.rise (OfNat.ofNat 1) (OfNat.ofNat 3) / OfNat.ofNat 60) (OfNat.ofNat 3)
        (OfNat.ofNat 1 / OfNat.ofNat 60) ∧
      MindFormal.ReadPatterns.logicResidual (MindFormal.LoadRegions.rise (OfNat.ofNat 1) (OfNat.ofNat 3) / OfNat.ofNat 60)
            (OfNat.ofNat 3) =
          OfNat.ofNat 0 ∧
        MindFormal.ReadPatterns.probabilityResidual (OfNat.ofNat 3) = OfNat.ofNat 0 ∧
          MindFormal.ReadPatterns.utilityResidual (OfNat.ofNat 3) (OfNat.ofNat 1 / OfNat.ofNat 60) = OfNat.ofNat 0 ∧
            (∀ (j : Fin (OfNat.ofNat 2)),
                MindFormal.passageTime (OfNat.ofNat 1)
                    (Max.max (MindFormal.LoadRegions.exampleSupport j / OfNat.ofNat 3 - OfNat.ofNat 1 / OfNat.ofNat 10)
                      (OfNat.ofNat 0))
                    (OfNat.ofNat 0) (MindFormal.ReadPatterns.need (OfNat.ofNat 1 / OfNat.ofNat 60) j) =
                  Real.log (OfNat.ofNat 2)) ∧
              Real.log (OfNat.ofNat 2) < OfNat.ofNat 3 :=
  @MindFormal.ReadPatterns.centre

/-- 19.28; ORDER L33. P: the fixed units, meanings, supports, dominant-act payoff and priority are
the comparison of KM1.2, not choices after the desired bits. E: the entry explicitly uses the
zero-start, noise-free held-support/held-value family and its displayed positive neighbourhood.
This is a comparison classification, not a census of moving native minds. P: alpha,delta are
arbitrary and P is positive. The exact determinant 39 h/(25 P squared) and its positive sign
concern the continuous residuals. Named parameters and hypotheses: `α`, `δ`, `P`, `hP`. Existing
source: ReadPatterns.jacobian_determinant. -/
@[clause "19.28" 8]
theorem result_19_28_jacobian_determinant
    (α δ : ℝ) {P : ℝ} (hP : OfNat.ofNat 0 < P) :
    (MindFormal.ReadPatterns.jacobian α P δ).det =
          OfNat.ofNat 39 * MindFormal.LoadRegions.rise (OfNat.ofNat 1) (OfNat.ofNat 3) /
            (OfNat.ofNat 25 * P ^ OfNat.ofNat 2) ∧
        OfNat.ofNat 0 < (MindFormal.ReadPatterns.jacobian α P δ).det :=
  @MindFormal.ReadPatterns.jacobian_determinant α δ P hP

/-- 19.28; ORDER L33. P: the fixed units, meanings, supports, dominant-act payoff and priority are
the comparison of KM1.2, not choices after the desired bits. E: the entry explicitly uses the
zero-start, noise-free held-support/held-value family and its displayed positive neighbourhood.
This is a comparison classification, not a census of moving native minds. The iff includes
actual witnesses inside the same admissible neighbourhood. Named parameters and hypotheses: `b`.
Existing source: ReadPatterns.patterns_exact. -/
@[clause "19.28" 9]
theorem result_19_28_patterns_exact
    (b : Fin (OfNat.ofNat 4) → Bool) :
    (∃ (x : Fin (OfNat.ofNat 3) → ℝ),
          MindFormal.ReadPatterns.neighbourhood (x (0 : Fin 3))
              (x (1 : Fin 3)) (x (2 : Fin 3)) ∧
            MindFormal.ReadPatterns.pattern MindFormal.ReadPatterns.comparisonRegions x = b) ↔
        b (3 : Fin 4) = b (2 : Fin 4) :=
  @MindFormal.ReadPatterns.patterns_exact b

/-- 19.28; ORDER L33. P: the fixed units, meanings, supports, dominant-act payoff and priority are
the comparison of KM1.2, not choices after the desired bits. E: the entry explicitly uses the
zero-start, noise-free held-support/held-value family and its displayed positive neighbourhood.
This is a comparison classification, not a census of moving native minds. The reverse exclusion
is the negative direction of the same iff; no statement about other preparations follows. Named
parameters and hypotheses: `b`. Existing source: ReadPatterns.patterns_exact. -/
@[clause "19.28" 10]
theorem result_19_28_excluded_patterns
    (b : Fin (OfNat.ofNat 4) → Bool) :
    (∃ (x : Fin (OfNat.ofNat 3) → ℝ),
          MindFormal.ReadPatterns.neighbourhood (x (0 : Fin 3))
              (x (1 : Fin 3)) (x (2 : Fin 3)) ∧
            MindFormal.ReadPatterns.pattern MindFormal.ReadPatterns.comparisonRegions x = b) ↔
        b (3 : Fin 4) = b (2 : Fin 4) :=
  @MindFormal.ReadPatterns.patterns_exact b

/-- 19.28; ORDER L33. P: the fixed units, meanings, supports, dominant-act payoff and priority are
the comparison of KM1.2, not choices after the desired bits. E: the entry explicitly uses the
zero-start, noise-free held-support/held-value family and its displayed positive neighbourhood.
This is a comparison classification, not a census of moving native minds.  Named parameters and
hypotheses: `b`. Existing source: ReadPatterns.listed_patterns. -/
@[clause "19.28" 11]
theorem result_19_28_listed_patterns
    (b : Fin (OfNat.ofNat 4) → Bool) :
    b (3 : Fin 4) = b (2 : Fin 4) ↔
        b ∈
          ({![Bool.false, Bool.false, Bool.false, Bool.false], ![Bool.false, Bool.false, Bool.true, Bool.true],
            ![Bool.false, Bool.true, Bool.false, Bool.false], ![Bool.false, Bool.true, Bool.true, Bool.true],
            ![Bool.true, Bool.false, Bool.false, Bool.false], ![Bool.true, Bool.false, Bool.true, Bool.true],
            ![Bool.true, Bool.true, Bool.false, Bool.false], ![Bool.true, Bool.true, Bool.true, Bool.true]} : Finset (Fin 4 → Bool)) :=
  @MindFormal.ReadPatterns.listed_patterns b

/-- 19.28; ORDER L33. P: the fixed units, meanings, supports, dominant-act payoff and priority are
the comparison of KM1.2, not choices after the desired bits. E: the entry explicitly uses the
zero-start, noise-free held-support/held-value family and its displayed positive neighbourhood.
This is a comparison classification, not a census of moving native minds. P: l,p,u are the three
chosen bits. Only alpha,P,delta move; witness_neighbourhood establishes their common domain.
Named parameters and hypotheses: `l`, `p`, `u`. Existing source: ReadPatterns.witness_pattern. -/
@[clause "19.28" 12]
theorem result_19_28_witness_pattern
    (l p u : Bool) :
    MindFormal.ReadPatterns.pattern MindFormal.ReadPatterns.comparisonRegions (MindFormal.ReadPatterns.witness l p u) =
        ![l, p, u, u] :=
  @MindFormal.ReadPatterns.witness_pattern l p u

/-- 19.28; ORDER L33. P: tau,forecast,kappa specify the declared temporal comparison. E: hcont is
right continuity at zero, hode is the zero-residual ODE at positive times, hkappa is nonnegative
delivery, and hterminal is transversality. Discounted integrability is concluded with the
integral, not supplied. Named parameters and hypotheses: `τ`, `forecast`, `κ`, `hcont`, `hode`,
`hκ`, `hterminal`. Existing source: ReadPatterns.prediction_integral. -/
@[clause "19.28" 13]
theorem result_19_28_prediction_integral
    (τ : ℝ) (forecast κ : ℝ → ℝ)
      (hcont : ContinuousWithinAt forecast (Set.Ici (OfNat.ofNat 0)) (OfNat.ofNat 0))
      (hode : ∀ t ∈ Set.Ioi (OfNat.ofNat 0), HasDerivAt forecast (forecast t / τ - κ t) t)
      (hκ : ∀ t ∈ Set.Ioi (OfNat.ofNat 0), OfNat.ofNat 0 ≤ κ t)
      (hterminal : Filter.Tendsto (fun (t : ℝ) => Real.exp (-t / τ) * forecast t) Filter.atTop (nhds (OfNat.ofNat 0))) :
    MeasureTheory.IntegrableOn (fun (t : ℝ) => Real.exp (-t / τ) * κ t) (Set.Ioi (OfNat.ofNat 0))
          MeasureTheory.MeasureSpace.volume ∧
        forecast (OfNat.ofNat 0) = ∫ (t : ℝ) in Set.Ioi (OfNat.ofNat 0), Real.exp (-t / τ) * κ t :=
  @MindFormal.ReadPatterns.prediction_integral τ forecast κ hcont hode hκ hterminal

/-- 19.28; ORDER L33. P: phi,L,tau,R0,R1,d0,d1 give the same shape, finite window, patience, scales
and delays. E: every displayed positivity, measurability, nonnegativity, boundedness and
compact-support hold is retained, including the corrected positive total delivery hdelivery. The
common discounted factor is proved positive. Named parameters and hypotheses: `φ`, `L`, `τ`,
`R₀`, `R₁`, `d₀`, `d₁`, `hτ`, `_hR₀`, `_hR₁`, `hd₀`, `hd₁`, `_hL`, `hm`, `hn`, `hb`, `hs`,
`hdelivery`. Existing source: ReadPatterns.shifted_shape_ratio. -/
@[clause "19.28" 14]
theorem result_19_28_shifted_shape_ratio
    {φ : ℝ → ℝ} {L τ R₀ R₁ d₀ d₁ : ℝ} (hτ : OfNat.ofNat 0 < τ)
      (_hR₀ : OfNat.ofNat 0 < R₀) (_hR₁ : OfNat.ofNat 0 < R₁) (hd₀ : OfNat.ofNat 0 ≤ d₀) (hd₁ : OfNat.ofNat 0 ≤ d₁)
      (_hL : OfNat.ofNat 0 < L) (hm : Measurable φ) (hn : ∀ (t : ℝ), OfNat.ofNat 0 ≤ φ t)
      (hb : ∃ (M : ℝ), ∀ (t : ℝ), φ t ≤ M) (hs : ∀ t ∉ Set.Icc (OfNat.ofNat 0) L, φ t = OfNat.ofNat 0)
      (hdelivery : OfNat.ofNat 0 < ∫ (t : ℝ), φ t) :
    MindFormal.ReadPatterns.deliveryValue φ τ R₁ d₁ / MindFormal.ReadPatterns.deliveryValue φ τ R₀ d₀ =
        R₁ / R₀ * Real.exp (-(d₁ - d₀) / τ) :=
  @MindFormal.ReadPatterns.shifted_shape_ratio φ L τ R₀ R₁ d₀ d₁ hτ _hR₀ _hR₁ hd₀ hd₁ _hL hm hn hb hs hdelivery

/-- 19.28; ORDER L33. P: the same fixed shape and delivery parameters. E: the corrected positive
total delivery and all shape holds are retained, with strictly later delay and larger scale. The
conclusion compares values themselves; its application to a choice requires the entry's
separately specified order-preserving action read. Named parameters and hypotheses: `φ`, `L`,
`τ`, `R₀`, `R₁`, `d₀`, `d₁`, `hτ`, `hR₀`, `hR₁`, `hd₀`, `hd₁`, `hL`, `hm`, `hn`, `hb`, `hs`,
`hdelivery`, `_hlater`, `hlarger`. Existing source: ReadPatterns.later_value_iff. -/
@[clause "19.28" 15]
theorem result_19_28_later_value_iff
    {φ : ℝ → ℝ} {L τ R₀ R₁ d₀ d₁ : ℝ} (hτ : OfNat.ofNat 0 < τ)
      (hR₀ : OfNat.ofNat 0 < R₀) (hR₁ : OfNat.ofNat 0 < R₁) (hd₀ : OfNat.ofNat 0 ≤ d₀) (hd₁ : OfNat.ofNat 0 ≤ d₁)
      (hL : OfNat.ofNat 0 < L) (hm : Measurable φ) (hn : ∀ (t : ℝ), OfNat.ofNat 0 ≤ φ t)
      (hb : ∃ (M : ℝ), ∀ (t : ℝ), φ t ≤ M) (hs : ∀ t ∉ Set.Icc (OfNat.ofNat 0) L, φ t = OfNat.ofNat 0)
      (hdelivery : OfNat.ofNat 0 < ∫ (t : ℝ), φ t) (_hlater : d₀ < d₁) (hlarger : R₀ < R₁) :
    MindFormal.ReadPatterns.deliveryValue φ τ R₀ d₀ < MindFormal.ReadPatterns.deliveryValue φ τ R₁ d₁ ↔
        (d₁ - d₀) / Real.log (R₁ / R₀) < τ :=
  @MindFormal.ReadPatterns.later_value_iff φ L τ R₀ R₁ d₀ d₁ hτ hR₀ hR₁ hd₀ hd₁ hL hm hn hb hs hdelivery _hlater hlarger

/-- 19.28; ORDER L33. P: the common shape, finite window, positive scales and nonnegative delays are
fixed. E: measurable, nonnegative, bounded compact support, positive total delivery and strictly
later second delivery are retained. No ordering of the scales is needed for this ratio
monotonicity. Named parameters and hypotheses: `φ`, `L`, `R₀`, `R₁`, `d₀`, `d₁`, `hR₀`, `hR₁`,
`hd₀`, `hd₁`, `hL`, `hm`, `hn`, `hb`, `hs`, `hdelivery`, `hlater`. Existing source:
ReadPatterns.value_ratio_strictMonoOn. -/
@[clause "19.28" 16]
theorem result_19_28_value_ratio_strictMonoOn
    {φ : ℝ → ℝ} {L R₀ R₁ d₀ d₁ : ℝ} (hR₀ : OfNat.ofNat 0 < R₀)
      (hR₁ : OfNat.ofNat 0 < R₁) (hd₀ : OfNat.ofNat 0 ≤ d₀) (hd₁ : OfNat.ofNat 0 ≤ d₁) (hL : OfNat.ofNat 0 < L)
      (hm : Measurable φ) (hn : ∀ (t : ℝ), OfNat.ofNat 0 ≤ φ t) (hb : ∃ (M : ℝ), ∀ (t : ℝ), φ t ≤ M)
      (hs : ∀ t ∉ Set.Icc (OfNat.ofNat 0) L, φ t = OfNat.ofNat 0) (hdelivery : OfNat.ofNat 0 < ∫ (t : ℝ), φ t)
      (hlater : d₀ < d₁) :
    StrictMonoOn
        (fun (τ : ℝ) => MindFormal.ReadPatterns.deliveryValue φ τ R₁ d₁ / MindFormal.ReadPatterns.deliveryValue φ τ R₀ d₀)
        (Set.Ioi (OfNat.ofNat 0)) :=
  @MindFormal.ReadPatterns.value_ratio_strictMonoOn φ L R₀ R₁ d₀ d₁ hR₀ hR₁ hd₀ hd₁ hL hm hn hb hs hdelivery hlater

end
end MindFormal

/-! ORDER L62: MT18.1's four fully moving worked preparations.
All 21 declarations are candidates pending an independent read; L62.md records scope and inputs. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open TaskPreparations

/-- 19.54.1; ORDER L62. P: Ω, mΩ, G and hG give the measurable sample space and the original completed Brownian ground.
The two-conclusion semantic test uses the independent total-and-gap arithmetic key,
with strict majority on the five-cent conclusion and a weak negative test on ten cents. No actual path, winner or probability is supplied. E/U: none. See L62.md. -/
theorem result_19_54_1_L62
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (G : EquationGround Ω (Coord 8)) (hG : CompletedEquationGround G) :
    let E := quietChecking G hG (3 / 2)
    ∀ i ∈ ({3, 4} : Finset (Fin 8)),
      (1 / 2 < E.ground.μ.real {ω | FourReads.awareness (E.supportHistory ω).x (12 / 100) 10 i}) ↔
        (∀ bat ball : ℝ, bat + ball = 11 / 10 → bat - ball = 1 →
          ball = if i = 4 then 1 / 20 else 1 / 10) := by
  let E := quietChecking G hG (3 / 2)
  exact (checking_semantic_test_iff E).mpr (strong_quiet_tests G hG).1

/-- 19.54.2; ORDER L62. P: Ω, mΩ, G and hG give the measurable sample space and the original completed Brownian ground.
The strict-majority first-V test includes no act as failure. The fixed menu is the
actual integrated extra-delivery utility verified in checking_return_utility; five cents uniquely maximizes it. No actual path, winner or probability is supplied. E/U: none. See L62.md. -/
theorem result_19_54_2_L62
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (G : EquationGround Ω (Coord 8)) (hG : CompletedEquationGround G) :
    let E := quietChecking G hG (3 / 2)
    (∀ᵐ ω ∂G.μ, ∀ t i, E.supportRecord 10 false 0 ω = (t, Sum.inl i) →
      (∫ u in Ioo t (t + 10),
        ((((E.supportHistory ω).input u 6 - tiny) / tiny -
          ((E.supportHistory ω).input u 7 - tiny / 2) / tiny) / (10 * tiny))) =
        2 * checkingCode i - 3) ∧
    FourReads.maximizers ({3, 4} : Finset (Fin 8)) (fun i ↦ 2 * checkingCode i - 3) = {4} ∧
      FourReads.MajorityUtility E 10 4 :=
  ⟨checking_realized_utility (3 / 2) G hG (fun _ ↦ 1 / 10) (by intro ω; norm_num) measurable_const,
    checking_utility_menu.2.2, (strong_quiet_tests G hG).2⟩

/-- 19.54.3; ORDER L62. P: Ω, mΩ, G and hG give the measurable sample space and the original completed Brownian ground. P: χ, hχ, hF0 and hlaw are the bounded received draw, its time-zero measurability and the printed two-point law.
The two-conclusion semantic test uses the independent total-and-gap arithmetic key,
with strict majority on the five-cent conclusion and a weak negative test on ten cents. No actual path, winner or probability is supplied. E/U: none. See L62.md. -/
theorem result_19_54_3_L62
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (G : EquationGround Ω (Coord 8)) (hG : CompletedEquationGround G)
    (χ : Ω → ℝ) (hχ : ∀ ω, χ ω ∈ Icc (0 : ℝ) (1 / 7))
    (hF0 : Measurable[G.filtration 0] χ) (hlaw : HasLaw χ uncertainLaw G.μ) :
    let E := checkingExperiment (3 / 2) G hG χ hχ hF0
    ∀ i ∈ ({3, 4} : Finset (Fin 8)),
      (1 / 2 < E.ground.μ.real {ω | FourReads.awareness (E.supportHistory ω).x (12 / 100) 10 i}) ↔
        (∀ bat ball : ℝ, bat + ball = 11 / 10 → bat - ball = 1 →
          ball = if i = 4 then 1 / 20 else 1 / 10) := by
  let E := checkingExperiment (3 / 2) G hG χ hχ hF0
  exact (checking_semantic_test_iff E).mpr (strong_uncertain_tests G hG χ hχ hF0 hlaw).1

/-- 19.54.4; ORDER L62. P: Ω, mΩ, G and hG give the measurable sample space and the original completed Brownian ground. P: χ, hχ, hF0 and hlaw are the bounded received draw, its time-zero measurability and the printed two-point law.
The strict-majority first-V test includes no act as failure. The fixed menu is the
actual integrated extra-delivery utility verified in checking_return_utility; five cents uniquely maximizes it. No actual path, winner or probability is supplied. E/U: none. See L62.md. -/
theorem result_19_54_4_L62
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (G : EquationGround Ω (Coord 8)) (hG : CompletedEquationGround G)
    (χ : Ω → ℝ) (hχ : ∀ ω, χ ω ∈ Icc (0 : ℝ) (1 / 7))
    (hF0 : Measurable[G.filtration 0] χ) (hlaw : HasLaw χ uncertainLaw G.μ) :
    let E := checkingExperiment (3 / 2) G hG χ hχ hF0
    (∀ᵐ ω ∂G.μ, ∀ t i, E.supportRecord 10 false 0 ω = (t, Sum.inl i) →
      (∫ u in Ioo t (t + 10),
        ((((E.supportHistory ω).input u 6 - tiny) / tiny -
          ((E.supportHistory ω).input u 7 - tiny / 2) / tiny) / (10 * tiny))) =
        2 * checkingCode i - 3) ∧
    FourReads.maximizers ({3, 4} : Finset (Fin 8)) (fun i ↦ 2 * checkingCode i - 3) = {4} ∧
      FourReads.MajorityUtility E 10 4 :=
  ⟨checking_realized_utility (3 / 2) G hG χ hχ hF0,
    checking_utility_menu.2.2, (strong_uncertain_tests G hG χ hχ hF0 hlaw).2⟩

/-- 19.54.5; ORDER L62. P: Ω, mΩ, G and hG give the measurable sample space and the original completed Brownian ground.
The two-conclusion semantic test uses the independent total-and-gap arithmetic key,
with strict majority on the five-cent conclusion and a weak negative test on ten cents. No actual path, winner or probability is supplied. E/U: none. See L62.md. -/
theorem result_19_54_5_L62
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (G : EquationGround Ω (Coord 8)) (hG : CompletedEquationGround G) :
    let E := quietChecking G hG (21 / 20)
    ∀ i ∈ ({3, 4} : Finset (Fin 8)),
      (1 / 2 < E.ground.μ.real {ω | FourReads.awareness (E.supportHistory ω).x (12 / 100) 10 i}) ↔
        (∀ bat ball : ℝ, bat + ball = 11 / 10 → bat - ball = 1 →
          ball = if i = 4 then 1 / 20 else 1 / 10) := by
  let E := quietChecking G hG (21 / 20)
  exact (checking_semantic_test_iff E).mpr (weak_quiet_tests G hG).1

/-- 19.54.6; ORDER L62. P: Ω, mΩ, G and hG give the measurable sample space and the original completed Brownian ground.
The strict-majority first-V test includes no act as failure. The fixed menu is the
actual integrated extra-delivery utility verified in checking_return_utility; five cents uniquely maximizes it. No actual path, winner or probability is supplied. E/U: none. See L62.md. -/
theorem result_19_54_6_L62
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (G : EquationGround Ω (Coord 8)) (hG : CompletedEquationGround G) :
    let E := quietChecking G hG (21 / 20)
    (∀ᵐ ω ∂G.μ, ∀ t i, E.supportRecord 10 false 0 ω = (t, Sum.inl i) →
      (∫ u in Ioo t (t + 10),
        ((((E.supportHistory ω).input u 6 - tiny) / tiny -
          ((E.supportHistory ω).input u 7 - tiny / 2) / tiny) / (10 * tiny))) =
        2 * checkingCode i - 3) ∧
    FourReads.maximizers ({3, 4} : Finset (Fin 8)) (fun i ↦ 2 * checkingCode i - 3) = {4} ∧
      FourReads.MajorityUtility E 10 4 :=
  ⟨checking_realized_utility (21 / 20) G hG (fun _ ↦ 1 / 10) (by intro ω; norm_num) measurable_const,
    checking_utility_menu.2.2, (weak_quiet_tests G hG).2⟩

/-- 19.54.7; ORDER L62. P: Ω, mΩ, G and hG give the measurable sample space and the original completed Brownian ground. P: χ, hχ, hF0 and hlaw are the bounded received draw, its time-zero measurability and the printed two-point law.
The two-conclusion semantic test uses the independent total-and-gap arithmetic key,
with strict majority on the five-cent conclusion and a weak negative test on ten cents. No actual path, winner or probability is supplied. E/U: none. See L62.md. -/
theorem result_19_54_7_L62
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (G : EquationGround Ω (Coord 8)) (hG : CompletedEquationGround G)
    (χ : Ω → ℝ) (hχ : ∀ ω, χ ω ∈ Icc (0 : ℝ) (1 / 7))
    (hF0 : Measurable[G.filtration 0] χ) (hlaw : HasLaw χ uncertainLaw G.μ) :
    let E := checkingExperiment (21 / 20) G hG χ hχ hF0
    ¬ (∀ i ∈ ({3, 4} : Finset (Fin 8)),
      (1 / 2 < E.ground.μ.real {ω | FourReads.awareness (E.supportHistory ω).x (12 / 100) 10 i}) ↔
        (∀ bat ball : ℝ, bat + ball = 11 / 10 → bat - ball = 1 →
          ball = if i = 4 then 1 / 20 else 1 / 10)) := by
  let E := checkingExperiment (21 / 20) G hG χ hχ hF0
  dsimp only
  intro htest
  exact (weak_uncertain_failures G hG χ hχ hF0 hlaw).1 ((checking_semantic_test_iff E).mp htest)

/-- 19.54.8; ORDER L62. P: Ω, mΩ, G and hG give the measurable sample space and the original completed Brownian ground. P: χ, hχ, hF0 and hlaw are the bounded received draw, its time-zero measurability and the printed two-point law.
The strict-majority first-V test includes no act as failure. The fixed menu is the
actual integrated extra-delivery utility verified in checking_return_utility; five cents uniquely maximizes it. No actual path, winner or probability is supplied. E/U: none. See L62.md. -/
theorem result_19_54_8_L62
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (G : EquationGround Ω (Coord 8)) (hG : CompletedEquationGround G)
    (χ : Ω → ℝ) (hχ : ∀ ω, χ ω ∈ Icc (0 : ℝ) (1 / 7))
    (hF0 : Measurable[G.filtration 0] χ) (hlaw : HasLaw χ uncertainLaw G.μ) :
    let E := checkingExperiment (21 / 20) G hG χ hχ hF0
    (∀ᵐ ω ∂G.μ, ∀ t i, E.supportRecord 10 false 0 ω = (t, Sum.inl i) →
      (∫ u in Ioo t (t + 10),
        ((((E.supportHistory ω).input u 6 - tiny) / tiny -
          ((E.supportHistory ω).input u 7 - tiny / 2) / tiny) / (10 * tiny))) =
        2 * checkingCode i - 3) ∧
    FourReads.maximizers ({3, 4} : Finset (Fin 8)) (fun i ↦ 2 * checkingCode i - 3) = {4} ∧
      ¬ FourReads.MajorityUtility E 10 4 :=
  ⟨checking_realized_utility (21 / 20) G hG χ hχ hF0,
    checking_utility_menu.2.2, (weak_uncertain_failures G hG χ hχ hF0 hlaw).2⟩

/-- 19.55.1; ORDER L62. P: Ω, mΩ, G and hG are the measurable space and original completed Brownian ground.
First passage is through the trained signed forecast .3, on the full native bank.
The two time intervals are before and after time one respectively; initial and next acts use
the same continuous run. The paired certificate charges both Qs. Only the reference ratio is exact.
No path bound or outcome is supplied. E/U: none. See L62.md. -/
theorem result_19_55_1_L62
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (G : EquationGround Ω (Coord 5)) (hG : CompletedEquationGround G) :
    1 - fullFailure 5 ≤ G.μ.real {ω |
      learnerAcquired (learnerExperiment 1 (by norm_num) G hG) (1908 / 10000) (1911 / 10000) ω} :=
  fast_learner_acquires G hG

/-- 19.55.2; ORDER L62. P: Ω, mΩ, G and hG are the measurable space and original completed Brownian ground.
First passage is through the trained signed forecast .3, on the full native bank.
The two time intervals are before and after time one respectively; initial and next acts use
the same continuous run. The paired certificate charges both Qs. Only the reference ratio is exact.
No path bound or outcome is supplied. E/U: none. See L62.md. -/
theorem result_19_55_2_L62
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (G : EquationGround Ω (Coord 5)) (hG : CompletedEquationGround G) :
    1 - fullFailure 5 ≤ G.μ.real {ω |
      (learnerExperiment 1 (by norm_num) G hG).supportRecord 2 false 0 ω = (0, Sum.inl 1) ∧
      (learnerExperiment 1 (by norm_num) G hG).supportRecord 2 false 1 ω = (1, Sum.inl 1)} :=
  fast_learner_next_act G hG

/-- 19.55.3; ORDER L62. P: Ω, mΩ, G and hG are the measurable space and original completed Brownian ground.
First passage is through the trained signed forecast .3, on the full native bank.
The two time intervals are before and after time one respectively; initial and next acts use
the same continuous run. The paired certificate charges both Qs. Only the reference ratio is exact.
No path bound or outcome is supplied. E/U: none. See L62.md. -/
theorem result_19_55_3_L62
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (G : EquationGround Ω (Coord 5)) (hG : CompletedEquationGround G) :
    1 - fullFailure 5 ≤ G.μ.real {ω |
      learnerAcquired (learnerExperiment (1 / 10) (by norm_num) G hG)
        (1908 / 1000) (1911 / 1000) ω} ∧
    (1911 / 10000 : ℝ) < 1908 / 1000 ∧
    1 - 2 * fullFailure 5 ≤ G.μ.real {ω |
      learnerAcquired (learnerExperiment 1 (by norm_num) G hG)
        (1908 / 10000) (1911 / 10000) ω ∧
      learnerAcquired (learnerExperiment (1 / 10) (by norm_num) G hG)
        (1908 / 1000) (1911 / 1000) ω} :=
  ⟨slow_learner_acquires G hG, by norm_num, (learner_disjoint_intervals G hG).2.2⟩

/-- 19.55.4; ORDER L62. P: Ω, mΩ, G and hG are the measurable space and original completed Brownian ground.
First passage is through the trained signed forecast .3, on the full native bank.
The two time intervals are before and after time one respectively; initial and next acts use
the same continuous run. The paired certificate charges both Qs. Only the reference ratio is exact.
No path bound or outcome is supplied. E/U: none. See L62.md. -/
theorem result_19_55_4_L62
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (G : EquationGround Ω (Coord 5)) (hG : CompletedEquationGround G) :
    1 - fullFailure 5 ≤ G.μ.real {ω |
      (learnerExperiment (1 / 10) (by norm_num) G hG).supportRecord 2 false 0 ω = (0, Sum.inl 1) ∧
      (learnerExperiment (1 / 10) (by norm_num) G hG).supportRecord 2 false 1 ω = (1, Sum.inl 0)} :=
  slow_learner_next_act G hG

/-- 19.55.5; ORDER L62. No hypotheses: both reference value kinds, their separate rates and the criterion are fixed.
First passage is through the trained signed forecast .3, on the full native bank.
The two time intervals are before and after time one respectively; initial and next acts use
the same continuous run. The paired certificate charges both Qs. Only the reference ratio is exact.
No path bound or outcome is supplied. E/U: none. See L62.md. -/
theorem result_19_55_5_L62 :
    0 < criterionTime 1 ∧
    signedForecast 1 (criterionTime 1) = 3/10 ∧
    (∀ t ∈ Ico (0 : ℝ) (criterionTime 1), signedForecast 1 t < 3/10) ∧
    0 < criterionTime (1/10) ∧
    signedForecast (1/10) (criterionTime (1/10)) = 3/10 ∧
    (∀ t ∈ Ico (0 : ℝ) (criterionTime (1/10)), signedForecast (1/10) t < 3/10) ∧
    criterionTime 1 = criterionTime (1/10)/10 :=
  reference_criterion_pair

/-- 19.55.6; ORDER L62. P: Ω, mΩ, G and hG are the measurable space and original completed Brownian ground.
First passage is through the trained signed forecast .3, on the full native bank.
The two time intervals are before and after time one respectively; initial and next acts use
the same continuous run. The paired certificate charges both Qs. Only the reference ratio is exact.
No path bound or outcome is supplied. E/U: none. See L62.md. -/
theorem result_19_55_6_L62
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (G : EquationGround Ω (Coord 5)) (hG : CompletedEquationGround G) :
    Disjoint (Ioo (1908 / 10000 : ℝ) (1911 / 10000)) (Ioo (1908 / 1000) (1911 / 1000)) ∧
    2 * fullFailure 5 < 1 / 1000000 ∧
    1 - 2 * fullFailure 5 ≤ G.μ.real {ω |
      learnerAcquired (learnerExperiment 1 (by norm_num) G hG) (1908 / 10000) (1911 / 10000) ω ∧
      learnerAcquired (learnerExperiment (1 / 10) (by norm_num) G hG) (1908 / 1000) (1911 / 1000) ω} :=
  learner_disjoint_intervals G hG

/-- 19.56.1; ORDER L62. P: Ω, mΩ, G and hG are the measurable space and original completed Brownian ground.
The emitted first V answer is tested against the fixed 100-string corpus and the
independent length/count/adjacency constraint. Both feature deletions retain the original higher bar.
No path bound or outcome is supplied. E/U: none. See L62.md. -/
theorem result_19_56_1_L62
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (G : EquationGround Ω (Coord 10)) (hG : CompletedEquationGround G) :
    let E := designExperiment (4 / 25) (1 / 10) (1 / 10) (by norm_num) (by norm_num) G hG
    1 - fullFailure 10 ≤ G.μ.real {ω | ∃ i,
      FourReads.firstMark (fun k ↦ E.supportRecord 10 false k ω) = some i ∧
        designOriginal (emittedString i) ∧ designEffective (emittedString i)} ∧
    1 - fullFailure 10 ≤
      ∫ ω, designScore (FourReads.firstMark (fun k ↦ E.supportRecord 10 false k ω)) ∂G.μ :=
  design_original_effective G hG

/-- 19.56.2; ORDER L62. P: Ω, mΩ, G and hG are the measurable space and original completed Brownian ground.
The emitted first V answer is tested against the fixed 100-string corpus and the
independent length/count/adjacency constraint. Both feature deletions retain the original higher bar.
No path bound or outcome is supplied. E/U: none. See L62.md. -/
theorem result_19_56_2_L62
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (G : EquationGround Ω (Coord 10)) (hG : CompletedEquationGround G) :
    let E := designExperiment (1 / 10) (1 / 10) (1 / 10) (by norm_num) (by norm_num) G hG
    1 - fullFailure 10 ≤ G.μ.real {ω |
      FourReads.firstMark (fun k ↦ E.supportRecord 10 false k ω) = some 4 ∧
        emittedString 4 = familiarString ∧ designEffective (emittedString 4) ∧
          ¬ designOriginal (emittedString 4)} ∧
    (∫ ω, designScore (FourReads.firstMark (fun k ↦ E.supportRecord 10 false k ω)) ∂G.μ) ≤
      fullFailure 10 :=
  design_familiar_effective G hG

/-- 19.56.3; ORDER L62. P: Ω, mΩ, G and hG are the measurable space and original completed Brownian ground.
The emitted first V answer is tested against the fixed 100-string corpus and the
independent length/count/adjacency constraint. Both feature deletions retain the original higher bar.
No path bound or outcome is supplied. E/U: none. See L62.md. -/
theorem result_19_56_3_L62
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (G : EquationGround Ω (Coord 10)) (hG : CompletedEquationGround G) :
    (let E := designExperiment (4 / 25) 0 (1 / 10) (by norm_num) (by norm_num) G hG;
      1 - fullFailure 10 ≤ G.μ.real {ω | ∀ t ∈ Icc (0 : ℝ) 10,
        (E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) 6 <
          E.mind.reads.actionBar}) ∧
    (let E := designExperiment (4 / 25) (1 / 10) 0 (by norm_num) (by norm_num) G hG;
      1 - fullFailure 10 ≤ G.μ.real {ω | ∀ t ∈ Icc (0 : ℝ) 10,
        (E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) 6 <
          E.mind.reads.actionBar}) :=
  design_both_features_necessary G hG

/-- 19.57.1; ORDER L62. P: Ω, mΩ, G and hG are the measurable space and original completed Brownian ground. P: μ, hμ, hF0, hu give the bounded time-zero received draw and the stated uniform signal or blank law.
The response is the retained first V label by time four. Absent is port 1, present
port 2, in the printed output priority. Q includes all native innovations; false alarms are retained.
No path bound or outcome is supplied. E/U: none. See L62.md. -/
theorem result_19_57_1_L62
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (G : EquationGround Ω (Coord 6)) (hG : CompletedEquationGround G)
    (μ : Ω → ℝ) (hμ : ∀ ω, μ ω ∈ Icc (0 : ℝ) (11 / 100))
    (hF0 : Measurable[G.filtration 0] μ)
    (hu : pdf.IsUniform μ (Icc (9 / 100 : ℝ) (11 / 100)) G.μ) :
    1 - fullFailure 6 ≤ G.μ.real {ω |
      ((detectionExperiment 1 G hG μ hμ hF0).supportRecord 4 false 0 ω).2 = Sum.inl 2} :=
  sensitive_signal G hG μ hμ hF0 hu

/-- 19.57.2; ORDER L62. P: Ω, mΩ, G and hG are the measurable space and original completed Brownian ground. P: μ, hμ, hF0, hu give the bounded time-zero received draw and the stated uniform signal or blank law.
The response is the retained first V label by time four. Absent is port 1, present
port 2, in the printed output priority. Q includes all native innovations; false alarms are retained.
No path bound or outcome is supplied. E/U: none. See L62.md. -/
theorem result_19_57_2_L62
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (G : EquationGround Ω (Coord 6)) (hG : CompletedEquationGround G)
    (μ : Ω → ℝ) (hμ : ∀ ω, μ ω ∈ Icc (0 : ℝ) (11 / 100))
    (hF0 : Measurable[G.filtration 0] μ)
    (hu : pdf.IsUniform μ (Icc (0 : ℝ) (5 / 1000)) G.μ) :
    let E := detectionExperiment 1 G hG μ hμ hF0
    1 - fullFailure 6 ≤ G.μ.real {ω | (E.supportRecord 4 false 0 ω).2 = Sum.inl 1} ∧
      G.μ.real {ω | (E.supportRecord 4 false 0 ω).2 = Sum.inl 2} ≤ fullFailure 6 :=
  sensitive_blank_with_false_alarms G hG μ hμ hF0 hu

/-- 19.57.3; ORDER L62. P: Ω, mΩ, G and hG are the measurable space and original completed Brownian ground. P: μ, hμ, hF0, hu give the bounded time-zero received draw and the stated uniform signal or blank law.
The response is the retained first V label by time four. Absent is port 1, present
port 2, in the printed output priority. Q includes all native innovations; false alarms are retained.
No path bound or outcome is supplied. E/U: none. See L62.md. -/
theorem result_19_57_3_L62
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (G : EquationGround Ω (Coord 6)) (hG : CompletedEquationGround G)
    (μ : Ω → ℝ) (hμ : ∀ ω, μ ω ∈ Icc (0 : ℝ) (11 / 100))
    (hF0 : Measurable[G.filtration 0] μ)
    (hu : pdf.IsUniform μ (Icc (9 / 100 : ℝ) (11 / 100)) G.μ) :
    1 - fullFailure 6 ≤ G.μ.real {ω |
      ((detectionExperiment (1 / 5) G hG μ hμ hF0).supportRecord 4 false 0 ω).2 = Sum.inl 1} :=
  weak_signal G hG μ hμ hF0 hu

/-- 19.57.4; ORDER L62. P: Ω, mΩ, G and hG are the measurable space and original completed Brownian ground. P: μ, hμ, hF0, hu give the bounded time-zero received draw and the stated uniform signal or blank law.
The response is the retained first V label by time four. Absent is port 1, present
port 2, in the printed output priority. Q includes all native innovations; false alarms are retained.
No path bound or outcome is supplied. E/U: none. See L62.md. -/
theorem result_19_57_4_L62
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (G : EquationGround Ω (Coord 6)) (hG : CompletedEquationGround G)
    (μ : Ω → ℝ) (hμ : ∀ ω, μ ω ∈ Icc (0 : ℝ) (11 / 100))
    (hF0 : Measurable[G.filtration 0] μ)
    (hu : pdf.IsUniform μ (Icc (0 : ℝ) (5 / 1000)) G.μ) :
    let E := detectionExperiment (1 / 5) G hG μ hμ hF0
    1 - fullFailure 6 ≤ G.μ.real {ω | (E.supportRecord 4 false 0 ω).2 = Sum.inl 1} ∧
      G.μ.real {ω | (E.supportRecord 4 false 0 ω).2 = Sum.inl 2} ≤ fullFailure 6 :=
  weak_blank_with_false_alarms G hG μ hμ hF0 hu

end
end MindFormal
