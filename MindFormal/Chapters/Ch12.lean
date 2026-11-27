import MindFormal.Chapters.Ch12.LeadConfidence.Control
import MindFormal.Chapters.Ch12.LeadConfidence.ControlReadings
import MindFormal.Chapters.Ch12.LeadConfidence.LeadIdentity
import MindFormal.Chapters.Ch12.LeadConfidence.NativeCalibration
import MindFormal.Chapters.Ch12.LeadConfidence.NonemptyControl
import MindFormal.Chapters.Ch12.LeadConfidence.OwnFinite
import MindFormal.Chapters.Ch12.LeadConfidence.OwnPositive
import MindFormal.Chapters.Ch12.LeadConfidence.PairedOwn
import MindFormal.Chapters.Ch12.LeadConfidence.Stationary
import MindFormal.Chapters.Ch12.LeadConfidence.UniformBattery
import MindFormal.Example.LeadConfidence.FamilyNative
import MindFormal.Example.LeadConfidence.HeldDirections
import MindFormal.Example.LeadConfidence.HeldMixture
import MindFormal.Example.LeadConfidence.HeldProbability
import MindFormal.Example.LeadConfidence.HeldReport
import MindFormal.Example.LeadConfidence.HeldThreshold
import MindFormal.Example.LeadConfidence.LiveParts
import MindFormal.Example.LeadConfidence.Mixture
import MindFormal.Example.LeadConfidence.RestComparison
import MindFormal.Example.LeadConfidence.SmallAdvantage
import MindFormal.Example.LeadConfidence.World
import MindFormal.Tools.ScalarExit.Erfi
import MindFormal.Tools.ScalarExit.LogDerivatives
import MindFormal.Tools.ScalarExit.ScaleGenerator
import MindFormal.Tools.ScalarExit.TargetDerivatives
import MindFormal.Tools.ScalarExit.Threshold
import MindFormal.Chapters.Ch12.FeeReversal
import MindFormal.Chapters.Ch12.FeeNative
import MindFormal.Chapters.Ch12.NumericalMedian
import MindFormal.Chapters.Ch12.DisconnectedRoutes
import MindFormal.Chapters.Ch12.PendingNumerical
import MindFormal.Chapters.Ch12.VectorValueRoutes
import MindFormal.Chapters.Ch12.PlanningHistory
import MindFormal.Chapters.Ch12.PreparationControls
import MindFormal.Chapters.Ch12.ReachableReportPopulation
import MindFormal.Chapters.Ch12.ReachableReportTransfer
import MindFormal.Chapters.Ch07.CoupledRecall
import MindFormal.Chapters.Ch11.Identities
import MindFormal.Chapters.Ch12.Calibration
import MindFormal.Chapters.Ch12.Contrasts
import MindFormal.Chapters.Ch12.Directions
import MindFormal.Chapters.Ch12.Information
import MindFormal.Chapters.Ch12.Inhabited
import MindFormal.Chapters.Ch12.Judgment
import MindFormal.Chapters.Ch12.Nonclosure
import MindFormal.Chapters.Ch12.Stationary
import MindFormal.Chapters.Ch12.Writers
import MindFormal.Equations.SupportRead
import MindFormal.Run.OwnBox
import MindFormal.Run.SupportHistory
import MindTag
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Chapter 12: L31 statements and readings. Existing proofs are applied unchanged.
New clause tags await an independent reader; entry-only tags state their narrower scope. -/
namespace MindFormal
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal BigOperators
universe u_1 u_2 u_3 u_4 u_5 u_6 u_7 u_8

/-- 15.9; ORDER L31. E is an admitted own-noise experiment; omega,t,ht,i,j select a nonnegative time
and relation. The exact increment integrates the complete rank-one Equation II row and adds its
actual own innovation. Gain, competition, both writers, returned input and every incoming
relation remain live. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`,
`_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`, `t`, `ht`, `i`, `j`. Existing proof:
Judgment.row_accounting_own. -/
@[clause "15.9" 2]
theorem result_15_9_relation_accounting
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

/-- 15.9; ORDER L31. E,omega,t,ht,i,b,a select the actual run, a nonnegative time, content, value
kind and horizon. The exact vector increment retains each kind's rate, all forecast/residual
contributors and its own innovation; the accompanying presence identity is the full D4 chain
expression. No scalar value closure or path derivative of Brownian motion is used. Named
parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`,
`_inst_3`, `E`, `ω`, `t`, `ht`, `i`, `b`, `a`. Existing proof: Judgment.value_accounting_own. -/
@[clause "15.9" 3 4]
theorem result_15_9_value_presence_accounting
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

/-- 15.9; ORDER L31. E,omega,t give one actual own-noise state; the finite catalogue and label,pi
declare the event instrument. chi,hChi fix a positive linear unit. Probability is equivalent to
exhaustive activity sum chi, and calibration is equivalent to every activity chi*pi. Distinct
exhaustive physical events are the declared interpretation, not inferred from content names.
Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`,
`_inst_3`, `A`, `_inst_4`, `E`, `ω`, `t`, `χ`, `hχ`, `label`, `π`. Existing proof:
Judgment.calibration_own_floor_corner. -/
@[clause "15.9" 6 7]
theorem result_15_9_probability_calibration
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] {A : Type u_5}
      [_inst_4 : Fintype A] (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (t χ : ℝ) (hχ : OfNat.ofNat 0 < χ)
      (label : A → Fin N) (π : A → ℝ) :
    ((MindFormal.FiniteDecision.Probability fun (a : A) => (E.supportHistory ω).x t (label a) / χ) ↔
          ∑ a : A, (E.supportHistory ω).x t (label a) = χ) ∧
        ((∀ (a : A), (E.supportHistory ω).x t (label a) / χ = π a) ↔
          ∀ (a : A), (E.supportHistory ω).x t (label a) = χ * π a) :=
  @MindFormal.Judgment.calibration_own_floor_corner Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 A _inst_4 E ω t χ hχ label π

/-- 15.9; ORDER L31. E,omega,t fix the actual state, chi,hChi its positive fixed unit, S the finite
member set and name the separate event content. Equality of the named read and the external
member sum is exactly the displayed activity equality, without acquiring a union name by
assumption. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`,
`_inst_2`, `_inst_3`, `E`, `ω`, `t`, `χ`, `hχ`, `S`, `name`. Existing proof:
Judgment.named_union_iff. -/
@[clause "15.9" 8]
theorem result_15_9_named_union
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (t χ : ℝ) (hχ : OfNat.ofNat 0 < χ) (S : Finset (Fin N))
      (name : Fin N) :
    (E.supportHistory ω).x t name / χ = ∑ i ∈ S, (E.supportHistory ω).x t i / χ ↔
        (E.supportHistory ω).x t name = ∑ i ∈ S, (E.supportHistory ω).x t i :=
  @MindFormal.Judgment.named_union_iff Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω t χ hχ S name

/-- 15.9; ORDER L31. chi,hChi fix the positive unit and p,hp a nonnegative event probability;
sigma,g,Z,i are the full settled target data. The exact iff includes both the
positive-probability equality and the zero-probability inactive inequality. This is the named
settled comparison, not stationarity or a held noisy run. Named parameters and hypotheses: `C`,
`_inst`, `χ`, `p`, `σ`, `g`, `hχ`, `hp`, `J`, `i`. Existing proof:
SupportRead.settled_calibration_iff. -/
@[clause "15.9" 9]
theorem result_15_9_settled_calibration
    {C : Type u_1} [_inst : Fintype C] {χ p σ g : ℝ}
      (hχ : OfNat.ofNat 0 < χ) (hp : OfNat.ofNat 0 ≤ p) (J : C → ℝ) (i : C) :
    MindFormal.normalizedTarget σ g J i / χ = p ↔
        if p = OfNat.ofNat 0 then J i / MindFormal.pool σ J ≤ g else J i / MindFormal.pool σ J = g + χ * p :=
  @MindFormal.SupportRead.settled_calibration_iff C _inst χ p σ g hχ hp J i

/-- 15.9; ORDER L31. The finite probability array pi is normalized (hPi) and strictly positive
(hPiPos); chi,hChi fix a positive unit, L,hL the positive complete unreported load, and Z,hZ
nonnegative supports. The settled target calibration iff gives the exact full capacity
inequality and every required support. It applies to the binary catalogue and to m alternatives,
and assumes no acquisition. Named parameters and hypotheses: `A`, `_inst`, `χ`, `g`, `L`, `hχ`,
`hL`, `π`, `Z`, `hπ`, `hπpos`, `hZ`. Existing proof: Judgment.positive_support_iff. -/
@[clause "15.9" 10 11]
theorem result_15_9_positive_support
    {A : Type u_1} [_inst : Fintype A] {χ g L : ℝ} (hχ : OfNat.ofNat 0 < χ)
      (hL : OfNat.ofNat 0 < L) (π Z : A → ℝ) (hπ : ∑ i : A, π i = OfNat.ofNat 1) (hπpos : ∀ (i : A), OfNat.ofNat 0 < π i)
      (hZ : ∀ (i : A), OfNat.ofNat 0 ≤ Z i) :
    (∀ (i : A), MindFormal.normalizedTarget L g Z i / χ = π i) ↔
        χ + (Fintype.card A).cast * g < OfNat.ofNat 1 ∧
          ∀ (i : A), Z i = L / (OfNat.ofNat 1 - (Fintype.card A).cast * g - χ) * (g + χ * π i) :=
  @MindFormal.Judgment.positive_support_iff A _inst χ g L hχ hL π Z hπ hπpos hZ

/-- 15.9; ORDER L31. x,pi,e are finite read, declared probability and error arrays; hPi normalizes
pi and he bounds each coordinate discrepancy. Exhaustive mass error is at most the sum of
coordinate allowances. This is a deterministic error-box implication, not independent-noise
addition. Named parameters and hypotheses: `A`, `_inst`, `x`, `π`, `e`, `hπ`, `he`. Existing
proof: Judgment.exhaustive_error. -/
@[clause "15.9" 12]
theorem result_15_9_precision_bound
    {A : Type u_1} [_inst : Fintype A] (x π e : A → ℝ)
      (hπ : ∑ i : A, π i = OfNat.ofNat 1) (he : ∀ (i : A), |x i - π i| ≤ e i) :
    |∑ i : A, x i - OfNat.ofNat 1| ≤ ∑ i : A, e i :=
  @MindFormal.Judgment.exhaustive_error A _inst x π e hπ he

/-- 15.9; ORDER L31. pi,e are finite arrays; hPi normalizes pi and he makes all allowances
nonnegative. The aligned read pi+e attains every coordinate allowance and their exhaustive sum
exactly. This proves sharpness of the error box, not stochastic attainability by every native
mind. Named parameters and hypotheses: `A`, `_inst`, `π`, `e`, `hπ`, `he`. Existing proof:
Judgment.exhaustive_error_attained. -/
@[clause "15.9" 13]
theorem result_15_9_precision_sharp
    {A : Type u_1} [_inst : Fintype A] (π e : A → ℝ)
      (hπ : ∑ i : A, π i = OfNat.ofNat 1) (he : ∀ (i : A), OfNat.ofNat 0 ≤ e i) :
    (∀ (i : A), |π i + e i - π i| = e i) ∧ |∑ i : A, (π i + e i) - OfNat.ofNat 1| = ∑ i : A, e i :=
  @MindFormal.Judgment.exhaustive_error_attained A _inst π e hπ he

/-- 15.9; ORDER L31. E,F are the same complete physical presented experiment (samePhysical),
including responsive world and innovations; t,i,chi declare its actual activity instrument.
Opposite posterior annotations 1 and 0 with tolerance epsilon<1/2 (hEpsilon) have total success
chance at most one, so one is at most one half. No world reveals the hidden annotation. The
separately constructed fair-bit training families remain unbuilt; the claim here is the general
information obstruction on one physical presentation. Named parameters and hypotheses: `Ω`,
`_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `F`, `samePhysical`,
`t`, `i`, `χ`, `ε`, `hε`. Existing proof: Judgment.bayes_information_own. -/
@[clause "15.9" 14]
theorem result_15_9_joint_information
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E F : MindFormal.StateExperiment Ω N n T Λ J) (samePhysical : E = F) (t : NNReal) (i : Fin N) (χ ε : ℝ)
      (hε : ε < OfNat.ofNat 1 / OfNat.ofNat 2) :
    E.ground.μ.real {ω : Ω | |(E.supportHistory ω).x t.toReal i / χ - OfNat.ofNat 1| ≤ ε} +
            F.ground.μ.real {ω : Ω | |(F.supportHistory ω).x t.toReal i / χ| ≤ ε} ≤
          OfNat.ofNat 1 ∧
        (E.ground.μ.real {ω : Ω | |(E.supportHistory ω).x t.toReal i / χ - OfNat.ofNat 1| ≤ ε} ≤
            OfNat.ofNat 1 / OfNat.ofNat 2 ∨
          F.ground.μ.real {ω : Ω | |(F.supportHistory ω).x t.toReal i / χ| ≤ ε} ≤ OfNat.ofNat 1 / OfNat.ofNat 2) :=
  @MindFormal.Judgment.bayes_information_own Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E F samePhysical t i χ ε hε

/-- 15.9; ORDER L31. Z,P,dZ,dP,chi,g,p,pPrime are the active settled comparison data. hP and hChi
exclude zero later pool/unit and hcal supplies the entering calibration. The exact
posterior-read discrepancy and iff require precisely the displayed signed support/pool write.
The posterior is declared from the stream; the theorem does not install likelihood
multiplication in II. Named parameters and hypotheses: `P`, `P'`, `χ`, `g`, `π`, `π'`, `J`,
`J'`, `hP'`, `hχ`, `hcal`. Existing proof: SupportRead.posterior_write_iff. -/
@[clause "15.9" 15]
theorem result_15_9_bayes_response
    {P P' χ g π π' J J' : ℝ} (hP' : P' ≠ OfNat.ofNat 0)
      (hχ : χ ≠ OfNat.ofNat 0) (hcal : J = P * (g + χ * π)) :
    (J' / P' - g) / χ = π' ↔ J' - J = (g + χ * π) * (P' - P) + χ * P' * (π' - π) :=
  @MindFormal.SupportRead.posterior_write_iff P P' χ g π π' J J' hP' hχ hcal

/-- 15.9; ORDER L31. E is any admitted own-noise experiment and omega,t evaluate its complete state.
All four continuous drift blocks vanish exactly under the full target, settled-trace,
structural-bracket and present-vector-response conditions. This is instantaneous balance;
existence, uniqueness and attraction of a stationary distribution are not asserted. Named
parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`,
`_inst_3`, `E`, `ω`, `t`. Existing proof: Judgment.pointwise_balance_own. -/
@[clause "15.9" 16]
theorem result_15_9_point_balance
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

/-- 15.9; ORDER L31. d,u,q,s,i are complete coefficient/state data; hBeta0,hBeta1 give admitted
binding in (0,1), hx selects positive receiver activity and hL the nonnegative physical presence
load. The full row balances iff it has the unique displayed form; gain cancels only at the
pointwise balance. Named parameters and hypotheses: `N`, `n`, `T`, `Λ`, `d`, `u`, `q`, `s`, `i`,
`hβ0`, `hβ1`, `hx`, `hL`. Existing proof: active_row_balance. -/
@[clause "15.9" 17]
theorem result_15_9_active_balance
    {N n : ℕ} {T : Type u_1} {Λ : Type u_2} (d : MindFormal.MindDriftData (Fin N) n T Λ)
      (u q : Fin N → ℝ) (s : MindFormal.MindState (Fin N) n T Λ) (i : Fin N) (hβ0 : OfNat.ofNat 0 < d.β)
      (hβ1 : d.β < OfNat.ofNat 1) (hx : OfNat.ofNat 0 < MindFormal.mindActivity s i)
      (hL : OfNat.ofNat 0 ≤ MindFormal.presenceLoad d s) :
    (∀ (j : Fin N), MindFormal.structuralBracket d u q s i j = OfNat.ofNat 0) ↔
        ∀ (j : Fin N),
          MindFormal.mindRelation s i j =
            ((OfNat.ofNat 1 - d.β) * d.drive (u i) (q i) (MindFormal.mindValue s i) + d.β * MindFormal.mindActivity s i) /
                (d.β * MindFormal.mindActivity s i + (OfNat.ofNat 1 - d.β) * MindFormal.presenceLoad d s) *
              d.presence (MindFormal.mindTrace s j) :=
  @MindFormal.active_row_balance N n T Λ d u q s i hβ0 hβ1 hx hL

/-- 15.9; ORDER L31. d,u,q,s,i are full coefficient/state data. hBeta1 gives the admitted upper
binding bound and hx the inactive receiver. Zero of its whole structural row is equivalent to
all presences zero or exact prediction of its drive; no division by zero activity is used. Named
parameters and hypotheses: `N`, `n`, `T`, `Λ`, `d`, `u`, `q`, `s`, `i`, `hβ1`, `hx`. Existing
proof: inactive_row_balance. -/
@[clause "15.9" 18]
theorem result_15_9_inactive_balance
    {N n : ℕ} {T : Type u_1} {Λ : Type u_2}
      (d : MindFormal.MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ) (s : MindFormal.MindState (Fin N) n T Λ) (i : Fin N)
      (hβ1 : d.β < OfNat.ofNat 1) (hx : MindFormal.mindActivity s i = OfNat.ofNat 0) :
    (∀ (j : Fin N), MindFormal.structuralBracket d u q s i j = OfNat.ofNat 0) ↔
        (∀ (j : Fin N), d.presence (MindFormal.mindTrace s j) = OfNat.ofNat 0) ∨
          ∑ l : Fin N, MindFormal.mindRelation s i l * MindFormal.mindActivity s l =
            d.drive (u i) (q i) (MindFormal.mindValue s i) :=
  @MindFormal.inactive_row_balance N n T Λ d u q s i hβ1 hx

/-- 15.9; ORDER L31. I,A are the admitted instance; u,q,s its full state data. htrace settles
traces, hp supplies one positive presence and hzero gives the actual response's zero set {0}.
The complete value balance is equivalent to the stored forecast equaling horizon times current
delivery element by element. These named conditions are exactly the entry's reduction, not
generic monotonicity. Named parameters and hypotheses: `N`, `n`, `T`, `Λ`, `_inst`, `J`,
`_inst_1`, `_inst_2`, `I`, `A`, `u`, `q`, `s`, `hr`, `hp`, `hk`. Existing proof:
Page.value_balance_iff. -/
@[clause "15.9" 19]
theorem result_15_9_forecast_balance
    {N n : ℕ} {T : Type u_1} {Λ : Type u_2} [_inst : Fintype Λ] {J : Type u_3}
      [_inst_1 : Fintype T] [_inst_2 : Fintype J] {I : MindFormal.EquationInstance N n T Λ J}
      (A : MindFormal.InstanceAdmission I) (u q : Fin N → ℝ) (s : MindFormal.MindState (Fin N) n T Λ)
      (hr : ∀ (i : Fin N) (l : Λ), MindFormal.mindTrace s i l = MindFormal.mindActivity s i)
      (hp : ∃ (i : Fin N), OfNat.ofNat 0 < I.presence (MindFormal.mindTrace s i))
      (hk : ∀ (v : Fin n → ℝ), I.response v = OfNat.ofNat 0 ↔ v = OfNat.ofNat 0) :
    (∀ (i : Fin N) (b : Fin n) (a : T),
          MindFormal.assembledDrift I.drift u q s (Sum.inr (Sum.inr (Sum.inl (i, b, a)))) = OfNat.ofNat 0) ↔
        ∀ (a : T) (b : Fin n),
          ∑ j : Fin N, I.presence (MindFormal.mindTrace s j) * MindFormal.mindValue s j b a = I.τ a * I.drift.reward u b :=
  @MindFormal.Page.value_balance_iff N n T Λ _inst J _inst_1 _inst_2 I A u q s hr hp hk

/-- 15.9; ORDER L31. E,omega,t,i,j give the actual own-run writer coordinate. Admission supplies
strictly positive actual gain, so the signs positive, negative and zero agree with the complete
bracket. A larger gain multiplies a signed write; this statement does not give an unsigned
future judgment direction. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`,
`J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`, `t`, `i`, `j`. Existing proof:
Judgment.writer_sign_own. -/
@[clause "15.9" 24]
theorem result_15_9_writer_direction
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ) (i j : Fin N) :
    have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
      have B : ℝ := MindFormal.structuralBracket E.mind.drift (G.input t) (G.pulse t) (DFunLike.coe G.state t) i j;
      have D : ℝ :=
        MindFormal.assembledDrift E.mind.drift (G.input t) (G.pulse t) (DFunLike.coe G.state t) (Sum.inl (i, j));
      (OfNat.ofNat 0 < D ↔ OfNat.ofNat 0 < B) ∧
        (D < OfNat.ofNat 0 ↔ B < OfNat.ofNat 0) ∧ (D = OfNat.ofNat 0 ↔ B = OfNat.ofNat 0) :=
  @MindFormal.Judgment.writer_sign_own Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω t i j

/-- 15.9; ORDER L31. Z,P and their derivatives z,p at t are deterministic comparison curves. hZ,hP
are the entry's differentiability holds and hp excludes zero denominator. The exact quotient
derivative retains simultaneous numerator and pool changes; it does not differentiate a noisy
sample path. Named parameters and hypotheses: `Z`, `P`, `z`, `p`, `t`, `hZ`, `hP`, `hp`.
Existing proof: Judgment.share_derivative. -/
@[clause "15.9" 25]
theorem result_15_9_share_derivative
    {Z P : ℝ → ℝ} {z p t : ℝ} (hZ : HasDerivAt Z z t) (hP : HasDerivAt P p t)
      (hp : P t ≠ OfNat.ofNat 0) :
    HasDerivAt (fun (s : ℝ) => Z s / P s) ((P t * z - Z t * p) / P t ^ OfNat.ofNat 2) t :=
  @MindFormal.Judgment.share_derivative Z P z p t hZ hP hp

/-- 15.9; ORDER L31. d,u,q,uPrime,qPrime,s,i are complete coefficient data at a common continuous
state and an input/focus switch. The exact raw-input jump is the full vector-sensitive drive
difference. No input-return direction is imposed. Named parameters and hypotheses: `N`, `n`,
`T`, `Λ`, `d`, `u`, `q`, `u'`, `q'`, `s`, `i`. Existing proof: Judgment.raw_switch. -/
@[clause "15.9" 26]
theorem result_15_9_input_switch
    {N n : ℕ} {T : Type u_1} {Λ : Type u_2} (d : MindFormal.MindDriftData (Fin N) n T Λ)
      (u q u' q' : Fin N → ℝ) (s : MindFormal.MindState (Fin N) n T Λ) (i : Fin N) :
    MindFormal.rawInput (fun (j : Fin N) => d.drive (u' j) (q' j) (MindFormal.mindValue s j))
            (fun (j : Fin N) => d.residue (MindFormal.mindTrace s j)) (MindFormal.mindRelation s)
            (MindFormal.mindActivity s) i -
          MindFormal.rawInput (fun (j : Fin N) => d.drive (u j) (q j) (MindFormal.mindValue s j))
            (fun (j : Fin N) => d.residue (MindFormal.mindTrace s j)) (MindFormal.mindRelation s)
            (MindFormal.mindActivity s) i =
        d.drive (u' i) (q' i) (MindFormal.mindValue s i) - d.drive (u i) (q i) (MindFormal.mindValue s i) :=
  @MindFormal.Judgment.raw_switch N n T Λ d u q u' q' s i

/-- 15.9; ORDER L31. z,w,P,g are full-support comparison data; hP is the positive common pool and
hz,hw the two positive branches. The conjunction-minus-constituent target contrast equals the
support difference divided by that pool and is positive exactly when its support is larger. No
semantic inclusion or acquired representation is inferred. Named parameters and hypotheses: `z`,
`w`, `P`, `g`, `hP`, `hz`, `hw`. Existing proof: Judgment.conjunction_positive. -/
@[clause "15.9" 29]
theorem result_15_9_conjunction_positive
    {z w P g : ℝ} (hP : OfNat.ofNat 0 < P) (hz : g ≤ z / P) (hw : g ≤ w / P) :
    Max.max (z / P - g) (OfNat.ofNat 0) - Max.max (w / P - g) (OfNat.ofNat 0) = (z - w) / P ∧
        (OfNat.ofNat 0 < Max.max (z / P - g) (OfNat.ofNat 0) - Max.max (w / P - g) (OfNat.ofNat 0) ↔ w < z) :=
  @MindFormal.Judgment.conjunction_positive z w P g hP hz hw

/-- 15.9; ORDER L31. z,w,P,g are full-support comparison data, hP gives positive pool and hw the
silent constituent. The conjunction target contrast is positive exactly when z exceeds gP,
retaining the complete threshold and pool. Named parameters and hypotheses: `z`, `w`, `P`, `g`,
`hP`, `hw`. Existing proof: Judgment.conjunction_silent. -/
@[clause "15.9" 30]
theorem result_15_9_conjunction_silent
    {z w P g : ℝ} (hP : OfNat.ofNat 0 < P) (hw : w / P ≤ g) :
    OfNat.ofNat 0 < Max.max (z / P - g) (OfNat.ofNat 0) - Max.max (w / P - g) (OfNat.ofNat 0) ↔ g * P < z :=
  @MindFormal.Judgment.conjunction_silent z w P g hP hw

/-- 15.9; ORDER L31. z,P are each question's finite support/pool arrays and zd,Pd,g the packed arm
and cutoff. hz,hd state the positive branches. The sum-minus-packed target identity retains each
separate denominator and exactly the extra (m-1)g charge; separate elicitation is not replaced
by one common pool. Named parameters and hypotheses: `A`, `_inst`, `z`, `P`, `zd`, `Pd`, `g`,
`hz`, `hd`. Existing proof: Judgment.packing_positive. -/
@[clause "15.9" 31]
theorem result_15_9_packing
    {A : Type u_1} [_inst : Fintype A] (z P : A → ℝ) (zd Pd g : ℝ)
      (hz : ∀ (a : A), g ≤ z a / P a) (hd : g ≤ zd / Pd) :
    ∑ a : A, Max.max (z a / P a - g) (OfNat.ofNat 0) - Max.max (zd / Pd - g) (OfNat.ofNat 0) =
        ∑ a : A, z a / P a - zd / Pd - ((Fintype.card A).cast - OfNat.ofNat 1) * g :=
  @MindFormal.Judgment.packing_positive A _inst z P zd Pd g hz hd

/-- 15.9; ORDER L31. z,zd,P,g give split components, packed support and a common pool. hz,hd retain
positive branches and hs fixes their total support. The split summed target loses exactly
(m-1)g. This is the held algebraic instrument, not a universal verbal-unpacking effect. Named
parameters and hypotheses: `A`, `_inst`, `z`, `zd`, `P`, `g`, `hz`, `hd`, `hs`. Existing proof:
Judgment.splitting_price. -/
@[clause "15.9" 32]
theorem result_15_9_splitting
    {A : Type u_1} [_inst : Fintype A] (z : A → ℝ) (zd P g : ℝ)
      (hz : ∀ (a : A), g ≤ z a / P) (hd : g ≤ zd / P) (hs : ∑ a : A, z a = zd) :
    ∑ a : A, Max.max (z a / P - g) (OfNat.ofNat 0) - Max.max (zd / P - g) (OfNat.ofNat 0) =
        -((Fintype.card A).cast - OfNat.ofNat 1) * g :=
  @MindFormal.Judgment.splitting_price A _inst z zd P g hz hd hs

/-- 15.9; ORDER L31. Z,P,dZ,dP are complete endpoint support/pool changes; hP,hPPrime make both
pools positive. The support share increases iff P*dZ exceeds Z*dP. Applying this on the entry's
positive branches is its availability sign criterion, without holding the denominator fixed.
Named parameters and hypotheses: `Z`, `P`, `dZ`, `dP`, `hP`, `hP'`. Existing proof:
Judgment.share_increase_iff. -/
@[clause "15.9" 33]
theorem result_15_9_availability
    {Z P dZ dP : ℝ} (hP : OfNat.ofNat 0 < P) (hP' : OfNat.ofNat 0 < P + dP) :
    Z / P < (Z + dZ) / (P + dP) ↔ Z * dP < P * dZ :=
  @MindFormal.Judgment.share_increase_iff Z P dZ dP hP hP'

/-- 15.9; ORDER L31. E,H,B are the original own-noise experiment, horizon and full coefficient
certificate; hH contains H. Every OwnBox field is the primitive initial/input envelope or the
entry's all-state/all-binary-focus coefficient, trace, loading, stream mass and strict closure
hold listed in L12. A common measurable event closes the actual box and all innovation
allowances with the full failure sum. Survival, native event silence and independent errors are
not assumptions. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`,
`_inst_1`, `_inst_2`, `_inst_3`, `E`, `H`, `B`, `hH`. Existing proof: OwnBox.event. 
S286: narrower than the clause. NOT CONFIRMED, narrower. the J12 own-run box event is derived, but OwnBox.world_mem requires every chronological history. The book's §7 envelope covers every reachable action history (12-judgment.md:554); no reduction from that certificate is stated. Retain the valid restricted theorem with an entry-only tag. Missing is the conclusion under the book clause's own stated holds; this is proof work, not missing general noise.
-/
@[clause "15.9"]
theorem result_15_9_box_event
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

/-- 15.9; ORDER L31. B,C are the original full coefficient box and independently computed piecewise
load reference. hH contains the horizon; chi,hChi fix the positive activity unit. On one
measurable event of mass at least one minus the complete box bill, every actual activity read
stays within the explicit computed error for all horizon times. The ordinary floor is standing
scope, not a constant-noise corner or a mean-path assertion. Named parameters and hypotheses:
`Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `H`, `B`, `C`,
`hH`, `χ`, `hχ`. Existing proof: Judgment.read_enclosure_own_floor_corner. 
S286: narrower than the clause. NOT CONFIRMED, narrower. the J13 enclosure is proved for OwnBox/LoadComparison; both world_mem fields impose the stronger all-chronological-history envelope. The sharper 2b instead of 4b bound is valid and is not the refusal. Retain the valid restricted theorem with an entry-only tag. Missing is the conclusion under the book clause's own stated holds; this is proof work, not missing general noise.
-/
@[clause "15.9"]
theorem result_15_9_read_enclosure
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ}
      {T : Type u_2} {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      {E : MindFormal.StateExperiment Ω N n T Λ J} {H : NNReal} (B : MindFormal.OwnBox E H)
      (C : MindFormal.LoadComparison B) (hH : H ≤ E.horizon) (χ : ℝ) (hχ : OfNat.ofNat 0 < χ) :
    ∃ (good : Set Ω),
        MeasurableSet good ∧
          good ⊆ B.stream ∧
            OfNat.ofNat 1 - B.errorProbability ≤ E.ground.μ.real good ∧
              ∀ ω ∈ good,
                ∀ t ∈ Set.Icc (OfNat.ofNat 0) H.toReal,
                  ∀ (i : Fin N), |(E.supportHistory ω).x t i / χ - C.reference i t / χ| ≤ C.activityError i t / χ :=
  @MindFormal.Judgment.read_enclosure_own_floor_corner Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E H B C hH χ hχ

/-- 15.9; ORDER L31. The finite labels,times,weights and chi specify one same-run signed read; htime
contains all reads and hChi fixes positive units. E,H,B,C,hH are the original complete
computed-reference certificate and horizon. One common measurable event gives the full contrast
error and both strict-sign implications. Margins concern the computed reference, not a supplied
actual path enclosure. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`,
`_inst_1`, `_inst_2`, `_inst_3`, `A`, `_inst_4`, `E`, `H`, `B`, `C`, `hH`, `χ`, `hχ`, `label`,
`time`, `γ`, `htime`. Existing proof: Judgment.contrast_own_floor. 
S286: narrower than the clause. NOT CONFIRMED, narrower. signed finite contrasts and their error sum are derived on the same stricter OwnBox/LoadComparison certificate; the reachable-history case in J13–J14 remains unstated. Retain the valid restricted theorem with an entry-only tag. Missing is the conclusion under the book clause's own stated holds; this is proof work, not missing general noise.
-/
@[clause "15.9"]
theorem result_15_9_contrast_margin
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] {A : Type u_5}
      [_inst_4 : Fintype A] {E : MindFormal.StateExperiment Ω N n T Λ J} {H : NNReal} (B : MindFormal.OwnBox E H)
      (C : MindFormal.LoadComparison B) (hH : H ≤ E.horizon) (χ : ℝ) (hχ : OfNat.ofNat 0 < χ) (label : A → Fin N)
      (time γ : A → ℝ) (htime : ∀ (a : A), time a ∈ Set.Icc (OfNat.ofNat 0) H.toReal) :
    have ref : ℝ := ∑ a : A, γ a * (C.reference (label a) (time a) / χ);
      have bill : ℝ := ∑ a : A, |γ a| * (C.activityError (label a) (time a) / χ);
      ∃ (good : Set Ω),
        MeasurableSet good ∧
          OfNat.ofNat 1 - B.errorProbability ≤ E.ground.μ.real good ∧
            ∀ ω ∈ good,
              |∑ a : A, γ a * ((E.supportHistory ω).x (time a) (label a) / χ) - ref| ≤ bill ∧
                (bill < |ref| →
                  (OfNat.ofNat 0 < ∑ a : A, γ a * ((E.supportHistory ω).x (time a) (label a) / χ) ↔ OfNat.ofNat 0 < ref) ∧
                    (∑ a : A, γ a * ((E.supportHistory ω).x (time a) (label a) / χ) < OfNat.ofNat 0 ↔ ref < OfNat.ofNat 0)) :=
  @MindFormal.Judgment.contrast_own_floor Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 A _inst_4 E H B C hH χ hχ label time γ htime

/-- 15.9; ORDER L31. B,C,hH specify the full computed own-noise certificate; chi,hChi the positive
fixed unit and pi,epsilon the declared calibration vector and tolerance. Both the sufficient
accuracy and sufficient inaccuracy margins hold at every horizon time on the same measurable
event and full error bill. Thin margins are left undecided. Named parameters and hypotheses:
`Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `H`, `B`, `C`,
`hH`, `χ`, `hχ`, `π`, `ε`. Existing proof: Judgment.calibration_margin_own_floor. 
S286: narrower than the clause. First assertion of former 15.9.37: sufficient accuracy only; the sufficient inaccuracy implication is 15.9.59. The existing calibration_margin theorem proves both implications for its B/C certificate, but is NOT CONFIRMED at this clause's book scope because OwnBox/LoadComparison require every chronological history instead of the entry's reachable-history envelope. Keep the theorem entry-only until the scoped implication is proved.
-/
@[clause "15.9"]
theorem result_15_9_calibration_margin
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      {E : MindFormal.StateExperiment Ω N n T Λ J} {H : NNReal} (B : MindFormal.OwnBox E H)
      (C : MindFormal.LoadComparison B) (hH : H ≤ E.horizon) (χ : ℝ) (hχ : OfNat.ofNat 0 < χ) (π : Fin N → ℝ) (ε : ℝ) :
    ∃ (good : Set Ω),
        MeasurableSet good ∧
          OfNat.ofNat 1 - B.errorProbability ≤ E.ground.μ.real good ∧
            ∀ ω ∈ good,
              ∀ t ∈ Set.Icc (OfNat.ofNat 0) H.toReal,
                ∀ (i : Fin N),
                  (|C.reference i t / χ - π i| + C.activityError i t / χ ≤ ε → |(E.supportHistory ω).x t i / χ - π i| ≤ ε) ∧
                    (ε < |C.reference i t / χ - π i| - C.activityError i t / χ → ε < |(E.supportHistory ω).x t i / χ - π i|) :=
  @MindFormal.Judgment.calibration_margin_own_floor Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E H B C hH χ hχ π ε

/-- 15.9; ORDER L31. The finite battery comprises its own E,H,B,C per arm and coupling measure mu;
hMu identifies the marginal ground measures. hH,hChi,htime are the contained horizons, positive
units and valid read times; labels,weights specify its reads. Every arm retains its separate
complete pool. Their failures add without independence and yield the signed battery error and
margin implications. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`,
`_inst_1`, `_inst_2`, `_inst_3`, `A`, `_inst_4`, `μ`, `_inst_extra_12`, `E`, `hμ`, `H`, `B`,
`C`, `hH`, `χ`, `hχ`, `label`, `time`, `γ`, `htime`. Existing proof: Judgment.battery_own_floor. 
S286: narrower than the clause. NOT CONFIRMED, narrower. the separate-run union bill needs no independence, but every participating run still requires an OwnBox with the stronger history envelope. Retain the valid restricted theorem with an entry-only tag. Missing is the conclusion under the book clause's own stated holds; this is proof work, not missing general noise.
-/
@[clause "15.9"]
theorem result_15_9_battery_margin
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] {A : Type u_5}
      [_inst_4 : Fintype A] (μ : MeasureTheory.Measure Ω) [_inst_extra_12 : MeasureTheory.IsProbabilityMeasure μ]
      (E : A → MindFormal.StateExperiment Ω N n T Λ J) (hμ : ∀ (a : A), (E a).ground.μ = μ) (H : A → NNReal)
      (B : (a : A) → MindFormal.OwnBox (E a) (H a)) (C : (a : A) → MindFormal.LoadComparison (B a))
      (hH : ∀ (a : A), H a ≤ (E a).horizon) (χ : ℝ) (hχ : OfNat.ofNat 0 < χ) (label : A → Fin N) (time γ : A → ℝ)
      (htime : ∀ (a : A), time a ∈ Set.Icc (OfNat.ofNat 0) (H a).toReal) :
    have ref : ℝ := ∑ a : A, γ a * ((C a).reference (label a) (time a) / χ);
      have bill : ℝ := ∑ a : A, |γ a| * ((C a).activityError (label a) (time a) / χ);
      have actual : (ω : Ω) → ℝ := fun (ω : Ω) => ∑ a : A, γ a * ((E a).supportHistory ω).x (time a) (label a) / χ;
      ∃ (good : Set Ω),
        MeasurableSet good ∧
          OfNat.ofNat 1 - Min.min (OfNat.ofNat 1) (∑ a : A, (B a).errorProbability) ≤ μ.real good ∧
            ∀ ω ∈ good,
              |actual ω - ref| ≤ bill ∧
                (bill < |ref| →
                  (OfNat.ofNat 0 < actual ω ↔ OfNat.ofNat 0 < ref) ∧ (actual ω < OfNat.ofNat 0 ↔ ref < OfNat.ofNat 0)) :=
  @MindFormal.Judgment.battery_own_floor Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 A _inst_4 μ _inst_extra_12 E hμ H B C hH χ hχ label time γ htime

/-- 15.9; ORDER L31. C is a preparation-indexed family of computed comparisons sharing B's original
box/event. labels,times,weights,chi specify the finite read, with hH,hChi,htime its entry holds.
Its sign mass lies between the two computed preparation-margin masses with the full common
failure bill. No union over uncountably many preparations or independent errors is assumed.
Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`,
`_inst_3`, `A`, `_inst_4`, `E`, `H`, `B`, `C`, `hH`, `χ`, `hχ`, `label`, `time`, `γ`, `htime`.
Existing proof: Judgment.preparation_probability_own_floor. 
S286: narrower than the clause. NOT CONFIRMED, narrower. the preparation-margin sandwich is derived for the common certified family; it inherits the stronger all-history certificate, so it does not cover every preparation allowed by the entry's certificate. Retain the valid restricted theorem with an entry-only tag. Missing is the conclusion under the book clause's own stated holds; this is proof work, not missing general noise.
-/
@[clause "15.9"]
theorem result_15_9_preparation_probability
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ}
      {T : Type u_2} {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      {A : Type u_5} [_inst_4 : Fintype A] {E : MindFormal.StateExperiment Ω N n T Λ J} {H : NNReal}
      (B : MindFormal.OwnBox E H) (C : Ω → MindFormal.LoadComparison B) (hH : H ≤ E.horizon) (χ : ℝ)
      (hχ : OfNat.ofNat 0 < χ) (label : A → Fin N) (time γ : A → ℝ)
      (htime : ∀ (a : A), time a ∈ Set.Icc (OfNat.ofNat 0) H.toReal) :
    have ref : (ω : Ω) → ℝ := fun (ω : Ω) => ∑ a : A, γ a * ((C ω).reference (label a) (time a) / χ);
      have bill : (ω : Ω) → ℝ := fun (ω : Ω) => ∑ a : A, |γ a| * ((C ω).activityError (label a) (time a) / χ);
      have actual : (ω : Ω) → ℝ := fun (ω : Ω) => ∑ a : A, γ a * ((E.supportHistory ω).x (time a) (label a) / χ);
      Max.max (OfNat.ofNat 0) (E.ground.μ.real {ω : Ω | bill ω < ref ω} - B.errorProbability) ≤
          E.ground.μ.real {ω : Ω | OfNat.ofNat 0 < actual ω} ∧
        E.ground.μ.real {ω : Ω | OfNat.ofNat 0 < actual ω} ≤
          Min.min (OfNat.ofNat 1) (E.ground.μ.real {ω : Ω | -bill ω ≤ ref ω} + B.errorProbability) :=
  @MindFormal.Judgment.preparation_probability_own_floor Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 A _inst_4 E H B C hH χ hχ label time γ htime

/-- 15.9; ORDER L31. B,C are the computed full own-noise certificate and hH contains the horizon;
bar is the declared awareness threshold. At every horizon time on the common measurable event,
the actual awareness set is sandwiched between the two reference threshold sets, with the full
failure bill and no conclusion inside the uncertainty band. Named parameters and hypotheses:
`Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `H`, `B`, `C`,
`hH`, `bar`. Existing proof: Judgment.threshold_own_floor. 
S286: narrower than the clause. NOT CONFIRMED, narrower. the inner/outer threshold sets are derived on that same restricted certificate, rather than every reachable-history J12–J13 certificate. Retain the valid restricted theorem with an entry-only tag. Missing is the conclusion under the book clause's own stated holds; this is proof work, not missing general noise.
-/
@[clause "15.9"]
theorem result_15_9_threshold_sets
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      {E : MindFormal.StateExperiment Ω N n T Λ J} {H : NNReal} (B : MindFormal.OwnBox E H)
      (C : MindFormal.LoadComparison B) (hH : H ≤ E.horizon) (bar : ℝ) :
    ∃ (good : Set Ω),
        MeasurableSet good ∧
          OfNat.ofNat 1 - B.errorProbability ≤ E.ground.μ.real good ∧
            ∀ ω ∈ good,
              ∀ t ∈ Set.Icc (OfNat.ofNat 0) H.toReal,
                {i : Fin N | bar + C.activityError i t ≤ C.reference i t} ⊆ E.aware ω t bar ∧
                  E.aware ω t bar ⊆ {i : Fin N | bar - C.activityError i t ≤ C.reference i t} :=
  @MindFormal.Judgment.threshold_own_floor Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E H B C hH bar

/-- 15.9; ORDER L31. d,u,q,s,i,j,delta are complete coefficient data and one positive relation
perturbation. hPsi selects the positive ReLU member; hDelta,hx,hraw,hbranch select a strictly
interior active branch. All activities, values, traces, current input and pulse are retained
while activity drift changes. The second conjunct inhabits these branches with an admitted
positive-noise mind. The first theorem freezes no gain, value, focus or returned-input
mechanism; the separate quiet witness is an inhabitation control, not a claim of an all-moving
trajectory. Named parameters and hypotheses: `N`, `n`, `T`, `Λ`, `_inst`, `d`, `u`, `q`, `s`,
`i`, `j`, `δ`, `_hψ`, `_hδ`, `_hx`, `_hraw`, `_hbranch`. Existing proof:
Judgment.activity_drift_nonclosure, comparisonCorner_nonclosure. -/
@[clause "15.9" 5]
theorem result_15_9_nonclosure :
    (∀ {N n : ℕ} {T : Type u_1} {Λ : Type u_2} [_inst : Fintype Λ]
      (d : MindFormal.MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ) (s : MindFormal.MindState (Fin N) n T Λ) (i j : Fin N)
      (δ : ℝ) (_hψ : ∀ (z : ℝ), d.transform.ψ z = Max.max z (OfNat.ofNat 0)) (_hδ : OfNat.ofNat 0 < δ)
      (_hx : OfNat.ofNat 0 < MindFormal.mindActivity s j)
      (_hraw :
        OfNat.ofNat 0 <
          MindFormal.rawInput (fun (l : Fin N) => d.drive (u l) (q l) (MindFormal.mindValue s l))
            (fun (l : Fin N) => d.residue (MindFormal.mindTrace s l)) (MindFormal.mindRelation s)
            (MindFormal.mindActivity s) i)
      (_hbranch :
        d.activity.g <
          MindFormal.assembledInputs d u q s i / MindFormal.pool d.activity.σ (MindFormal.assembledInputs d u q s)),
      MindFormal.mindActivity (MindFormal.Judgment.shiftRelation s i j δ) = MindFormal.mindActivity s ∧
        MindFormal.assembledDrift d u q s (Sum.inr (Sum.inl i)) <
          MindFormal.assembledDrift d u q (MindFormal.Judgment.shiftRelation s i j δ) (Sum.inr (Sum.inl i))) ∧
    (have d :
      MindFormal.MindDriftData (Fin (OfNat.ofNat 1)) (OfNat.ofNat 1) Unit Unit :=
      (MindFormal.baseInstance (OfNat.ofNat 1 / OfNat.ofNat 10000)).drift;
    have s : MindFormal.MindState (Fin (OfNat.ofNat 1)) (OfNat.ofNat 1) Unit Unit := MindFormal.comparisonCornerStart.val;
    have s' : MindFormal.MindState (Fin (OfNat.ofNat 1)) (OfNat.ofNat 1) Unit Unit :=
      MindFormal.Judgment.shiftRelation s (0 : Fin 1)
        (0 : Fin 1) (OfNat.ofNat 1 / OfNat.ofNat 100);
    MindFormal.PhysicalMindState s' ∧
      MindFormal.mindActivity s' = MindFormal.mindActivity s ∧
        MindFormal.assembledDrift d (fun (_x : Fin (OfNat.ofNat 1)) => OfNat.ofNat 1) (OfNat.ofNat 0) s
            (Sum.inr (Sum.inl (0 : Fin 1))) <
          MindFormal.assembledDrift d (fun (_x : Fin (OfNat.ofNat 1)) => OfNat.ofNat 1) (OfNat.ofNat 0) s'
            (Sum.inr (Sum.inl (0 : Fin 1)))) :=
  ⟨@MindFormal.Judgment.activity_drift_nonclosure, @MindFormal.comparisonCorner_nonclosure⟩

/-- 15.9; ORDER L31. E,t,ht,c fix an own-noise coordinate and positive interval.
h0,hdrift,hreflection are the entry's finite-moment holds; hstationary and hstationaryDrift its
state/drift distribution stationarity. Supplied hmeanOwn is the unproved native writer
innovation mean-zero identification at moment-only, possibly unbounded-row scope. Conditional on
it, expected complete drift plus the expected reflection rate is zero. The assumption is
explicitly tagged; no invariant measure or factorization of correlated means is asserted. Named
parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`,
`_inst_3`, `E`, `t`, `ht`, `c`, `h0`, `hdrift`, `hreflection`, `hmeanOwn`, `hstationary`,
`hstationaryDrift`. Existing proof: Judgment.stationary_drift_balance_own. -/
@[clause "15.9" 20 if hmeanOwn]
theorem result_15_9_stationary_mean
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (t : NNReal) (ht : OfNat.ofNat 0 < t)
      (c : MindFormal.CoordinateIndex (Fin N) n T Λ)
      (h0 : MeasureTheory.Integrable (fun (ω : Ω) => DFunLike.coe (E.supportHistory ω).state (OfNat.ofNat 0) c) E.ground.μ)
      (hdrift :
        MeasureTheory.Integrable
          (fun (p : Ω × ℝ) =>
            MindFormal.assembledDrift (E.supportHistory p.1).data ((E.supportHistory p.1).input p.2)
              ((E.supportHistory p.1).pulse p.2) (DFunLike.coe (E.supportHistory p.1).state p.2) c)
          (E.ground.μ.prod (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc (OfNat.ofNat 0) t.toReal))))
      (hreflection :
        MeasureTheory.Integrable
          (fun (ω : Ω) =>
            ((match (generalizing := false) c with | .inr (.inl i) => (E.supportHistory ω).realPush t.toReal i | _ => 0) : ℝ))
          E.ground.μ)
      (hmeanOwn : MindFormal.Judgment.OwnInnovationMeanZero E t c)
      (hstationary :
        ProbabilityTheory.IdentDistrib (fun (ω : Ω) => DFunLike.coe (E.supportHistory ω).state t.toReal c)
          (fun (ω : Ω) => DFunLike.coe (E.supportHistory ω).state (OfNat.ofNat 0) c) E.ground.μ E.ground.μ)
      (hstationaryDrift :
        ∀ s ∈ Set.Ioc (OfNat.ofNat 0) t.toReal,
          ProbabilityTheory.IdentDistrib
            (fun (ω : Ω) =>
              MindFormal.assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input s)
                ((E.supportHistory ω).pulse s) (DFunLike.coe (E.supportHistory ω).state s) c)
            (fun (ω : Ω) =>
              MindFormal.assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input (OfNat.ofNat 0))
                ((E.supportHistory ω).pulse (OfNat.ofNat 0)) (DFunLike.coe (E.supportHistory ω).state (OfNat.ofNat 0)) c)
            E.ground.μ E.ground.μ) :
    ∫ (ω : Ω),
            MindFormal.assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input (OfNat.ofNat 0))
              ((E.supportHistory ω).pulse (OfNat.ofNat 0)) (DFunLike.coe (E.supportHistory ω).state (OfNat.ofNat 0))
              c ∂E.ground.μ +
          (∫ (ω : Ω),
              ((match (generalizing := false) c with | .inr (.inl i) => (E.supportHistory ω).realPush t.toReal i | _ => 0) : ℝ) ∂E.ground.μ) /
            t.toReal =
        OfNat.ofNat 0 :=
  @MindFormal.Judgment.stationary_drift_balance_own Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E t ht c h0 hdrift hreflection hmeanOwn hstationary hstationaryDrift

/-- 15.9; ORDER L31. E,omega,t,ht,i give the own run at a nonnegative time. Its exact
integrating-factor identity retains the original floor regulator. This is narrower than clause
21: J2's explicit running supremum and its native stochastic convolution identification are not
proved here. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`,
`_inst_2`, `_inst_3`, `E`, `ω`, `i`, `t`, `ht`. Existing proof:
StateExperiment.support_integrating_factor. -/
@[clause "15.9"]
theorem result_15_9_integrating_factor
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ}
      {T : Type u_2} {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N) (t : ℝ) (ht : OfNat.ofNat 0 ≤ t) :
    have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
      G.x t i =
        MindFormal.expConv G.data.activity.ν (G.x (OfNat.ofNat 0) i)
            (fun (s : ℝ) => G.target i s - E.supportInnovation ω i s) t +
          E.supportInnovation ω i t :=
  @MindFormal.StateExperiment.support_integrating_factor Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω i t ht

/-- 15.9; ORDER L31. x,y are two reads; hx,hy are errors below 1/8 about 3/4 and 1/4. Their contrast
exceeds 1/4. This is arithmetic only and is narrower than clause 41's acquired native
specificity claim: its printed teaching, recurrence and corner read certificates are absent.
Named parameters and hypotheses: `x`, `y`, `hx`, `hy`. Existing proof:
Judgment.specificity_corner. -/
@[clause "15.9"]
theorem result_15_9_specificity_arithmetic
    {x y : ℝ}
      (hx : |x - OfNat.ofNat 3 / OfNat.ofNat 4| < OfNat.ofNat 1 / OfNat.ofNat 8)
      (hy : |y - OfNat.ofNat 1 / OfNat.ofNat 4| < OfNat.ofNat 1 / OfNat.ofNat 8) :
    OfNat.ofNat 1 / OfNat.ofNat 4 < x - y :=
  @MindFormal.Judgment.specificity_corner x y hx hy

/-- 15.9; ORDER L31. z is a dimensionless comparison duration. The displayed two exponential pulse
coefficients factor exactly. This is narrower than clause 42's native order claim: no acquired
rows, native response, sign-change root, double-convolution identification or finite read price
is supplied by this identity. Named parameters and hypotheses: `z`. Existing proof:
Judgment.two_pulse_difference. -/
@[clause "15.9"]
theorem result_15_9_order_arithmetic
    (z : ℝ) :
    OfNat.ofNat 1 - (OfNat.ofNat 1 + z) * Real.exp (-z) -
          ((OfNat.ofNat 1 + z) * Real.exp (-z) - (OfNat.ofNat 1 + OfNat.ofNat 2 * z) * Real.exp (-OfNat.ofNat 2 * z)) =
        (OfNat.ofNat 1 - Real.exp (-z)) * (OfNat.ofNat 1 - (OfNat.ofNat 1 + OfNat.ofNat 2 * z) * Real.exp (-z)) :=
  @MindFormal.Judgment.two_pulse_difference z

end
end MindFormal


/-! L45: the three judgment applications, at their named comparison scopes. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.propDecidable
set_option linter.style.longLine false

/-- 15.15.3; L45. P: nu, the complete original pool P and favoured/rival transformed
supports Zf,Zr, retained-cost dose d, initial requirement c, fee coefficient gamma,
common drive addition h, fixed confidence scale F and cue/key probability p.
E: positive rate and pool, ordered positive answer branches, and 0<c+gamma*d<Tf.
The constructed held-support, held-value/focus, zero-start, zero-innovation reference
solves I, first reaches the answer requirement at VN9.4's logarithm, and has exactly
the displayed lead, confidence and calibration. These holds concern the named reference. -/
theorem result_15_15_reference_L45
    (ν P Zf Zr d c γ h p g : ℝ) (F : ℝ → ℝ)
    (hν : 0 < ν) (hP : 0 < P + 2*h) (hZ : Zr < Zf)
    (hr : 0 ≤ (Zr+h)/(P+2*h)-g)
    (hc : 0 < c+γ*d) (hf : c+γ*d < (Zf+h)/(P+2*h)-g) :
    let Tf := (Zf+h)/(P+2*h)-g
    let Tr := (Zr+h)/(P+2*h)-g
    let χ := c+γ*d
    let t := passageTime ν Tf 0 χ
    ReferenceEquation ν Tf (referenceActivity ν Tf 0) ∧
    ReferenceEquation ν Tr (referenceActivity ν Tr 0) ∧
    max Tr 0 = Tr ∧
    0 < t ∧ referenceActivity ν Tf 0 t = χ ∧
    (∀ s ∈ Ico (0 : ℝ) t, referenceActivity ν Tf 0 s < χ ∧
      referenceActivity ν Tr 0 s < χ) ∧
    referenceActivity ν Tr 0 t < χ ∧
    t = Real.log (Tf/(Tf-χ))/ν ∧
    referenceActivity ν Tf 0 t - referenceActivity ν Tr 0 t =
      (c+γ*d)*(Zf-Zr)/(Zf-g*P+(1-2*g)*h) ∧
    F (referenceActivity ν Tf 0 t - referenceActivity ν Tr 0 t) - p =
      F ((c+γ*d)*(Zf-Zr)/(Zf-g*P+(1-2*g)*h))-p := by
  dsimp only
  let Tf := (Zf+h)/(P+2*h)-g
  let Tr := (Zr+h)/(P+2*h)-g
  let χ := c+γ*d
  let t := passageTime ν Tf 0 χ
  have hT : Tr < Tf := by dsimp [Tr,Tf]; exact sub_lt_sub_right ((div_lt_div_iff_of_pos_right hP).mpr (by linarith)) _
  have hTf : 0 < Tf := hc.trans hf
  have htime : 0 < t := passageTime_pos hν hc hf
  have hit : referenceActivity ν Tf 0 t = χ := referenceActivity_at_passage hν hc hf
  have hcross (s : ℝ) : referenceActivity ν Tr 0 s * Tf = referenceActivity ν Tf 0 s * Tr := by
    unfold referenceActivity
    ring
  have hrival : referenceActivity ν Tr 0 t = χ*Tr/Tf := by
    apply (eq_div_iff hTf.ne').mpr
    rw [hcross,hit]
  have hrv : referenceActivity ν Tr 0 t < χ := by
    rw [hrival, div_lt_iff₀ hTf]
    exact mul_lt_mul_of_pos_left hT hc
  have hden : Zf-g*P+(1-2*g)*h ≠ 0 := by
    have he : Zf-g*P+(1-2*g)*h = Tf*(P+2*h) := by dsimp [Tf]; field_simp; ring
    rw [he]
    exact mul_ne_zero hTf.ne' hP.ne'
  have hratio : 1-Tr/Tf = (Zf-Zr)/(Zf-g*P+(1-2*g)*h) := by
    rw [one_sub_div hTf.ne']
    have he1 : Tf-Tr = (Zf-Zr)/(P+2*h) := by dsimp [Tf,Tr]; ring
    have he2 : Tf = (Zf-g*P+(1-2*g)*h)/(P+2*h) := by
      dsimp [Tf]
      apply (eq_div_iff hP.ne').mpr
      rw [sub_mul,div_mul_cancel₀ _ hP.ne']
      ring
    rw [he1,he2,div_div_div_cancel_right₀ hP.ne']
  have hlead : referenceActivity ν Tf 0 t - referenceActivity ν Tr 0 t =
      (c+γ*d)*(Zf-Zr)/(Zf-g*P+(1-2*g)*h) := by
    rw [hit,hrival]
    calc
      χ-χ*Tr/Tf = χ*(1-Tr/Tf) := by ring
      _ = _ := by rw [hratio]; simp only [χ,mul_div_assoc]
  refine ⟨referenceActivity_solves _ _ _,referenceActivity_solves _ _ _,max_eq_left hr,
    htime,hit,?_,hrv,?_,hlead,?_⟩
  · intro s hs
    have hsT : referenceActivity ν Tf 0 s < χ :=
      lt_of_not_ge (fun hh ↦ (not_le_of_gt hs.2) ((qualification_iff hν hc hf).mp hh))
    have hx : referenceActivity ν Tr 0 s ≤ referenceActivity ν Tf 0 s := by
      have he : 0 ≤ 1-Real.exp (-ν*s) := by
        have := Real.exp_le_one_iff.mpr (show -ν*s ≤ 0 by nlinarith [hs.1])
        linarith
      have hm := mul_le_mul_of_nonneg_right hT.le he
      simpa only [referenceActivity,sub_zero] using (by nlinarith :
        Tr+(0-Tr)*Real.exp (-ν*s) ≤ Tf+(0-Tf)*Real.exp (-ν*s))
    exact ⟨hsT,hx.trans_lt hsT⟩
  · simp only [passageTime,sub_zero]
  · rw [hlead]

/-- 15.15.6; L45. P: the complete matched supports Zf,Zr and pool P, retained
scale F, common requirement coefficients c,gamma, two fee doses d0,d1 and common
drive additions h0,h1, and fixed hard/easy cue-key accuracies ph,pe. In the named
held comparison, clause 3 identifies VN9.4's displayed curve with confidence.
The two families use this same computed curve: both calibration levels move by
its change; their difference and strict ordering retain the accuracy difference. -/
theorem result_15_15_common_shift_L45 (P Zf Zr c γ d0 d1 h0 h1 g ph pe : ℝ)
    (F : ℝ → ℝ) :
    let q0 := F ((c+γ*d0)*(Zf-Zr)/(Zf-g*P+(1-2*g)*h0))
    let q1 := F ((c+γ*d1)*(Zf-Zr)/(Zf-g*P+(1-2*g)*h1))
    (q1-ph)-(q0-ph)=q1-q0 ∧ (q1-pe)-(q0-pe)=q1-q0 ∧
    (q0-ph)-(q0-pe)=pe-ph ∧ (q1-ph)-(q1-pe)=pe-ph ∧
    (q0-pe < q0-ph ↔ ph < pe) ∧
    (q1-pe < q1-ph ↔ q0-pe < q0-ph) := by
  dsimp only
  refine ⟨by ring,?_⟩
  refine ⟨by ring,?_⟩
  refine ⟨by ring,?_⟩
  refine ⟨by ring,?_⟩
  constructor <;> constructor <;> intro hh <;> linarith

/-- 15.15.7; L45. P: the complete original pool and the two whole-statement supports,
all signed support increments and the whole-pool increment. E: both complete pools
positive. VN9.2 is exact on the four active branches; the first equality retains every
rectifier when any branch changes. No logical-complement operation or report is assumed. -/
theorem result_15_15_negation_budget_L45 (P Zc Zb dP dc db g : ℝ)
    (hP : 0 < P) (hP' : 0 < P+dP) :
    (max ((Zc+dc)/(P+dP)-g) 0-max ((Zb+db)/(P+dP)-g) 0) -
       (max (Zc/P-g) 0-max (Zb/P-g) 0) =
      (max ((Zc+dc)/(P+dP)-g) 0-max (Zc/P-g) 0) -
       (max ((Zb+db)/(P+dP)-g) 0-max (Zb/P-g) 0) ∧
    (g ≤ Zc/P → g ≤ Zb/P → g ≤ (Zc+dc)/(P+dP) → g ≤ (Zb+db)/(P+dP) →
      (max ((Zc+dc)/(P+dP)-g) 0-max ((Zb+db)/(P+dP)-g) 0) -
       (max (Zc/P-g) 0-max (Zb/P-g) 0) =
       (P*(dc-db)-(Zc-Zb)*dP)/(P*(P+dP))) := by
  refine ⟨by ring,?_⟩
  intro hc hb hc' hb'
  rw [max_eq_left (sub_nonneg.mpr hc),max_eq_left (sub_nonneg.mpr hb),
    max_eq_left (sub_nonneg.mpr hc'),max_eq_left (sub_nonneg.mpr hb')]
  have h1 := SupportRead.share_change Zc P dc dP hP.ne' hP'.ne'
  have h2 := SupportRead.share_change Zb P db dP hP.ne' hP'.ne'
  calc
    _ = ((Zc+dc)/(P+dP)-Zc/P)-((Zb+db)/(P+dP)-Zb/P) := by ring
    _ = _ := by rw [h1,h2]; ring

/-- 15.12.6; L45. P: complete held targets Ti,Tj, common held requirement h,
base starts bi,bj, prepared profile Ki,Kj, residual amplitude A and common rate nu.
E: positive rate, both prepared starts strictly below h and both targets above h.
AN6 is the exact strict winner switch, with either sign or zero of the residual
coefficient retained. The statement concerns the separately held read comparison. -/
@[clause "15.12" 6]
theorem result_15_12_switch_L45 (ν Ti Tj h bi bj Ki Kj A : ℝ)
    (hν : 0<ν) (hi : bi+A*Ki<h) (hj : bj+A*Kj<h) (hTi : h<Ti) (hTj : h<Tj) :
    (passageTime ν Ti (bi+A*Ki) h < passageTime ν Tj (bj+A*Kj) h ↔
      A*(Ki*(Tj-h)-Kj*(Ti-h)) > (h-bi)*(Tj-h)-(h-bj)*(Ti-h)) := by
  have he := passageTime_le_iff_fraction hν hj hTj hi hTi
  rw [lt_iff_not_ge,he,not_le]
  unfold climbFraction
  rw [div_lt_div_iff₀ (show 0<Ti-(bi+A*Ki) by linarith)
    (show 0<Tj-(bj+A*Kj) by linarith)]
  constructor <;> intro hh <;> nlinarith

/-- 15.12, L45, partial read calculation. P: complete held nonnegative targets,
starts and fixed-value continuous nondecreasing score reads; E: positive nu.
For every output, its finite/empty score qualification set determines AN5's three
clock branches, including an initially qualifying start and an unreachable limiting
target. This proves the clocks only; the full native maximum/priority label map
is deliberately not tagged as clause 5 or 7. -/
@[clause "15.12"]
theorem result_15_12_clocks_L45 {N : ℕ} (ν bar : ℝ) (target start : Fin N → ℝ)
    (O : Fin N → ℝ → ℝ) (hν : 0<ν) (hT : ∀ i,0 ≤ target i) (hb : ∀ i,0 ≤ start i)
    (hcont : ∀ i, Continuous (O i)) (hmono : ∀ i,MonotoneOn (O i) (Ici 0)) :
    let need := fun i ↦ if Set.Nonempty {z | 0 ≤ z ∧ bar≤O i z}
      then some (scoreRequirement (O i) bar) else none
    ∀ i (H : ℝ), 0 ≤ H →
      (optionalPassageTime ν (target i) (start i) (need i) ≤ (H : WithTop ℝ) ↔
        ∃ s∈Icc (0 : ℝ) H,bar≤O i (referenceActivity ν (target i) (start i) s)) := by
  dsimp only
  intro i H hH
  apply score_optional_passage hν hH
  intro t ht
  have hx : 0 ≤ referenceActivity ν (target i) (start i) t := by
    have he : Real.exp (-ν*t)≤1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h1 := mul_nonneg (hT i) (sub_nonneg.mpr he)
    have h2 := mul_nonneg (hb i) (Real.exp_pos (-ν*t)).le
    unfold referenceActivity
    nlinarith
  split_ifs with hn
  · simpa only [Option.some.injEq,exists_eq_left'] using (score_threshold (hcont i) (hmono i) hn).2 _ hx
  · have hs := score_empty hn _ hx
    simp only [false_and,exists_false]
    exact iff_false_intro (not_le_of_gt hs)


/-- 15.12.5; L45. P: the held complete targets, starts, fixed-value score
functions O, common bar, finite horizon and existing native comparison search S.
E: nonnegative starts/targets, continuous nondecreasing O, positive rate and
nonnegative horizon. AN5's computed optional clocks determine the positive-time
minimum with fixed priority; the release branch compares actual scores, and
all clocks beyond H give exactly deferral. No winner is a hypothesis. -/
@[clause "15.12" 5]
theorem result_15_12_first_label_L45 {N : ℕ} (ν bar H : ℝ)
    (target start : Fin N → ℝ) (O : Fin N → ℝ → ℝ)
    (hν : 0 < ν) (hH : 0 ≤ H) (hT : ∀ i, 0 ≤ target i) (hb : ∀ i, 0 ≤ start i)
    (hcont : ∀ i, Continuous (O i)) (hmono : ∀ i, MonotoneOn (O i) (Ici 0))
    (S : NativeSearch (fun t i ↦ O i (referenceActivity ν (target i) (start i) t)-bar)
      (fun t i ↦ O i (referenceActivity ν (target i) (start i) t)) 0 H) :
    let need := fun i ↦ if Set.Nonempty {z | 0 ≤ z ∧ bar ≤ O i z}
      then some (scoreRequirement (O i) bar) else none
    let τ := fun i ↦ optionalPassageTime ν (target i) (start i) (need i)
    (∀ i, S.event = some (0,i) ↔ bar ≤ O i (start i) ∧
      (∀ j, bar ≤ O j (start j) → O j (start j) ≤ O i (start i)) ∧
      (∀ j, bar ≤ O j (start j) → O j (start j)=O i (start i) → i ≤ j)) ∧
    (∀ t i, 0 < t → t ≤ H → (S.event = some (t,i) ↔
      τ i = (t : WithTop ℝ) ∧ (∀ j, τ i ≤ τ j) ∧ (∀ j, τ j=τ i → i ≤ j))) ∧
    (S.event = none ↔ ∀ i, (H : WithTop ℝ) < τ i) := by
  dsimp only
  let need := fun i ↦ if Set.Nonempty {z | 0 ≤ z ∧ bar ≤ O i z}
    then some (scoreRequirement (O i) bar) else none
  let τ := fun i ↦ optionalPassageTime ν (target i) (start i) (need i)
  have hc : ∀ i (s : ℝ), 0 ≤ s → (τ i ≤ (s : WithTop ℝ) ↔
      ∃ u ∈ Icc (0 : ℝ) s, bar ≤ O i (referenceActivity ν (target i) (start i) u)) :=
    result_15_12_clocks_L45 ν bar target start O hν hT hb hcont hmono
  have hn : ∀ i, (0 : WithTop ℝ) ≤ τ i := by
    intro i
    dsimp [τ, optionalPassageTime]
    cases need i with
    | none => exact le_top
    | some h =>
      dsimp [extendedPassageTime]
      split_ifs with h1 h2
      · exact le_rfl
      · exact_mod_cast (passageTime_pos hν (not_le.mp h1) h2).le
      · exact le_top
  have hmin : ∀ t i, S.event=some (t,i) → ∀ j, (t : WithTop ℝ) ≤ τ j := by
    intro t i hit j
    have ha := S.attained t i hit
    by_contra hnlt
    have hlt : τ j < (t : WithTop ℝ) := not_le.mp hnlt
    obtain ⟨c,hec⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
    have hc0 : 0 ≤ c := by exact_mod_cast (show (0 : WithTop ℝ) ≤ ↑c by rw [hec]; exact hn j)
    have hct : c < t := by simpa only [← hec, WithTop.coe_lt_coe] using hlt
    obtain ⟨u,hu,hq⟩ := (hc j c hc0).mp (by rw [← hec])
    have hs := S.earliest t i hit u hu.1 (hu.2.trans_lt hct) j
    exact (not_lt_of_ge (sub_nonneg.mpr hq)) hs
  refine ⟨?_,?_,?_⟩
  · intro i
    simpa only [referenceActivity_zero,sub_nonneg] using native_release_iff S hH i
  · intro t i ht htH
    constructor
    · intro hit
      have hq := (S.attained t i hit).2.2
      have hle : τ i ≤ (t : WithTop ℝ) := (hc i t ht.le).mpr ⟨t,⟨ht.le,le_rfl⟩,sub_nonneg.mp hq⟩
      have he : τ i = (t : WithTop ℝ) := le_antisymm hle (hmin t i hit i)
      refine ⟨he,fun j ↦ he.le.trans (hmin t i hit j),?_⟩
      intro j hj
      have hejt : τ j = (t : WithTop ℝ) := hj.trans he
      obtain ⟨u,hu,hqual⟩ := (hc j t ht.le).mp hejt.le
      have hut : u=t := le_antisymm hu.2 (by
        by_contra h
        exact (not_lt_of_ge (sub_nonneg.mpr hqual)) (S.earliest t i hit u hu.1 (not_le.mp h) j))
      subst u
      have hz := native_action_contact S i hit (fun k ↦ by
        have hh := S.earliest t i hit 0 le_rfl ht k
        simpa only [referenceActivity_zero,sub_neg] using hh)
      have heq : O j (referenceActivity ν (target j) (start j) t) =
          O i (referenceActivity ν (target i) (start i) t) := by
        exact le_antisymm ((hz.2 j).trans_eq hz.1.symm) (hz.1.le.trans hqual)
      exact S.priority t i hit j (sub_nonneg.mpr hqual) heq
    · rintro ⟨he,hm,hp⟩
      have before : ∀ s, 0 ≤ s → s < t → ∀ j,
          O j (referenceActivity ν (target j) (start j) s)-bar < 0 := by
        intro s hs hst j
        by_contra hh
        have hq := sub_nonneg.mp (not_lt.mp hh)
        have hle := (hc j s hs).mpr ⟨s,⟨hs,le_rfl⟩,hq⟩
        have hh' : (t : WithTop ℝ) ≤ (s : WithTop ℝ) := by
          rw [← he]
          exact (hm j).trans hle
        exact (not_le_of_gt hst) (WithTop.coe_le_coe.mp hh')
      obtain ⟨u,hu,hqual⟩ := (hc i t ht.le).mp he.le
      have hut : u=t := le_antisymm hu.2 (by
        by_contra h
        exact (not_lt_of_ge (sub_nonneg.mpr hqual)) (before u hu.1 (not_le.mp h) i))
      subst u
      apply (native_event_iff S i).mpr
      refine ⟨ht.le,htH,sub_nonneg.mpr hqual,before,?_,?_⟩
      · intro j hj
        have hzj := firstContact_eq_zero ht.le
          ((S.continuous_guard j).mono (Icc_subset_Icc le_rfl htH))
          (before 0 le_rfl ht j) hj (fun s hs hst ↦ before s hs hst j)
        have hzi := firstContact_eq_zero ht.le
          ((S.continuous_guard i).mono (Icc_subset_Icc le_rfl htH))
          (before 0 le_rfl ht i) (sub_nonneg.mpr hqual) (fun s hs hst ↦ before s hs hst i)
        exact (sub_eq_zero.mp hzj).le.trans_eq (sub_eq_zero.mp hzi).symm
      · intro j hj _
        have hle := (hc j t ht.le).mpr ⟨t,⟨ht.le,le_rfl⟩,sub_nonneg.mp hj⟩
        exact hp j (le_antisymm (hle.trans_eq he.symm) (hm j))
  · rw [native_none_iff]
    constructor
    · intro h i
      by_contra hh
      obtain ⟨u,hu,hq⟩ := (hc i H hH).mp (not_lt.mp hh)
      exact (not_lt_of_ge (sub_nonneg.mpr hq)) (h u hu i)
    · intro h t ht i
      apply sub_neg.mpr
      by_contra hh
      have hle := (hc i H hH).mpr ⟨t,ht,not_lt.mp hh⟩
      exact (not_le_of_gt (h i)) hle


/-- 15.12.7; L45. P: two separately held comparisons with complete targets,
starts, fixed-value score reads, labels ell, and the existing native searches S.
E: nonnegative starts/targets, continuous nondecreasing scores, positive rate,
nonnegative horizon. The displayed complete computed winner-region tests are
AN5's release/clock/priority conventions, not assumed native winners. If they
switch w(false) to w(true), both native reports are derived and their numerical
jump is exactly ell(w(true))-ell(w(false)), including release overshoots. -/
@[clause "15.12" 7]
theorem result_15_12_label_jump_L45 {N : ℕ} (ν bar H : ℝ)
    (target start : Bool → Fin N → ℝ) (O : Bool → Fin N → ℝ → ℝ)
    (ell : Fin N → ℝ) (hν : 0 < ν) (hH : 0 ≤ H)
    (hT : ∀ a i, 0 ≤ target a i) (hb : ∀ a i, 0 ≤ start a i)
    (hcont : ∀ a i, Continuous (O a i))
    (hmono : ∀ a i, MonotoneOn (O a i) (Ici 0))
    (S : (a : Bool) → NativeSearch
      (fun t i ↦ O a i (referenceActivity ν (target a i) (start a i) t)-bar)
      (fun t i ↦ O a i (referenceActivity ν (target a i) (start a i) t)) 0 H) :
    let τ := fun a i ↦ optionalPassageTime ν (target a i) (start a i)
      (if Set.Nonempty {z | 0 ≤ z ∧ bar ≤ O a i z}
       then some (scoreRequirement (O a i) bar) else none)
    ∀ (t : Bool → ℝ) (w : Bool → Fin N),
      (∀ a, (t a=0 ∧ bar ≤ O a (w a) (start a (w a)) ∧
        (∀ j, bar ≤ O a j (start a j) → O a j (start a j) ≤ O a (w a) (start a (w a))) ∧
        (∀ j, bar ≤ O a j (start a j) → O a j (start a j)=O a (w a) (start a (w a)) → w a ≤ j)) ∨
        (0 < t a ∧ t a ≤ H ∧ τ a (w a)=(t a : WithTop ℝ) ∧
          (∀ j, τ a (w a) ≤ τ a j) ∧ (∀ j, τ a j=τ a (w a) → w a ≤ j))) →
      (∀ a, (S a).event=some (t a,w a)) ∧
      (((S true).event.map (fun p ↦ ell p.2)).getD 0-
        ((S false).event.map (fun p ↦ ell p.2)).getD 0 = ell (w true)-ell (w false)) := by
  dsimp only
  intro t w tests
  have hit : ∀ a, (S a).event=some (t a,w a) := by
    intro a
    have hh := result_15_12_first_label_L45 ν bar H (target a) (start a) (O a)
      hν hH (hT a) (hb a) (hcont a) (hmono a) (S a)
    rcases tests a with h | h
    · rw [h.1]
      exact (hh.1 (w a)).mpr h.2
    · exact (hh.2.1 (t a) (w a) h.1 h.2.1).mpr h.2.2
  exact ⟨hit,by rw [hit true,hit false]; rfl⟩

/-- 15.14.10; L45. P: the complete on-time support Z, all competing load L,
fixed activity unit chi, activity x and same-deadline completion frequency pi.
E: Z and pi nonnegative, L and chi positive, and theta=g+chi*pi<1.
PF1.1 is a target threshold, with the independent instantaneous activity test
stated separately. No identification of a noisy activity and its target is used. -/
@[clause "15.14" 10]
theorem result_15_14_threshold_L45 (Z L g χ π x : ℝ)
    (hZ : 0 ≤ Z) (hL : 0 < L) (hχ : 0 < χ) (hπ : 0 ≤ π)
    (hθ : g+χ*π < 1) :
    (x/χ-π > 0 ↔ x > χ*π) ∧
    (max (Z/(Z+L)-g) 0 > χ*π ↔ Z-(g+χ*π)*(Z+L)>0) ∧
    (max (Z/(Z+L)-g) 0 > χ*π ↔ Z > (g+χ*π)/(1-g-χ*π)*L) := by
  have hp : 0 < Z+L := add_pos_of_nonneg_of_pos hZ hL
  have hcp : 0 ≤ χ*π := mul_nonneg hχ.le hπ
  have hd : 0 < 1-g-χ*π := by linarith
  have he : max (Z/(Z+L)-g) 0 > χ*π ↔ Z-(g+χ*π)*(Z+L)>0 := by
    change χ*π < max (Z/(Z+L)-g) 0 ↔ 0 < Z-(g+χ*π)*(Z+L)
    rw [lt_max_iff, or_iff_left (not_lt_of_ge hcp),lt_sub_iff_add_lt,lt_div_iff₀ hp]
    constructor <;> intro h <;> nlinarith
  refine ⟨?_,he,he.trans ?_⟩
  · change 0<x/χ-π ↔ χ*π<x
    rw [sub_pos,lt_div_iff₀ hχ,mul_comm]
  · change 0<Z-(g+χ*π)*(Z+L) ↔ (g+χ*π)/(1-g-χ*π)*L<Z
    rw [div_mul_eq_mul_div,div_lt_iff₀ hd]
    constructor <;> intro h <;> nlinarith

/-- 15.14.11; L45. P: two complete finite support vectors, background sigma,
on-time index i, g, fixed chi and same-event frequency pi. E: positive complete
pools and both active target branches. Every competitor contributes to its pool;
the finite change and calibration-margin change are PF1.2, without matching away
other changed fields or replacing the full vector by selected plan contents. -/
@[clause "15.14" 11]
theorem result_15_14_support_change_L45 {A : Type*} [Fintype A]
    (Z Z' : A → ℝ) (σ g χ π : ℝ) (i : A)
    (hp : 0 < pool σ Z) (hp' : 0 < pool σ Z')
    (hb : g ≤ Z i/pool σ Z) (hb' : g ≤ Z' i/pool σ Z') :
    normalizedTarget σ g Z' i-normalizedTarget σ g Z i =
      ((pool σ Z-Z i)*(Z' i-Z i)-Z i*((pool σ Z'-Z' i)-(pool σ Z-Z i))) /
        (pool σ Z*pool σ Z') ∧
    (Z' i-(g+χ*π)*pool σ Z')-(Z i-(g+χ*π)*pool σ Z) =
      (1-(g+χ*π))*(Z' i-Z i)-(g+χ*π)*((pool σ Z'-Z' i)-(pool σ Z-Z i)) := by
  constructor
  · simp only [normalizedTarget,max_eq_left (sub_nonneg.mpr hb),max_eq_left (sub_nonneg.mpr hb')]
    field_simp
    ring
  · ring

/-- 15.14.12; L45. P: complete before/after supports Z0,Zp, the delay set D,
on-time index i, and the explicitly defined algebraic dagger supports Zd with
delay coordinates restored to Z0. E: i is outside D. The remaining dagger entries
are arbitrary, so in particular can be the source's transformed raw inputs with
all direct delay-link increments removed. The exact identity retains the complete
remaining-field correction; the dagger is algebra, not a second mind. -/
@[clause "15.14" 12]
theorem result_15_14_delay_decomposition_L45 {A : Type*} [Fintype A] [DecidableEq A]
    (Z0 Zp dagger : A → ℝ) (σ θ : ℝ) (D : Finset A) (i : A) (hi : i ∉ D) :
    let Zd := fun j : A ↦ if j ∈ D then Z0 j else dagger j
    let LD : ℝ := ∑ j ∈ D, (Zp j - Z0 j)
    let ND := -(Zp i-Zd i)
    let QD := ∑ j ∈ ((Finset.univ : Finset A) \ (insert i D)), (Zp j - (if j ∈ D then Z0 j else dagger j))
    let RD := (Zd i-θ*pool σ Zd)-(Z0 i-θ*pool σ Z0)
    (Zp i-θ*pool σ Zp)-(Z0 i-θ*pool σ Z0) =
      RD-θ*LD-((1-θ)*ND+θ*QD) := by
  dsimp only
  let Zd := fun j : A ↦ if j ∈ D then Z0 j else dagger j
  have hsplit : (∑ j, (Zp j - (if j ∈ D then Z0 j else dagger j))) =
      (Zp i-Zd i)+(∑ j ∈ D, (Zp j - Z0 j))+
        ∑ j ∈ ((Finset.univ : Finset A) \ (insert i D)), (Zp j - (if j ∈ D then Z0 j else dagger j)) := by
    have h := Finset.sum_add_sum_compl (insert i D) (fun j ↦ (Zp j - (if j ∈ D then Z0 j else dagger j)))
    rw [Finset.sum_insert hi] at h
    have hD : (∑ j ∈ D, (Zp j - (if j ∈ D then Z0 j else dagger j))) = ∑ j ∈ D, (Zp j - Z0 j) := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [hj]
    rw [hD] at h
    simpa only [Finset.compl_eq_univ_sdiff] using h.symm
  have hpool : pool σ Zp-pool σ Zd = ∑ j, (Zp j - (if j ∈ D then Z0 j else dagger j)) := by
    simp only [pool,Finset.sum_sub_distrib]
    ring
  change (Zp i-θ*pool σ Zp)-(Z0 i-θ*pool σ Z0) =
    ((Zd i-θ*pool σ Zd)-(Z0 i-θ*pool σ Z0))-θ*(∑ j ∈ D, (Zp j - Z0 j))-
      ((1-θ)*(-(Zp i-Zd i))+θ*(∑ j ∈ (Finset.univ \ insert i D), (Zp j - (if j ∈ D then Z0 j else dagger j))))
  linear_combination -θ*(hpool.trans hsplit)

/-- 15.14.13; L45. P: the actual signed load LD, own-support loss ND and
outgoing change QD, with theta=g+chi*pi. PF1.3 defines the two contributions
as -theta*LD and -((1-theta)*ND+theta*QD); learned-link lowering is stronger
exactly under PF1.4's weighted inequality. Opposite signs are retained. -/
@[clause "15.14" 13]
theorem result_15_14_dominance_L45 (θ LD ND QD : ℝ) :
    -((1-θ)*ND+θ*QD) < -(θ*LD) ↔ θ*LD < (1-θ)*ND+θ*QD := by
  exact neg_lt_neg_iff

/-- 15.14.14; L45. P: original support Z, complete pool P, their increments,
fixed unit chi and before/after same-deadline frequencies p0,p1. PF1.4's correction
pays the old margin exactly when the new margin is nonpositive. The second iff
retains the required -chi*(p1-p0)*(P+dP) correction when performance changes. -/
@[clause "15.14" 14]
theorem result_15_14_closing_condition_L45 (m R θ LD ND QD Z P dZ dP g χ p0 p1 : ℝ) :
    (m+R-θ*LD-((1-θ)*ND+θ*QD) ≤ 0 ↔
      m+R ≤ θ*LD+(1-θ)*ND+θ*QD) ∧
    ((Z+dZ)-(g+χ*p1)*(P+dP) ≤ 0 ↔
      -( (1-(g+χ*p0))*dZ-(g+χ*p0)*(dP-dZ)-χ*(p1-p0)*(P+dP)) ≥
        Z-(g+χ*p0)*P) := by
  constructor <;> (constructor <;> intro hh <;> nlinarith)

/-- 15.14.7; L45. P: positive fixed activity unit chi, entering activity b,
complete held target T, read time t and retained same-deadline completion pi.
The constructed zero-innovation held-field reference solves I and starts at b;
PF1.6 gives its exact calibrated read. No field of an admitted mind is frozen. -/
@[clause "15.14" 7]
theorem result_15_14_reference_read_L45 (ν T b t χ π : ℝ) (hχ : 0<χ) :
    ReferenceEquation ν T (referenceActivity ν T b) ∧
    referenceActivity ν T b 0=b ∧
    referenceActivity ν T b t/χ-π =
      (T-χ*π+(b-T)*Real.exp (-ν*t))/χ := by
  refine ⟨referenceActivity_solves _ _ _,referenceActivity_zero _ _ _,?_⟩
  unfold referenceActivity
  field_simp
  ring

/-- 15.14.8; L45. P: the held-field/noise-free PF1.6 comparison, fixed chi
and frequency pi. E: nu and chi positive and b<chi*pi<T. The displayed log is
positive, gives exact calibration, and the gap is strictly positive exactly at
times after it. This includes the equality boundary without assigning a noisy sign. -/
@[clause "15.14" 8]
theorem result_15_14_crossing_L45 (ν T b χ π : ℝ) (hν : 0<ν) (hχ : 0<χ)
    (hb : b<χ*π) (hT : χ*π<T) :
    let t := Real.log ((T-b)/(T-χ*π))/ν
    0<t ∧ referenceActivity ν T b t/χ=π ∧
      ∀ s, (0<referenceActivity ν T b s/χ-π ↔ t<s) := by
  dsimp only
  have hp := passageTime_pos hν hb hT
  have he := referenceActivity_at_passage hν hb hT
  refine ⟨hp,?_,?_⟩
  · change referenceActivity ν T b (passageTime ν T b (χ*π))/χ = π
    rw [div_eq_iff hχ.ne',he,mul_comm]
  · intro s
    change 0<referenceActivity ν T b s/χ-π ↔ passageTime ν T b (χ*π)<s
    rw [sub_pos,lt_div_iff₀ hχ,mul_comm]
    nth_rw 1 [← he]
    exact (referenceActivity_strictMono hν (hb.trans hT)).lt_iff_lt

/-- 15.14.17; L45. P: fixed held target T, rate nu and read time t, positive
fixed unit chi; only the entering activity varies. PF1.6's derivative is exactly
e^(-nu*t)/chi>0, and every finite positive entering increment raises the read. -/
@[clause "15.14" 17]
theorem result_15_14_start_direction_L45 (ν T b t χ : ℝ) (hχ : 0<χ) :
    HasDerivAt (fun z ↦ referenceActivity ν T z t/χ) (Real.exp (-ν*t)/χ) b ∧
    0<Real.exp (-ν*t)/χ ∧
    ∀ d, 0<d → 0<referenceActivity ν T (b+d) t/χ-referenceActivity ν T b t/χ := by
  refine ⟨?_,div_pos (Real.exp_pos _) hχ,?_⟩
  · simpa only [referenceActivity,id_eq,one_mul] using
      ((((hasDerivAt_id b).sub_const T).mul_const (Real.exp (-ν*t))).const_add T).div_const χ
  · intro d hd
    have he : referenceActivity ν T (b+d) t/χ-referenceActivity ν T b t/χ = d*Real.exp (-ν*t)/χ := by
      unfold referenceActivity
      ring
    rw [he]
    exact div_pos (mul_pos hd (Real.exp_pos _)) hχ

/-- 15.14.18; L45. P: fixed start b and positive read time t in PF1.6's held
comparison. E: positive nu and chi. The complete-target derivative is exactly
(1-e^(-nu*t))/chi>0 and every positive target increment raises the read; source
PF1.2, rather than a word label, determines the sign of such a target change. -/
@[clause "15.14" 18]
theorem result_15_14_target_direction_L45 (ν T b t χ : ℝ)
    (hν : 0<ν) (ht : 0<t) (hχ : 0<χ) :
    HasDerivAt (fun z ↦ referenceActivity ν z b t/χ) ((1-Real.exp (-ν*t))/χ) T ∧
    0<(1-Real.exp (-ν*t))/χ ∧
    ∀ d, 0<d → 0<referenceActivity ν (T+d) b t/χ-referenceActivity ν T b t/χ := by
  have he : 0<1-Real.exp (-ν*t) := by
    have hh := Real.exp_lt_one_iff.mpr (show -ν*t<0 by nlinarith)
    linarith
  refine ⟨?_,div_pos he hχ,?_⟩
  · convert ((hasDerivAt_id T).add (((hasDerivAt_const T b).sub (hasDerivAt_id T)).mul_const (Real.exp (-ν*t)))).div_const χ using 1
    · funext z
      simp only [referenceActivity,Pi.add_apply,Pi.sub_apply,id_eq]
    · ring
  · intro d hd
    have hh : referenceActivity ν (T+d) b t/χ-referenceActivity ν T b t/χ = d*(1-Real.exp (-ν*t))/χ := by
      unfold referenceActivity
      ring
    rw [hh]
    exact div_pos (mul_pos hd he) hχ

/-- 15.14.15; L45. P: an admitted instance I, its complete physical state s,
current input u and focus q. E: admission A and physical nonnegative activity
and traces hs. The full I--III/D4 pointwise zero-drift test includes the solved
positive-activity row, the undivided zero-activity row, settled traces and every
value element/horizon. Compatible native clocks and returns are still required
for a stationary trajectory; existence or attraction is not asserted. -/
@[clause "15.14" 15]
theorem result_15_14_pointwise_balance_L45 {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (I : EquationInstance N n T Λ J) (A : InstanceAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (hs : PhysicalMindState s) :
    (assembledDrift I.drift u q s = 0 ↔
      (∀ i, mindActivity s i = normalizedTarget I.activity.σ I.activity.g
        (assembledInputs I.drift u q s) i) ∧
      (∀ i l, mindTrace s i l = mindActivity s i) ∧
      (∀ i, (0 < mindActivity s i → ∀ j, mindRelation s i j =
        ((1-I.β)*I.drift.drive (u i) (q i) (mindValue s i)+I.β*mindActivity s i) /
          (I.β*mindActivity s i+(1-I.β)*presenceLoad I.drift s)*I.presence (mindTrace s j)) ∧
        (mindActivity s i = 0 → ∀ j, I.presence (mindTrace s j)*
          (I.drift.drive (u i) (q i) (mindValue s i)-∑ l,mindRelation s i l*mindActivity s l)=0)) ∧
      (∀ i b a, I.presence (mindTrace s i)*I.response
        (fun b' ↦ I.drift.reward u b'-∑ j,I.presence (mindTrace s j)/I.τ a*mindValue s j b' a) b=0)) := by
  have hL : 0 ≤ presenceLoad I.drift s := by
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (A.presence_nonnegative _ (hs.2 i)) (hs.1 i)
  rw [drift_zero_iff A]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_left
  intro _
  constructor
  · intro h i
    constructor
    · intro hx
      exact (active_row_balance I.drift u q s i A.binding_positive A.binding_lt_one hx hL).mp (h i)
    · intro hx j
      have hh := h i j
      have hb : 1-I.β ≠ 0 := by linarith [A.binding_lt_one]
      change (1-I.β)*I.presence (mindTrace s j)*
        (I.drift.drive (u i) (q i) (mindValue s i)-∑ l,mindRelation s i l*mindActivity s l)+
        I.β*mindActivity s i*(I.presence (mindTrace s j)-mindRelation s i j)=0 at hh
      simpa only [hx,mul_zero,zero_mul,add_zero,mul_assoc,mul_eq_zero_iff_left hb] using hh
  · intro h i
    by_cases hx : 0 < mindActivity s i
    · exact (active_row_balance I.drift u q s i A.binding_positive A.binding_lt_one hx hL).mpr ((h i).1 hx)
    · have hz : mindActivity s i=0 := le_antisymm (not_lt.mp hx) (hs.1 i)
      intro j
      change (1-I.β)*I.presence (mindTrace s j)*
        (I.drift.drive (u i) (q i) (mindValue s i)-∑ l,mindRelation s i l*mindActivity s l)+
        I.β*mindActivity s i*(I.presence (mindTrace s j)-mindRelation s i j)=0
      simp only [hz,mul_zero,zero_mul,add_zero,mul_assoc,(h i).2 hz j]

end
end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

/-- 15.14; L45, a restricted native read/report transfer. P: the original
experiment, its whole-horizon coefficient box and comparison, labels and
path-indexed slot. Pre-window margins start at that slot’s actual release,
so earlier checking/work acts and their returns are retained.
E: all-mode coefficient score control on the computed activity corridor,
uniform release bounds on B.stream, whole-output margins, cardinal calibration
and deterministic read-window bounds. The own-noise event, actual report and
its time are derived. This uses stronger uniform controls than the source's
general paid timing/report certificates, so it is entry-only, not clause 19. -/
@[clause "15.14"]
theorem result_15_14_report_transfer_L45
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (B : OwnBox E H) (C : LoadComparison B) (hH : H ≤ E.horizon)
    (k : Ω → ℕ) (on w : Fin N) (band : Set (Fin N)) (ell : Fin N → ℝ)
    (score error : ℝ → Fin N → ℝ) (L U χ d low high π : ℝ)
    (hχ : 0 < χ) (hL : 0 ≤ L) (hLU : L ≤ U) (hU : U ≤ H)
    (read_bound : ∀ s0 ∈ B.starts, ∀ s : PhysicalState N n T Λ,
      InCorridorBox s0.val B.X B.Xr B.ρW B.ρv s.val →
      ∀ t ∈ Icc (0 : ℝ) H,
      (∀ i, |mindActivity s.val i-C.reference i t| ≤ C.activityError i t) → ∀ j,
      |E.mind.reads.output (physicalReadState j s)-score t j| ≤ error t j)
    (release : ∀ ω ∈ B.stream,
      ((E.supportHistory ω).native H false).release (k ω) ∈ Icc (0 : ℝ) U)
    (before : ∀ ω ∈ B.stream, ∀ t ∈ Ico (0 : ℝ) L,
      ((E.supportHistory ω).native H false).release (k ω) ≤ t →
      ∀ j, E.mind.reads.outputs j=true →
      score t j+error t j < E.mind.reads.actionBar)
    (hw : E.mind.reads.outputs w=true)
    (qualifies : E.mind.reads.actionBar ≤ score U w-error U w)
    (outside : ∀ t ∈ Icc L U, ∀ j, E.mind.reads.outputs j=true → j ∉ band →
      score t j+error t j < E.mind.reads.actionBar ∨
      ∃ i ∈ band, E.mind.reads.outputs i=true ∧
        score t j+error t j < score t i-error t i)
    (bridge : ∀ ω ∈ B.stream, ∀ t ∈ Icc L U, ∀ j ∈ band,
      E.supportRecord H false (k ω) ω=(t,Sum.inl j) →
      |ell j-(E.supportHistory ω).x t on/χ| ≤ d)
    (low_bound : ∀ t ∈ Icc L U, low ≤ (C.reference on t-C.activityError on t)/χ)
    (high_bound : ∀ t ∈ Icc L U, (C.reference on t+C.activityError on t)/χ ≤ high)
    (labels : ∀ j ∈ band, ell j ∈ Icc (0 : ℝ) 1) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ B.stream ∧
      1-B.errorProbability ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, ∃ t ∈ Icc L U, ∃ j ∈ band,
        E.supportRecord H false (k ω) ω=(t,Sum.inl j) ∧
        |(E.supportHistory ω).x t on/χ-C.reference on t/χ| ≤ C.activityError on t/χ ∧
        max 0 (low-d) ≤ ell j ∧ ell j ≤ min 1 (high+d) ∧
        (π < max 0 (low-d) → π < ell j) ∧
        (min 1 (high+d) < π → ell j < π) := by
  obtain ⟨good,hgm,hsub,hmass,hg⟩ := B.event hH
  refine ⟨good,hgm,hsub,hmass,?_⟩
  intro ω hω
  let G := E.supportHistory ω
  let S := (G.native H false).search (k ω)
  have hr := release ω (hsub hω)
  have hs : ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
      |G.reads.scores false (G.realPath t) i-score t i| ≤ error t i := by
    intro t ht i
    exact read_bound _ (B.start_mem ω (hsub hω)) (G.realPath t)
      ((hg ω hω).2 t ht).1 t ht
      (fun j ↦ C.path_error (hg ω hω).1 (hsub hω)
        (fun s hs ↦ ((hg ω hω).2 s hs).1)
        (fun s hs c ↦ (((hg ω hω).2 s hs).2 c).le) ht j) i
  have guard : ∀ t i, G.reads.guards false (G.realPath t) i =
      if E.mind.reads.outputs i then G.reads.scores false (G.realPath t) i-E.mind.reads.actionBar else -1 := by
    intros; rfl
  have hqU : 0 ≤ G.reads.guards false (G.realPath U) w := by
    rw [guard,ite_eq_left hw]
    have hh := (abs_le.mp (hs U ⟨hL.trans hLU,hU⟩ w)).1
    linarith
  obtain ⟨t,j,hit,htU⟩ := native_qualified_by S ⟨hr.2,hU⟩ w hqU
  have ha := S.attained t j hit
  have ht0 : 0 ≤ t := hr.1.trans ha.1
  have hLhit : L ≤ t := by
    by_contra hn
    have hq := ha.2.2
    rw [guard] at hq
    split_ifs at hq with hj
    · have hh := (abs_le.mp (hs t ⟨ht0,ha.2.1⟩ j)).2
      linarith [before ω (hsub hω) t ⟨ht0,not_le.mp hn⟩ ha.1 j hj]
    · norm_num at hq
  have ht : t ∈ Icc L U := ⟨hLhit,htU⟩
  have hjout : E.mind.reads.outputs j=true := by
    have hq := ha.2.2
    rw [guard] at hq
    split_ifs at hq with hj
    · exact hj
    · norm_num at hq
  have hjband : j ∈ band := by
    by_contra hn
    have hq := ha.2.2
    rw [guard,ite_eq_left hjout] at hq
    have huj := (abs_le.mp (hs t ⟨ht0,ha.2.1⟩ j)).2
    rcases outside t ht j hjout hn with h | ⟨i,_,hiout,hi⟩
    · linarith
    · have hli := (abs_le.mp (hs t ⟨ht0,ha.2.1⟩ i)).1
      have hqi : 0 ≤ G.reads.guards false (G.realPath t) i := by
        rw [guard,ite_eq_left hiout]
        linarith
      have hm := S.maximal t j hit i hqi
      linarith
  have hrecord : E.supportRecord H false (k ω) ω=(t,Sum.inl j) :=
    (E.support_record_event_iff H false (k ω) ω t j).mpr hit
  have hx := C.path_error (hg ω hω).1 (hsub hω)
    (fun s hs ↦ ((hg ω hω).2 s hs).1)
    (fun s hs c ↦ (((hg ω hω).2 s hs).2 c).le) ⟨ht0,ha.2.1⟩ on
  have hrx := Judgment.read_of_enclosure hχ hx
  have hrep := abs_le.mp (bridge ω (hsub hω) t ht j hjband hrecord)
  have hrange : low ≤ G.x t on/χ ∧ G.x t on/χ ≤ high := by
    have hh := abs_le.mp hrx
    have hlo := low_bound t ht
    have hhi := high_bound t ht
    rw [sub_div] at hlo
    rw [add_div] at hhi
    constructor <;> linarith
  have hlo : max 0 (low-d) ≤ ell j := max_le (labels j hjband).1 (by linarith [hrange.1,hrep.1])
  have hhi : ell j ≤ min 1 (high+d) := le_min (labels j hjband).2 (by linarith [hrange.2,hrep.2])
  exact ⟨t,ht,j,hjband,hrecord,hrx,hlo,hhi,fun h ↦ h.trans_le hlo,fun h ↦ hhi.trans_lt h⟩

end
end MindFormal

namespace MindFormal
noncomputable section
open MeasureTheory Set
open scoped NNReal BigOperators
/-- 15.14.19; L45. P: original E,H,B,C, numerical slot k, event thought on,
report labels/band, independently computed full-state score bounds and window,
fixed cardinal unit chi, error d, low/high read bounds, completion frequency pi,
and measurable successful timing/calibration controls A with their paid failure eA.
E: hH,hA,massA and the source's arbitrary-state read_bound, released clock,
all-output before/qualification/exclusion margins, independent cardinal bridge,
and reference-window/range bounds. A asserts these primitive controls, never a
native report or chance. The original own-noise box is intersected with A by
updating the existing certificate; no new interface is defined. The report and
its time, all-time activity error, clipped interval and both strict signs are
derived with the combined finite exponential run/timing/calibration bill. The all-ChronologicalHistory coefficient envelopes make this an entry-only sufficient corner; L55 supplies the reachable-history repair. -/
@[clause "15.14"]
theorem result_15_14_paid_report_L45
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (B : OwnBox E H) (C : LoadComparison B) (hH : H ≤ E.horizon)
    (A : Set Ω) (hA : MeasurableSet A) (eA : ℝ)
    (massA : 1-eA ≤ E.ground.μ.real A)
    (k : Ω → ℕ) (on w : Fin N) (band : Set (Fin N)) (ell : Fin N → ℝ)
    (score error : ℝ → Fin N → ℝ) (L U χ d low high π : ℝ)
    (hχ : 0 < χ) (hL : 0 ≤ L) (hLU : L ≤ U) (hU : U ≤ H)
    (read_bound : ∀ s0 ∈ B.starts, ∀ s : PhysicalState N n T Λ,
      InCorridorBox s0.val B.X B.Xr B.ρW B.ρv s.val →
      ∀ t ∈ Icc (0 : ℝ) H,
      (∀ i, |mindActivity s.val i-C.reference i t| ≤ C.activityError i t) → ∀ j,
      |E.mind.reads.output (physicalReadState j s)-score t j| ≤ error t j)
    (release : ∀ ω ∈ B.stream ∩ A,
      ((E.supportHistory ω).native H false).release (k ω) ∈ Icc (0 : ℝ) U)
    (before : ∀ ω ∈ B.stream ∩ A, ∀ t ∈ Ico (0 : ℝ) L,
      ((E.supportHistory ω).native H false).release (k ω) ≤ t →
      ∀ j, E.mind.reads.outputs j=true →
      score t j+error t j < E.mind.reads.actionBar)
    (hw : E.mind.reads.outputs w=true)
    (qualifies : E.mind.reads.actionBar ≤ score U w-error U w)
    (outside : ∀ t ∈ Icc L U, ∀ j, E.mind.reads.outputs j=true → j ∉ band →
      score t j+error t j < E.mind.reads.actionBar ∨
      ∃ i ∈ band, E.mind.reads.outputs i=true ∧
        score t j+error t j < score t i-error t i)
    (bridge : ∀ ω ∈ B.stream ∩ A, ∀ t ∈ Icc L U, ∀ j ∈ band,
      E.supportRecord H false (k ω) ω=(t,Sum.inl j) →
      |ell j-(E.supportHistory ω).x t on/χ| ≤ d)
    (low_bound : ∀ t ∈ Icc L U, low ≤ (C.reference on t-C.activityError on t)/χ)
    (high_bound : ∀ t ∈ Icc L U, (C.reference on t+C.activityError on t)/χ ≤ high)
    (labels : ∀ j ∈ band, ell j ∈ Icc (0 : ℝ) 1) :
    let ε := min 1 (B.failure+eA+
      ∑ c ∈ Finset.univ.filter (fun c ↦ B.loading c ≠ 0),
        2*Real.exp (-(B.allowance c^2/(2*B.loading c^2*H))))
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ B.stream ∩ A ∧
      1-ε ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, ∃ t ∈ Icc L U, ∃ j ∈ band,
        E.supportRecord H false (k ω) ω=(t,Sum.inl j) ∧
        |(E.supportHistory ω).x t on/χ-C.reference on t/χ| ≤ C.activityError on t/χ ∧
        max 0 (low-d) ≤ ell j ∧ ell j ≤ min 1 (high+d) ∧
        (π < max 0 (low-d) → π < ell j) ∧
        (min 1 (high+d) < π → ell j < π) := by
  let : IsProbabilityMeasure E.ground.μ := E.ground.probability
  have hbad : E.ground.μ.real Aᶜ ≤ eA := by
    have hc := probReal_add_probReal_compl (μ := E.ground.μ) hA
    linarith
  have hmass : 1-(B.failure+eA) ≤ E.ground.μ.real (B.stream ∩ A) := by
    have hin : B.stream ⊆ (B.stream ∩ A) ∪ Aᶜ := by
      intro ω hω
      by_cases ha : ω ∈ A
      · exact Or.inl ⟨hω,ha⟩
      · exact Or.inr ha
    have hm := (measureReal_mono (μ := E.ground.μ) hin).trans (measureReal_union_le _ _)
    linarith [B.stream_mass]
  let B' : OwnBox E H := { B with
    stream := B.stream ∩ A
    stream_measurable := B.stream_measurable.inter hA
    failure := B.failure+eA
    stream_mass := hmass
    start_mem := fun ω hω ↦ B.start_mem ω hω.1
    world_mem := fun ω hω ↦ B.world_mem ω hω.1 }
  let C' : LoadComparison B' := {
    cells := C.cells
    cut := C.cut
    ordered := C.ordered
    first := C.first
    last := C.last
    load := C.load
    error := C.error
    load_nonneg := C.load_nonneg
    start := C.start
    startError := C.startError
    initial := C.initial
    cellInputs := C.cellInputs
    world_mem := fun ω hω ↦ C.world_mem ω hω.1
    support_bound := C.support_bound }
  exact result_15_14_report_transfer_L45 E H B' C' hH k on w band ell score error
    L U χ d low high π hχ hL hLU hU read_bound release before hw qualifies outside
    bridge low_bound high_bound labels
end
end MindFormal

namespace MindFormal
noncomputable section
open MeasureTheory Set
open scoped NNReal BigOperators
section Population
variable {Ω Prep : Type*} [MeasurableSpace Ω] [MeasurableSpace Prep]
  {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
  (ρ : Measure Prep)
  (E : Prep → StateExperiment Ω N n T Λ J) (H : Prep → ℝ≥0)
  (B : ∀ p, OwnBox (E p) (H p)) (C : ∀ p, LoadComparison (B p))
  (hH : ∀ p, H p ≤ (E p).horizon)
  (A : Prep → Set Ω) (hA : ∀ p, MeasurableSet (A p)) (eA : Prep → ℝ)
  (massA : ∀ p, 1-eA p ≤ (E p).ground.μ.real (A p))
  (k : Prep → Ω → ℕ) (on : Fin N) (w : Prep → Fin N)
  (band : Prep → Set (Fin N)) (ell : Fin N → ℝ)
  (score error : Prep → ℝ → Fin N → ℝ) (L U : Prep → ℝ)
  (χ : ℝ) (d low high π : Prep → ℝ)
  (hχ : 0 < χ) (hL : ∀ p, 0 ≤ L p) (hLU : ∀ p, L p ≤ U p)
  (hU : ∀ p, U p ≤ H p)
  (read_bound : ∀ p, ∀ s0 ∈ (B p).starts, ∀ s : PhysicalState N n T Λ,
    InCorridorBox s0.val (B p).X (B p).Xr (B p).ρW (B p).ρv s.val →
    ∀ t ∈ Icc (0 : ℝ) (H p),
    (∀ i, |mindActivity s.val i-(C p).reference i t| ≤ (C p).activityError i t) → ∀ j,
    |(E p).mind.reads.output (physicalReadState j s)-score p t j| ≤ error p t j)
  (release : ∀ p, ∀ ω ∈ (B p).stream ∩ A p,
    (((E p).supportHistory ω).native (H p) false).release (k p ω) ∈ Icc (0 : ℝ) (U p))
  (before : ∀ p, ∀ ω ∈ (B p).stream ∩ A p, ∀ t ∈ Ico (0 : ℝ) (L p),
    (((E p).supportHistory ω).native (H p) false).release (k p ω) ≤ t →
    ∀ j, (E p).mind.reads.outputs j=true →
    score p t j+error p t j < (E p).mind.reads.actionBar)
  (hw : ∀ p, (E p).mind.reads.outputs (w p)=true)
  (qualifies : ∀ p, (E p).mind.reads.actionBar ≤ score p (U p) (w p)-error p (U p) (w p))
  (outside : ∀ p, ∀ t ∈ Icc (L p) (U p), ∀ j, (E p).mind.reads.outputs j=true → j ∉ band p →
    score p t j+error p t j < (E p).mind.reads.actionBar ∨
    ∃ i ∈ band p, (E p).mind.reads.outputs i=true ∧
      score p t j+error p t j < score p t i-error p t i)
  (bridge : ∀ p, ∀ ω ∈ (B p).stream ∩ A p, ∀ t ∈ Icc (L p) (U p), ∀ j ∈ band p,
    (E p).supportRecord (H p) false (k p ω) ω=(t,Sum.inl j) →
    |ell j-((E p).supportHistory ω).x t on/χ| ≤ d p)
  (low_bound : ∀ p, ∀ t ∈ Icc (L p) (U p),
    low p ≤ ((C p).reference on t-(C p).activityError on t)/χ)
  (high_bound : ∀ p, ∀ t ∈ Icc (L p) (U p),
    ((C p).reference on t+(C p).activityError on t)/χ ≤ high p)
  (labels : ∀ p, ∀ j ∈ band p, ell j ∈ Icc (0 : ℝ) 1)
  (fallback Hdone : Prep → Ω → ℝ)

variable
  (hQmeas : ∀ p, AEStronglyMeasurable ((fun (p : Prep) (ω : Ω) ↦ match ((E p).supportRecord (H p) false (k p ω) ω).2 with | Sum.inl j => ell j | Sum.inr _ => fallback p ω) p) (E p).ground.μ)
  (hQ : ∀ p ω, (fun (p : Prep) (ω : Ω) ↦ match ((E p).supportRecord (H p) false (k p ω) ω).2 with | Sum.inl j => ell j | Sum.inr _ => fallback p ω) p ω ∈ Icc (0 : ℝ) 1)
  (hmean : Integrable (fun p ↦ ∫ ω,(fun (p : Prep) (ω : Ω) ↦ match ((E p).supportRecord (H p) false (k p ω) ω).2 with | Sum.inl j => ell j | Sum.inr _ => fallback p ω) p ω ∂(E p).ground.μ) ρ)
  (hπ : Integrable π ρ)
  (hdone : ∀ p, (∫ ω,Hdone p ω ∂(E p).ground.μ)=π p)
  (hlo : Integrable (fun p ↦ (1-(fun (p : Prep) ↦ min 1 ((B p).failure+eA p+ ∑ c ∈ Finset.univ.filter (fun c ↦ (B p).loading c ≠ 0), 2*Real.exp (-((B p).allowance c^2/(2*(B p).loading c^2*H p))))) p)*(fun (p : Prep) ↦ max 0 (low p-d p)) p-π p) ρ)
  (hhi : Integrable (fun p ↦ (1-(fun (p : Prep) ↦ min 1 ((B p).failure+eA p+ ∑ c ∈ Finset.univ.filter (fun c ↦ (B p).loading c ≠ 0), 2*Real.exp (-((B p).allowance c^2/(2*(B p).loading c^2*H p))))) p)*(fun (p : Prep) ↦ min 1 (high p+d p)) p+(fun (p : Prep) ↦ min 1 ((B p).failure+eA p+ ∑ c ∈ Finset.univ.filter (fun c ↦ (B p).loading c ≠ 0), 2*Real.exp (-((B p).allowance c^2/(2*(B p).loading c^2*H p))))) p-π p) ρ)

include C hH A hA massA on w band score error L U χ hχ hL hLU hU
  read_bound release before hw qualifies outside bridge low_bound high_bound labels
  hQmeas hQ hmean hπ hdone hlo hhi

/-- 15.14.20; L45. P: the declared preparation measure rho (including probability distributions) of all
preparations, each original E and horizon H, full-state/load/score data B,C,
paid timing/calibration controls A,eA, native slot k, on-time thought on,
in-band report candidate w, learned cardinal labels ell, fixed independent chi,
windows L,U and all per-preparation reference/error quantities, arbitrary
bounded failure recording fallback and actual completion indicator Hdone.
E: hH,hA,massA,hchi,hL,hLU,hU,read_bound,release,before,hw,qualifies,outside,
bridge,low_bound,high_bound,labels are the source's primitive complete run and
reporting certificate conditions; hQmeas,hQ,hmean,hpi,hlo,hhi are its measurable
bounded-report/integrability regime; hdone defines the separate conditional
completion statistic pi. Every native report and its conditional enclosure is
derived by the preceding paid transfer, never supplied. Integration retains
all preparations and missed reports and proves PF1.8 and both strict signs. The all-ChronologicalHistory coefficient envelopes make this an entry-only sufficient corner; L55 supplies the reachable-history repair. -/
@[clause "15.14"]
theorem result_15_14_population_bounds_L45 :
    (∫ p,(1-(fun (p : Prep) ↦ min 1 ((B p).failure+eA p+ ∑ c ∈ Finset.univ.filter (fun c ↦ (B p).loading c ≠ 0), 2*Real.exp (-((B p).allowance c^2/(2*(B p).loading c^2*H p))))) p)*(fun (p : Prep) ↦ max 0 (low p-d p)) p-π p ∂ρ) ≤ ((∫ p,(∫ ω,(fun (p : Prep) (ω : Ω) ↦ match ((E p).supportRecord (H p) false (k p ω) ω).2 with | Sum.inl j => ell j | Sum.inr _ => fallback p ω) p ω ∂(E p).ground.μ) ∂ρ)- ∫ p,(∫ ω,Hdone p ω ∂(E p).ground.μ) ∂ρ) ∧
    ((∫ p,(∫ ω,(fun (p : Prep) (ω : Ω) ↦ match ((E p).supportRecord (H p) false (k p ω) ω).2 with | Sum.inl j => ell j | Sum.inr _ => fallback p ω) p ω ∂(E p).ground.μ) ∂ρ)- ∫ p,(∫ ω,Hdone p ω ∂(E p).ground.μ) ∂ρ) ≤ (∫ p,(1-(fun (p : Prep) ↦ min 1 ((B p).failure+eA p+ ∑ c ∈ Finset.univ.filter (fun c ↦ (B p).loading c ≠ 0), 2*Real.exp (-((B p).allowance c^2/(2*(B p).loading c^2*H p))))) p)*(fun (p : Prep) ↦ min 1 (high p+d p)) p+(fun (p : Prep) ↦ min 1 ((B p).failure+eA p+ ∑ c ∈ Finset.univ.filter (fun c ↦ (B p).loading c ≠ 0), 2*Real.exp (-((B p).allowance c^2/(2*(B p).loading c^2*H p))))) p-π p ∂ρ) ∧
    (0 < (∫ p,(1-(fun (p : Prep) ↦ min 1 ((B p).failure+eA p+ ∑ c ∈ Finset.univ.filter (fun c ↦ (B p).loading c ≠ 0), 2*Real.exp (-((B p).allowance c^2/(2*(B p).loading c^2*H p))))) p)*(fun (p : Prep) ↦ max 0 (low p-d p)) p-π p ∂ρ) → 0 < ((∫ p,(∫ ω,(fun (p : Prep) (ω : Ω) ↦ match ((E p).supportRecord (H p) false (k p ω) ω).2 with | Sum.inl j => ell j | Sum.inr _ => fallback p ω) p ω ∂(E p).ground.μ) ∂ρ)- ∫ p,(∫ ω,Hdone p ω ∂(E p).ground.μ) ∂ρ)) ∧
    ((∫ p,(1-(fun (p : Prep) ↦ min 1 ((B p).failure+eA p+ ∑ c ∈ Finset.univ.filter (fun c ↦ (B p).loading c ≠ 0), 2*Real.exp (-((B p).allowance c^2/(2*(B p).loading c^2*H p))))) p)*(fun (p : Prep) ↦ min 1 (high p+d p)) p+(fun (p : Prep) ↦ min 1 ((B p).failure+eA p+ ∑ c ∈ Finset.univ.filter (fun c ↦ (B p).loading c ≠ 0), 2*Real.exp (-((B p).allowance c^2/(2*(B p).loading c^2*H p))))) p-π p ∂ρ) < 0 → ((∫ p,(∫ ω,(fun (p : Prep) (ω : Ω) ↦ match ((E p).supportRecord (H p) false (k p ω) ω).2 with | Sum.inl j => ell j | Sum.inr _ => fallback p ω) p ω ∂(E p).ground.μ) ∂ρ)- ∫ p,(∫ ω,Hdone p ω ∂(E p).ground.μ) ∂ρ) < 0) := by
  have bounded_mean (μ : Measure Ω) [IsProbabilityMeasure μ]
      (Q : Ω → ℝ) (hQi : Integrable Q μ) (hQ : ∀ ω, Q ω ∈ Icc (0 : ℝ) 1)
      (good : Set Ω) (hm : MeasurableSet good) (ε low high : ℝ)
      (hmass : 1-ε ≤ μ.real good) (hL : 0 ≤ low) (hU : high ≤ 1)
      (hgood : ∀ ω ∈ good, Q ω ∈ Icc low high) :
      (1-ε)*low ≤ ∫ ω,Q ω ∂μ ∧ (∫ ω,Q ω ∂μ) ≤ (1-ε)*high+ε := by
    have hsplit := integral_add_compl hm hQi
    have hcompl := probReal_add_probReal_compl (μ := μ) hm
    have hbad : μ.real goodᶜ ≤ ε := by linarith
    have hlo : μ.real good * low ≤ ∫ ω in good,Q ω ∂μ := by
      rw [← smul_eq_mul,← setIntegral_const]
      exact setIntegral_mono_on (integrable_const _) hQi.integrableOn hm
        (fun ω hω ↦ (hgood ω hω).1)
    have hhi : (∫ ω in good,Q ω ∂μ) ≤ μ.real good * high := by
      rw [← smul_eq_mul,← setIntegral_const]
      exact setIntegral_mono_on hQi.integrableOn (integrable_const _) hm
        (fun ω hω ↦ (hgood ω hω).2)
    have hb0 : 0 ≤ ∫ ω in goodᶜ,Q ω ∂μ := integral_nonneg (fun ω ↦ (hQ ω).1)
    have hb1 : (∫ ω in goodᶜ,Q ω ∂μ) ≤ μ.real goodᶜ := by
      have hi := setIntegral_mono_on hQi.integrableOn (integrable_const (1 : ℝ)) hm.compl
        (fun ω _ ↦ (hQ ω).2)
      simpa only [setIntegral_const,smul_eq_mul,mul_one] using hi
    constructor
    · have hmul := mul_le_mul_of_nonneg_right hmass hL
      linarith
    · have hmul := mul_le_mul_of_nonneg_right hbad (sub_nonneg.mpr hU)
      nlinarith
  have hp (p : Prep) : (1-(fun (p : Prep) ↦ min 1 ((B p).failure+eA p+ ∑ c ∈ Finset.univ.filter (fun c ↦ (B p).loading c ≠ 0), 2*Real.exp (-((B p).allowance c^2/(2*(B p).loading c^2*H p))))) p)*(fun (p : Prep) ↦ max 0 (low p-d p)) p ≤ ∫ ω,(fun (p : Prep) (ω : Ω) ↦ match ((E p).supportRecord (H p) false (k p ω) ω).2 with | Sum.inl j => ell j | Sum.inr _ => fallback p ω) p ω ∂(E p).ground.μ ∧
      (∫ ω,(fun (p : Prep) (ω : Ω) ↦ match ((E p).supportRecord (H p) false (k p ω) ω).2 with | Sum.inl j => ell j | Sum.inr _ => fallback p ω) p ω ∂(E p).ground.μ) ≤ (1-(fun (p : Prep) ↦ min 1 ((B p).failure+eA p+ ∑ c ∈ Finset.univ.filter (fun c ↦ (B p).loading c ≠ 0), 2*Real.exp (-((B p).allowance c^2/(2*(B p).loading c^2*H p))))) p)*(fun (p : Prep) ↦ min 1 (high p+d p)) p+(fun (p : Prep) ↦ min 1 ((B p).failure+eA p+ ∑ c ∈ Finset.univ.filter (fun c ↦ (B p).loading c ≠ 0), 2*Real.exp (-((B p).allowance c^2/(2*(B p).loading c^2*H p))))) p := by
    let : IsProbabilityMeasure (E p).ground.μ := (E p).ground.probability
    obtain ⟨good,hm,_,hmass,hg⟩ := result_15_14_paid_report_L45 (E p) (H p) (B p) (C p)
      (hH p) (A p) (hA p) (eA p) (massA p) (k p) on (w p) (band p) ell
      (score p) (error p) (L p) (U p) χ (d p) (low p) (high p) (π p)
      hχ (hL p) (hLU p) (hU p) (read_bound p) (release p) (before p) (hw p)
      (qualifies p) (outside p) (bridge p) (low_bound p) (high_bound p) (labels p)
    have hQi : Integrable ((fun (p : Prep) (ω : Ω) ↦ match ((E p).supportRecord (H p) false (k p ω) ω).2 with | Sum.inl j => ell j | Sum.inr _ => fallback p ω) p) (E p).ground.μ :=
      (integrable_const (1 : ℝ)).mono' (hQmeas p) (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs,abs_of_nonneg (hQ p ω).1]
        exact (hQ p ω).2)
    apply bounded_mean (E p).ground.μ ((fun (p : Prep) (ω : Ω) ↦ match ((E p).supportRecord (H p) false (k p ω) ω).2 with | Sum.inl j => ell j | Sum.inr _ => fallback p ω) p) hQi (hQ p) good hm
      ((fun (p : Prep) ↦ min 1 ((B p).failure+eA p+ ∑ c ∈ Finset.univ.filter (fun c ↦ (B p).loading c ≠ 0), 2*Real.exp (-((B p).allowance c^2/(2*(B p).loading c^2*H p))))) p) ((fun (p : Prep) ↦ max 0 (low p-d p)) p) ((fun (p : Prep) ↦ min 1 (high p+d p)) p) hmass (le_max_left _ _) (min_le_left _ _)
    intro ω hω
    obtain ⟨t,_,j,_,he,_,hl,hu,_,_⟩ := hg ω hω
    have hq : (fun (p : Prep) (ω : Ω) ↦ match ((E p).supportRecord (H p) false (k p ω) ω).2 with | Sum.inl j => ell j | Sum.inr _ => fallback p ω) p ω=ell j := by
      change (match ((E p).supportRecord (H p) false (k p ω) ω).2 with
        | Sum.inl j => ell j | Sum.inr _ => fallback p ω)=ell j
      rw [he]
    rw [hq]
    exact ⟨hl,hu⟩
  have hid : (fun p ↦ ∫ ω,Hdone p ω ∂(E p).ground.μ)=π := funext hdone
  have hl := integral_mono hlo (hmean.sub hπ)
    (fun p ↦ sub_le_sub_right (hp p).1 (π p))
  have hu := integral_mono (hmean.sub hπ) hhi
    (fun p ↦ sub_le_sub_right (hp p).2 (π p))
  simp only [Pi.sub_apply] at hl hu
  rw [integral_sub hmean hπ] at hl hu
  rw [hid]
  exact ⟨hl,hu,fun h ↦ h.trans_le hl,fun h ↦ hu.trans_lt h⟩

/-- 15.14.1; L45. Under exactly the full primitive preparation, run,
cardinal-report and population conditions just named, hpositive is the source's
strict PF1.8 lower bound computed from the complete plan/delay comparison.
The measured mean native percentage exceeds the independently observed same-
deadline completion frequency. No native answer, conditional chance or mean
report is supplied, and the result ranges over the whole declared population. The all-ChronologicalHistory coefficient envelopes make this an entry-only sufficient corner; L55 supplies the reachable-history repair. -/
@[clause "15.14"]
theorem result_15_14_population_overestimate_L45
    (hpositive : 0 < ∫ p,(1-(fun (p : Prep) ↦ min 1 ((B p).failure+eA p+ ∑ c ∈ Finset.univ.filter (fun c ↦ (B p).loading c ≠ 0), 2*Real.exp (-((B p).allowance c^2/(2*(B p).loading c^2*H p))))) p)*(fun (p : Prep) ↦ max 0 (low p-d p)) p-π p ∂ρ) : 0 < ((∫ p,(∫ ω,(fun (p : Prep) (ω : Ω) ↦ match ((E p).supportRecord (H p) false (k p ω) ω).2 with | Sum.inl j => ell j | Sum.inr _ => fallback p ω) p ω ∂(E p).ground.μ) ∂ρ)- ∫ p,(∫ ω,Hdone p ω ∂(E p).ground.μ) ∂ρ) := by
  exact (result_15_14_population_bounds_L45 ρ E H B C hH A hA eA massA k on w band ell
    score error L U χ d low high π hχ hL hLU hU read_bound release before hw qualifies
    outside bridge low_bound high_bound labels fallback Hdone hQmeas hQ hmean hπ hdone hlo hhi).2.2.1 hpositive

/-- 15.14.6; L45. The same complete source controls are evaluated for the
outside-view preparation and its actual corrected completion statistic pi;
hcorrect is the PF1.8 upper bound after the PF1.4 total correction, all remaining
fields, finite response and report errors. The native population gap is nonpositive.
The fixed cardinal unit is unchanged and no old-frequency equality is assumed. The all-ChronologicalHistory coefficient envelopes make this an entry-only sufficient corner; L55 supplies the reachable-history repair. -/
@[clause "15.14"]
theorem result_15_14_population_correction_L45
    (hcorrect : (∫ p,(1-(fun (p : Prep) ↦ min 1 ((B p).failure+eA p+ ∑ c ∈ Finset.univ.filter (fun c ↦ (B p).loading c ≠ 0), 2*Real.exp (-((B p).allowance c^2/(2*(B p).loading c^2*H p))))) p)*(fun (p : Prep) ↦ min 1 (high p+d p)) p+(fun (p : Prep) ↦ min 1 ((B p).failure+eA p+ ∑ c ∈ Finset.univ.filter (fun c ↦ (B p).loading c ≠ 0), 2*Real.exp (-((B p).allowance c^2/(2*(B p).loading c^2*H p))))) p-π p ∂ρ) ≤ 0) : ((∫ p,(∫ ω,(fun (p : Prep) (ω : Ω) ↦ match ((E p).supportRecord (H p) false (k p ω) ω).2 with | Sum.inl j => ell j | Sum.inr _ => fallback p ω) p ω ∂(E p).ground.μ) ∂ρ)- ∫ p,(∫ ω,Hdone p ω ∂(E p).ground.μ) ∂ρ) ≤ 0 := by
  exact (result_15_14_population_bounds_L45 ρ E H B C hH A hA eA massA k on w band ell
    score error L U χ d low high π hχ hL hLU hU read_bound release before hw qualifies
    outside bridge low_bound high_bound labels fallback Hdone hQmeas hQ hmean hπ hdone hlo hhi).2.1.trans hcorrect
end Population
end
end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000 in
-- Elaborate the full raw application family and its probability integrals.
/-- 15.14: PF1.7 uses coefficient and support bounds only on the original reachable act history,
uniformly over the physical box and focus modes. It derives the common innovation/closure event,
whole-window piecewise activity bound, actual native report and clipped label/individual signs.
Multiple eligible labels inside the reporting band are allowed.
P: Ω, l55_inst1, N, n, T, Λ, J,
l55_inst4, l55_inst5, l55_inst6, E, H, stream, failure, X, Xr, rw, rv, KW, Kv, bx, bW, bv, lam,
allowance, loading, cells, cut, load, loadError, start, startError, slot, on, w, band, ell,
score, scoreError, L, U, χ, d, low, high, π.
E: hH, hstream, hmass, ha, hax, haW, hav, htrace,
htrace0, hrate, hKW, hKv, relation, value, amplitude, hcloseW, hclosev, hclosex, ordered, first,
last, hload, hinitial, support, hχ, hL, hLU, hU, read, release, before, hw, qualifies, outside,
bridge, low_bound, high_bound, labels.
All implicit type/measure/finiteness instances are P.
Inner local read moduli, reference envelope/margin, template-tail comparison and preparation-law
identification conditions are E; their queried observables, windows, labels and laws are P. No
U. -/
@[clause "15.14" 19]
theorem result_15_14_reachable_report_L55
    {Ω : Type*}
    [l55_inst1 : MeasurableSpace Ω]
    {N n : ℕ}
    {T Λ J : Type*}
    [l55_inst4 : Fintype T]
    [l55_inst5 : Fintype Λ]
    [l55_inst6 : Fintype J]
    (E : StateExperiment Ω N n T Λ J)
    (H : ℝ≥0)
    (hH : H ≤ E.horizon)
    (stream : Set Ω)
    (hstream : MeasurableSet stream)
    (failure : ℝ)
    (hmass : 1-failure ≤ E.ground.μ.real stream)
    (X Xr rw rv KW Kv bx bW bv lam : ℝ)
    (allowance loading : CoordinateIndex (Fin N) n T Λ → ℝ)
    (ha : ∀ c, 0 < allowance c)
    (hax : ∀ i, allowance (.inr (.inl i)) ≤ bx)
    (haW : ∀ i j, allowance (.inl (i,j)) ≤ bW)
    (hav : ∀ i b a, allowance (.inr (.inr (.inl (i,b,a)))) ≤ bv)
    (htrace : X ≤ Xr)
    (htrace0 : ∀ ω ∈ stream, ∀ i l, mindTrace (E.start.state ω).val i l ≤ Xr)
    (hrate : ∀ l, E.mind.drift.rate l ≤ lam)
    (hKW : 0 ≤ KW)
    (hKv : 0 ≤ Kv)
    (relation : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) H, ∀ s,
      InCorridorBox (E.start.state ω).val X Xr rw rv s → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i j,
      |assembledDrift E.mind.drift ((E.supportHistory ω).input t) q s (.inl (i,j))| ≤ KW)
    (value : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) H, ∀ s,
      InCorridorBox (E.start.state ω).val X Xr rw rv s → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i b a,
      |assembledDrift E.mind.drift ((E.supportHistory ω).input t) q s
        (.inr (.inr (.inl (i,b,a))))| ≤ Kv)
    (amplitude : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) H, ∀ s,
      PhysicalMindState s → InCorridorBox (E.start.state ω).val X Xr rw rv s →
      ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ c,
      ∑ j, (E.mind.amplitude (s,(E.supportHistory ω).input t,q) c j)^2 ≤ loading c^2)
    (hcloseW : KW*H+bW < rw)
    (hclosev : Kv*H+bv < rv)
    (hclosex : ∀ ω ∈ stream, ∀ i,
      max (mindActivity (E.start.state ω).val i) (1-E.mind.drift.activity.g)+2*bx ≤ X)
    (cells : ℕ)
    (cut : ℕ → ℝ)
    (ordered : Monotone cut)
    (first : cut 0=0)
    (last : cut cells=H)
    (load loadError : ℕ → Fin N → ℝ)
    (hload : ∀ k i, 0 ≤ load k i)
    (start startError : Fin N → ℝ)
    (hinitial : ∀ ω ∈ stream, ∀ i, |mindActivity (E.start.state ω).val i-start i| ≤ startError i)
    (support : ∀ ω ∈ stream, ∀ k < cells, ∀ t ∈ Ioo (cut k) (cut (k+1)),
      ∀ s, InCorridorBox (E.start.state ω).val X Xr rw rv s → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i,
      |assembledInputs E.mind.drift ((E.supportHistory ω).input t) q s i-load k i| ≤ loadError k i)
    (slot : Ω → ℕ)
    (on w : Fin N)
    (band : Set (Fin N))
    (ell : Fin N → ℝ)
    (score scoreError : ℝ → Fin N → ℝ)
    (L U χ d low high π : ℝ)
    (hχ : 0 < χ)
    (hL : 0 ≤ L)
    (hLU : L ≤ U)
    (hU : U ≤ H)
    (read : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) H, ∀ s : PhysicalState N n T Λ,
      InCorridorBox (E.start.state ω).val X Xr rw rv s.val → ∀ j,
      |E.mind.reads.output (physicalReadState j s)-score t j| ≤ scoreError t j)
    (release : ∀ ω ∈ stream, ((E.supportHistory ω).native H false).release (slot ω) ∈ Icc (0 : ℝ) U)
    (before : ∀ ω ∈ stream, ∀ t ∈ Ico (0 : ℝ) L,
      ((E.supportHistory ω).native H false).release (slot ω) ≤ t → ∀ j,
      E.mind.reads.outputs j=true → score t j+scoreError t j < E.mind.reads.actionBar)
    (hw : E.mind.reads.outputs w=true)
    (qualifies : E.mind.reads.actionBar ≤ score U w-scoreError U w)
    (outside : ∀ t ∈ Icc L U, ∀ j, E.mind.reads.outputs j=true → j ∉ band →
      score t j+scoreError t j < E.mind.reads.actionBar ∨
      ∃ i ∈ band, E.mind.reads.outputs i=true ∧ score t j+scoreError t j < score t i-scoreError t i)
    (bridge : ∀ ω ∈ stream, ∀ t ∈ Icc L U, ∀ j ∈ band,
      E.supportRecord H false (slot ω) ω=(t,Sum.inl j) →
      |ell j-(E.supportHistory ω).x t on/χ| ≤ d)
    (low_bound : ∀ t ∈ Icc L U, low ≤
      (piecewiseComparison E.mind.activity.ν (start on) cut
        (fun k ↦ normalizedTarget E.mind.activity.σ E.mind.activity.g (load k) on) cells t -
       (Real.exp (-E.mind.activity.ν*t)*startError on+
        ∑ k ∈ Finset.range cells, comparisonWeight E.mind.activity.ν t (cut k) (cut (k+1))*
          comparisonTargetError E.mind.activity.σ (load k) (loadError k) on+
        2*allowance (.inr (.inl on))))/χ)
    (high_bound : ∀ t ∈ Icc L U,
      (piecewiseComparison E.mind.activity.ν (start on) cut
        (fun k ↦ normalizedTarget E.mind.activity.σ E.mind.activity.g (load k) on) cells t +
       (Real.exp (-E.mind.activity.ν*t)*startError on+
        ∑ k ∈ Finset.range cells, comparisonWeight E.mind.activity.ν t (cut k) (cut (k+1))*
          comparisonTargetError E.mind.activity.σ (load k) (loadError k) on+
        2*allowance (.inr (.inl on))))/χ ≤ high)
    (labels : ∀ j ∈ band, ell j ∈ Icc (0 : ℝ) 1) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ stream ∧
      1-min 1 (failure+∑ c ∈ Finset.univ.filter (fun c ↦ loading c ≠ 0),
        2*Real.exp (-(allowance c^2/(2*loading c^2*H)))) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good,
      (∀ t ∈ Icc (0 : ℝ) H,
        |(E.supportHistory ω).x t on-piecewiseComparison E.mind.activity.ν (start on) cut
          (fun k ↦ normalizedTarget E.mind.activity.σ E.mind.activity.g (load k) on) cells t| ≤
        Real.exp (-E.mind.activity.ν*t)*startError on+
          (∑ k ∈ Finset.range cells, comparisonWeight E.mind.activity.ν t (cut k) (cut (k+1))*
            comparisonTargetError E.mind.activity.σ (load k) (loadError k) on)+
          2*allowance (.inr (.inl on))) ∧
      ∃ t ∈ Icc L U, ∃ j ∈ band,
        E.supportRecord H false (slot ω) ω=(t,Sum.inl j) ∧
        max 0 (low-d) ≤ ell j ∧ ell j ≤ min 1 (high+d) ∧
        (π < max 0 (low-d) → π < ell j) ∧
        (min 1 (high+d) < π → ell j < π) :=
  @MindFormal.reachable_report_transfer Ω l55_inst1 N n T Λ J l55_inst4 l55_inst5 l55_inst6 E H hH stream hstream failure hmass X Xr rw rv KW Kv bx bW bv lam allowance loading ha hax haW hav htrace htrace0 hrate hKW hKv relation value amplitude hcloseW hclosev hclosex cells cut ordered first last load loadError hload start startError hinitial support slot on w band ell score scoreError L U χ d low high π hχ hL hLU hU read release before hw qualifies outside bridge low_bound high_bound labels

end
end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000 in
-- Elaborate the full raw application family and its probability integrals.
/-- 15.14: PF1.8 integrates the repaired reachable-history report over every declared preparation
measure with arbitrary bounded failure recordings. The lower bound gives overestimation; the
corrected upper bound gives closure or reversal, using that protocol's completion frequency. No
individual chance or population ordering is supplied.
P: Ω, l55_inst1, N, n, T, Λ, J, l55_inst4,
l55_inst5, l55_inst6, Prep, l55_inst8, ρ, E, H, stream, failure, X, Xr, rw, rv, KW, Kv, bx, bW,
bv, lam, allowance, loading, cells, cut, load, loadError, start, startError, slot, on, w, band,
ell, score, scoreError, L, U, d, low, high, π, χ, fallback, Hdone.
E: hH, hstream, hmass, ha,
hax, haW, hav, htrace, htrace0, hrate, hKW, hKv, relation, value, amplitude, hcloseW, hclosev,
hclosex, ordered, first, last, hload, hinitial, support, hχ, hL, hLU, hU, read, release, before,
hw, qualifies, outside, bridge, low_bound, high_bound, labels, hQmeas, hQ, hmean, hπ, hdone,
hlo, hhi.
All implicit type/measure/finiteness instances are P. Inner local read moduli,
reference envelope/margin, template-tail comparison and preparation-law identification
conditions are E; their queried observables, windows, labels and laws are P. No U. -/
@[clause "15.14" 1 6 20]
theorem result_15_14_preparation_averages_L55
    {Ω : Type*}
    [l55_inst1 : MeasurableSpace Ω]
    {N n : ℕ}
    {T Λ J : Type*}
    [l55_inst4 : Fintype T]
    [l55_inst5 : Fintype Λ]
    [l55_inst6 : Fintype J]
    {Prep : Type*}
    [l55_inst8 : MeasurableSpace Prep]
    (ρ : Measure Prep)
    (E : (p : Prep) → StateExperiment Ω N n T Λ J)
    (H : (p : Prep) → ℝ≥0)
    (hH : (p : Prep) → (H p) ≤ (E p).horizon)
    (stream : (p : Prep) → Set Ω)
    (hstream : (p : Prep) → MeasurableSet (stream p))
    (failure : (p : Prep) → ℝ)
    (hmass : (p : Prep) → 1-(failure p) ≤ (E p).ground.μ.real (stream p))
    (X Xr rw rv KW Kv bx bW bv lam : (p : Prep) → ℝ)
    (allowance loading : (p : Prep) → CoordinateIndex (Fin N) n T Λ → ℝ)
    (ha : (p : Prep) → ∀ c, 0 < (allowance p) c)
    (hax : (p : Prep) → ∀ i, (allowance p) (.inr (.inl i)) ≤ (bx p))
    (haW : (p : Prep) → ∀ i j, (allowance p) (.inl (i,j)) ≤ (bW p))
    (hav : (p : Prep) → ∀ i b a, (allowance p) (.inr (.inr (.inl (i,b,a)))) ≤ (bv p))
    (htrace : (p : Prep) → (X p) ≤ (Xr p))
    (htrace0 : (p : Prep) → ∀ ω ∈ (stream p), ∀ i l, mindTrace ((E p).start.state ω).val i l ≤ (Xr p))
    (hrate : (p : Prep) → ∀ l, (E p).mind.drift.rate l ≤ (lam p))
    (hKW : (p : Prep) → 0 ≤ (KW p))
    (hKv : (p : Prep) → 0 ≤ (Kv p))
    (relation : (p : Prep) → ∀ ω ∈ (stream p), ∀ t ∈ Icc (0 : ℝ) (H p), ∀ s,
      InCorridorBox ((E p).start.state ω).val (X p) (Xr p) (rw p) (rv p) s → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i j,
      |assembledDrift (E p).mind.drift (((E p).supportHistory ω).input t) q s (.inl (i,j))| ≤ (KW p))
    (value : (p : Prep) → ∀ ω ∈ (stream p), ∀ t ∈ Icc (0 : ℝ) (H p), ∀ s,
      InCorridorBox ((E p).start.state ω).val (X p) (Xr p) (rw p) (rv p) s → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i b a,
      |assembledDrift (E p).mind.drift (((E p).supportHistory ω).input t) q s
        (.inr (.inr (.inl (i,b,a))))| ≤ (Kv p))
    (amplitude : (p : Prep) → ∀ ω ∈ (stream p), ∀ t ∈ Icc (0 : ℝ) (H p), ∀ s,
      PhysicalMindState s → InCorridorBox ((E p).start.state ω).val (X p) (Xr p) (rw p) (rv p) s →
      ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ c,
      ∑ j, ((E p).mind.amplitude (s,((E p).supportHistory ω).input t,q) c j)^2 ≤ (loading p) c^2)
    (hcloseW : (p : Prep) → (KW p)*(H p)+(bW p) < (rw p))
    (hclosev : (p : Prep) → (Kv p)*(H p)+(bv p) < (rv p))
    (hclosex : (p : Prep) → ∀ ω ∈ (stream p), ∀ i,
      max (mindActivity ((E p).start.state ω).val i) (1-(E p).mind.drift.activity.g)+2*(bx p) ≤ (X p))
    (cells : (p : Prep) → ℕ)
    (cut : (p : Prep) → ℕ → ℝ)
    (ordered : (p : Prep) → Monotone (cut p))
    (first : (p : Prep) → (cut p) 0=0)
    (last : (p : Prep) → (cut p) (cells p)=(H p))
    (load loadError : (p : Prep) → ℕ → Fin N → ℝ)
    (hload : (p : Prep) → ∀ k i, 0 ≤ (load p) k i)
    (start startError : (p : Prep) → Fin N → ℝ)
    (hinitial : (p : Prep) → ∀ ω ∈ (stream p), ∀ i, |mindActivity ((E p).start.state ω).val i-(start p) i| ≤ (startError p) i)
    (support : (p : Prep) → ∀ ω ∈ (stream p), ∀ k < (cells p), ∀ t ∈ Ioo ((cut p) k) ((cut p) (k+1)),
      ∀ s, InCorridorBox ((E p).start.state ω).val (X p) (Xr p) (rw p) (rv p) s → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i,
      |assembledInputs (E p).mind.drift (((E p).supportHistory ω).input t) q s i-(load p) k i| ≤ (loadError p) k i)
    (slot : (p : Prep) → Ω → ℕ)
    (on w : (p : Prep) → Fin N)
    (band : (p : Prep) → Set (Fin N))
    (ell : (p : Prep) → Fin N → ℝ)
    (score scoreError : (p : Prep) → ℝ → Fin N → ℝ)
    (L U d low high π : (p : Prep) → ℝ)
    (χ : ℝ)
    (hχ : 0 < χ)
    (hL : (p : Prep) → 0 ≤ (L p))
    (hLU : (p : Prep) → (L p) ≤ (U p))
    (hU : (p : Prep) → (U p) ≤ (H p))
    (read : (p : Prep) → ∀ ω ∈ (stream p), ∀ t ∈ Icc (0 : ℝ) (H p), ∀ s : PhysicalState N n T Λ,
      InCorridorBox ((E p).start.state ω).val (X p) (Xr p) (rw p) (rv p) s.val → ∀ j,
      |(E p).mind.reads.output (physicalReadState j s)-(score p) t j| ≤ (scoreError p) t j)
    (release : (p : Prep) → ∀ ω ∈ (stream p), (((E p).supportHistory ω).native (H p) false).release ((slot p) ω) ∈ Icc (0 : ℝ) (U p))
    (before : (p : Prep) → ∀ ω ∈ (stream p), ∀ t ∈ Ico (0 : ℝ) (L p),
      (((E p).supportHistory ω).native (H p) false).release ((slot p) ω) ≤ t → ∀ j,
      (E p).mind.reads.outputs j=true → (score p) t j+(scoreError p) t j < (E p).mind.reads.actionBar)
    (hw : (p : Prep) → (E p).mind.reads.outputs (w p)=true)
    (qualifies : (p : Prep) → (E p).mind.reads.actionBar ≤ (score p) (U p) (w p)-(scoreError p) (U p) (w p))
    (outside : (p : Prep) → ∀ t ∈ Icc (L p) (U p), ∀ j, (E p).mind.reads.outputs j=true → j ∉ (band p) →
      (score p) t j+(scoreError p) t j < (E p).mind.reads.actionBar ∨
      ∃ i ∈ (band p), (E p).mind.reads.outputs i=true ∧ (score p) t j+(scoreError p) t j < (score p) t i-(scoreError p) t i)
    (bridge : (p : Prep) → ∀ ω ∈ (stream p), ∀ t ∈ Icc (L p) (U p), ∀ j ∈ (band p),
      (E p).supportRecord (H p) false ((slot p) ω) ω=(t,Sum.inl j) →
      |(ell p) j-((E p).supportHistory ω).x t (on p)/χ| ≤ (d p))
    (low_bound : (p : Prep) → ∀ t ∈ Icc (L p) (U p), (low p) ≤
      (piecewiseComparison (E p).mind.activity.ν ((start p) (on p)) (cut p)
        (fun k ↦ normalizedTarget (E p).mind.activity.σ (E p).mind.activity.g ((load p) k) (on p)) (cells p) t -
       (Real.exp (-(E p).mind.activity.ν*t)*(startError p) (on p)+
        ∑ k ∈ Finset.range (cells p), comparisonWeight (E p).mind.activity.ν t ((cut p) k) ((cut p) (k+1))*
          comparisonTargetError (E p).mind.activity.σ ((load p) k) ((loadError p) k) (on p)+
        2*(allowance p) (.inr (.inl (on p)))))/χ)
    (high_bound : (p : Prep) → ∀ t ∈ Icc (L p) (U p),
      (piecewiseComparison (E p).mind.activity.ν ((start p) (on p)) (cut p)
        (fun k ↦ normalizedTarget (E p).mind.activity.σ (E p).mind.activity.g ((load p) k) (on p)) (cells p) t +
       (Real.exp (-(E p).mind.activity.ν*t)*(startError p) (on p)+
        ∑ k ∈ Finset.range (cells p), comparisonWeight (E p).mind.activity.ν t ((cut p) k) ((cut p) (k+1))*
          comparisonTargetError (E p).mind.activity.σ ((load p) k) ((loadError p) k) (on p)+
        2*(allowance p) (.inr (.inl (on p)))))/χ ≤ (high p))
    (labels : (p : Prep) → ∀ j ∈ (band p), (ell p) j ∈ Icc (0 : ℝ) 1)
    (fallback Hdone : Prep → Ω → ℝ)
    (hQmeas : ∀ p, AEStronglyMeasurable ((fun p ω ↦ match ((E p).supportRecord (H p) false (slot p ω) ω).2 with | Sum.inl j => ell p j | Sum.inr _ => fallback p ω) p) (E p).ground.μ)
    (hQ : ∀ p ω, (fun p ω ↦ match ((E p).supportRecord (H p) false (slot p ω) ω).2 with | Sum.inl j => ell p j | Sum.inr _ => fallback p ω) p ω ∈ Icc (0 : ℝ) 1)
    (hmean : Integrable (fun p ↦ ∫ ω,(fun p ω ↦ match ((E p).supportRecord (H p) false (slot p ω) ω).2 with | Sum.inl j => ell p j | Sum.inr _ => fallback p ω) p ω ∂(E p).ground.μ) ρ)
    (hπ : Integrable π ρ)
    (hdone : ∀ p, (∫ ω,Hdone p ω ∂(E p).ground.μ)=π p)
    (hlo : Integrable (fun p ↦ (1-(fun p ↦ min 1 (failure p+∑ c ∈ Finset.univ.filter (fun c ↦ loading p c ≠ 0), 2*Real.exp (-(allowance p c^2/(2*loading p c^2*H p))))) p)*max 0 (low p-d p)-π p) ρ)
    (hhi : Integrable (fun p ↦ (1-(fun p ↦ min 1 (failure p+∑ c ∈ Finset.univ.filter (fun c ↦ loading p c ≠ 0), 2*Real.exp (-(allowance p c^2/(2*loading p c^2*H p))))) p)*min 1 (high p+d p)+(fun p ↦ min 1 (failure p+∑ c ∈ Finset.univ.filter (fun c ↦ loading p c ≠ 0), 2*Real.exp (-(allowance p c^2/(2*loading p c^2*H p))))) p-π p) ρ) :
    (∀ p, (1-(fun p ↦ min 1 (failure p+∑ c ∈ Finset.univ.filter (fun c ↦ loading p c ≠ 0), 2*Real.exp (-(allowance p c^2/(2*loading p c^2*H p))))) p)*max 0 (low p-d p) ≤ ∫ ω,(fun p ω ↦ match ((E p).supportRecord (H p) false (slot p ω) ω).2 with | Sum.inl j => ell p j | Sum.inr _ => fallback p ω) p ω ∂(E p).ground.μ ∧
      (∫ ω,(fun p ω ↦ match ((E p).supportRecord (H p) false (slot p ω) ω).2 with | Sum.inl j => ell p j | Sum.inr _ => fallback p ω) p ω ∂(E p).ground.μ) ≤ (1-(fun p ↦ min 1 (failure p+∑ c ∈ Finset.univ.filter (fun c ↦ loading p c ≠ 0), 2*Real.exp (-(allowance p c^2/(2*loading p c^2*H p))))) p)*min 1 (high p+d p)+(fun p ↦ min 1 (failure p+∑ c ∈ Finset.univ.filter (fun c ↦ loading p c ≠ 0), 2*Real.exp (-(allowance p c^2/(2*loading p c^2*H p))))) p) ∧
    (∫ p,(fun p ↦ (1-(fun p ↦ min 1 (failure p+∑ c ∈ Finset.univ.filter (fun c ↦ loading p c ≠ 0), 2*Real.exp (-(allowance p c^2/(2*loading p c^2*H p))))) p)*max 0 (low p-d p)-π p) p ∂ρ) ≤ ((∫ p,(∫ ω,(fun p ω ↦ match ((E p).supportRecord (H p) false (slot p ω) ω).2 with | Sum.inl j => ell p j | Sum.inr _ => fallback p ω) p ω ∂(E p).ground.μ) ∂ρ)-∫ p,(∫ ω,Hdone p ω ∂(E p).ground.μ) ∂ρ) ∧ ((∫ p,(∫ ω,(fun p ω ↦ match ((E p).supportRecord (H p) false (slot p ω) ω).2 with | Sum.inl j => ell p j | Sum.inr _ => fallback p ω) p ω ∂(E p).ground.μ) ∂ρ)-∫ p,(∫ ω,Hdone p ω ∂(E p).ground.μ) ∂ρ) ≤ (∫ p,(fun p ↦ (1-(fun p ↦ min 1 (failure p+∑ c ∈ Finset.univ.filter (fun c ↦ loading p c ≠ 0), 2*Real.exp (-(allowance p c^2/(2*loading p c^2*H p))))) p)*min 1 (high p+d p)+(fun p ↦ min 1 (failure p+∑ c ∈ Finset.univ.filter (fun c ↦ loading p c ≠ 0), 2*Real.exp (-(allowance p c^2/(2*loading p c^2*H p))))) p-π p) p ∂ρ) ∧
    (0 < (∫ p,(fun p ↦ (1-(fun p ↦ min 1 (failure p+∑ c ∈ Finset.univ.filter (fun c ↦ loading p c ≠ 0), 2*Real.exp (-(allowance p c^2/(2*loading p c^2*H p))))) p)*max 0 (low p-d p)-π p) p ∂ρ) → 0 < ((∫ p,(∫ ω,(fun p ω ↦ match ((E p).supportRecord (H p) false (slot p ω) ω).2 with | Sum.inl j => ell p j | Sum.inr _ => fallback p ω) p ω ∂(E p).ground.μ) ∂ρ)-∫ p,(∫ ω,Hdone p ω ∂(E p).ground.μ) ∂ρ)) ∧
    ((∫ p,(fun p ↦ (1-(fun p ↦ min 1 (failure p+∑ c ∈ Finset.univ.filter (fun c ↦ loading p c ≠ 0), 2*Real.exp (-(allowance p c^2/(2*loading p c^2*H p))))) p)*min 1 (high p+d p)+(fun p ↦ min 1 (failure p+∑ c ∈ Finset.univ.filter (fun c ↦ loading p c ≠ 0), 2*Real.exp (-(allowance p c^2/(2*loading p c^2*H p))))) p-π p) p ∂ρ) < 0 → ((∫ p,(∫ ω,(fun p ω ↦ match ((E p).supportRecord (H p) false (slot p ω) ω).2 with | Sum.inl j => ell p j | Sum.inr _ => fallback p ω) p ω ∂(E p).ground.μ) ∂ρ)-∫ p,(∫ ω,Hdone p ω ∂(E p).ground.μ) ∂ρ) < 0) ∧
    ((∫ p,(fun p ↦ (1-(fun p ↦ min 1 (failure p+∑ c ∈ Finset.univ.filter (fun c ↦ loading p c ≠ 0), 2*Real.exp (-(allowance p c^2/(2*loading p c^2*H p))))) p)*min 1 (high p+d p)+(fun p ↦ min 1 (failure p+∑ c ∈ Finset.univ.filter (fun c ↦ loading p c ≠ 0), 2*Real.exp (-(allowance p c^2/(2*loading p c^2*H p))))) p-π p) p ∂ρ) ≤ 0 → ((∫ p,(∫ ω,(fun p ω ↦ match ((E p).supportRecord (H p) false (slot p ω) ω).2 with | Sum.inl j => ell p j | Sum.inr _ => fallback p ω) p ω ∂(E p).ground.μ) ∂ρ)-∫ p,(∫ ω,Hdone p ω ∂(E p).ground.μ) ∂ρ) ≤ 0) :=
  @MindFormal.reachable_report_population Ω l55_inst1 N n T Λ J l55_inst4 l55_inst5 l55_inst6 Prep l55_inst8 ρ E H hH stream hstream failure hmass X Xr rw rv KW Kv bx bW bv lam allowance loading ha hax haW hav htrace htrace0 hrate hKW hKv relation value amplitude hcloseW hclosev hclosex cells cut ordered first last load loadError hload start startError hinitial support slot on w band ell score scoreError L U d low high π χ hχ hL hLU hU read release before hw qualifies outside bridge low_bound high_bound labels fallback Hdone hQmeas hQ hmean hπ hdone hlo hhi

end
end MindFormal

namespace MindFormal
noncomputable section

/-- 15.15; ORDER L59, clause 2's condition-level nonimplication. P:
freeLead and feeLead are arbitrary candidate answer leads. No E hypothesis
is supplied. The source's flat retained scale is nondecreasing and gives
no strict confidence rise, despite a positive extra fee-port input on the
same admitted three-content, two-value preparation. Admission, sensed-port
membership and strict input increase are derived. This does not assert a
completed native answer/rating pair, which the clause does not require. -/
theorem result_15_15_fee_scale_control_L59 (freeLead feeLead : ℝ) :
    InstanceAdmission Judgment.Preparation.controlMind ∧
    (2 : Fin 3) ∈ Judgment.Preparation.controlMind.sensed ∧
    Judgment.Preparation.input 0 2 < Judgment.Preparation.input 2 2 ∧
    Monotone (fun _ : ℝ ↦ (3/4 : ℝ)) ∧
    ¬ ((fun _ : ℝ ↦ (3/4 : ℝ)) freeLead < (fun _ : ℝ ↦ (3/4 : ℝ)) feeLead) :=
  Judgment.Preparation.flat_scale_control freeLead feeLead

/-- 15.14; ORDER L59, clause 5's source controls at admitted preparations.
There are no free hypotheses: all coefficients, physical states and signs
are computed in PreparationControls. The semantic ports and full mind are
shared. With no inhibitory edge, added delay load closes then reverses
the positive calibration margin. At matched delay load, direct inhibition
lowers it by (1-theta) times its transformed-support loss, with the same
activities and entire value bank. Thus neither the sign nor dominance is
installed by the words plan, delay or desirable. These are the PF1.4
condition-level controls; no native incidence or acquired history is claimed. -/
@[clause "15.14" 5]
theorem result_15_14_semantic_controls_L59 :
    (InstanceAdmission Judgment.Preparation.controlMind ∧
      0 < Judgment.Preparation.margin 0 0 ∧
      Judgment.Preparation.margin 0 (9/10) = 0 ∧
      Judgment.Preparation.margin 0 2 < 0 ∧
      mindRelation (Judgment.Preparation.state 0).val 0 2 = 0) ∧
    (InstanceAdmission Judgment.Preparation.controlMind ∧
      Judgment.Preparation.support 0 0 2 = Judgment.Preparation.support (1/4) 0 2 ∧
      (∀ i, mindActivity (Judgment.Preparation.state 0).val i =
        mindActivity (Judgment.Preparation.state (1/4)).val i) ∧
      (∀ i b a, mindValue (Judgment.Preparation.state 0).val i b a =
        mindValue (Judgment.Preparation.state (1/4)).val i b a) ∧
      Judgment.Preparation.margin (1/4) 0 - Judgment.Preparation.margin 0 0 =
        -(1-1/4)*(1/4) ∧
      Judgment.Preparation.margin (1/4) 0 < Judgment.Preparation.margin 0 0) :=
  ⟨Judgment.Preparation.pool_controls, Judgment.Preparation.inhibitory_controls⟩

end
end MindFormal

namespace MindFormal
noncomputable section
open MeasureTheory
open scoped BigOperators NNReal

/-- 15.14; ORDER L59. P: Ω, its measurable instance, N, n, T, Λ, J and
their finite instances, E, ω, t, on and cue select an arbitrary original
own-noise history, time and route. E: ht is nonnegative time. PF1.5's
complete acquired increment is derived from both native writers with the
actual gain, other predictions and innovation. The support contribution
splits into acquired relation and recent sender activity. Under the
source's signed history and retained-activity conditions, both the
relation and its outgoing support strictly increase. This is the history
mechanism, not a claim that plan rehearsal always wins the complete pool
or produces a calibrated report. -/
@[clause "15.14" 2]
theorem result_15_14_planning_history_L59
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (t : ℝ) (ht : 0 ≤ t) (on cue : Fin N) :
    let G := E.supportHistory ω
    (G.W t on cue-G.W 0 on cue = Judgment.acquiredIncrement G on cue t) ∧
    (G.W t on cue*G.x t cue-G.W 0 on cue*G.x 0 cue =
      Judgment.acquiredIncrement G on cue t*G.x t cue+
        G.W 0 on cue*(G.x t cue-G.x 0 cue)) ∧
    ((0 < Judgment.acquiredIncrement G on cue t ∧ 0 ≤ G.W 0 on cue ∧
        0 < G.x t cue ∧ G.x 0 cue ≤ G.x t cue) →
      G.W 0 on cue < G.W t on cue ∧
        G.W 0 on cue*G.x 0 cue < G.W t on cue*G.x t cue) :=
  Judgment.planning_history E ω t ht on cue

end
end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

/-- 15.14; ORDER L59. P: Ω and its measurable instance, N, n, T, Λ, J
and their finite instances, E, ω and t select any admitted original
own-noise history and time. E: ht requires nonnegative time. All value
elements, their own η and horizons, full changing-presence surprise and
own innovations remain in the derived history. Magnitude helps drive only
at matched input/focus; zero input and focus give zero direct drive. Each
read's element direction is signed. The focus recipient, earliest eligible
time, maximal score and priority are the original native race, with its
actual release; its drive, target, rival-pool and both-writer changes are
derived. The recipient is arbitrary, so these routes apply to planning or
delay. This asserts the source's conditional mechanisms, not a universal
favourable sign for arbitrary vector changes or a population report gap. -/
@[clause "15.14" 4]
theorem result_15_14_vector_value_routes_L59
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ) (ht : 0 ≤ t) :
    (∀ i b a,
      let G := E.supportHistory ω
      (G.v t i b a-G.v 0 i b a =
        (∫ s in (0:ℝ)..t, G.p s i*G.data.η b*
          G.data.response (fun b' ↦ G.data.reward (G.input s) b'+
            ∑ j, (G.dp s j-G.p s j/G.data.τ a)*G.v s j b' a) b)+
          G.driver t.toNNReal (.inr (.inr (.inl (i,b,a))))) ∧
      (G.dp t i = ∑ l, G.data.presenceDerivative (G.r t i) l*
        G.data.rate l*(G.x t i-G.r t i l))) ∧
    (∀ v : Fin n → T → ℝ, E.mind.drive 0 0 v=0) ∧
    (∀ (u q : ℝ) (v w : Fin n → T → ℝ), 0 ≤ u →
      q ∈ ({0,1} : Set ℝ) → (∀ b a, |v b a| ≤ |w b a|) →
      E.mind.drive u q v ≤ E.mind.drive u q w) ∧
    ReadValueMonotone E.mind.reads.attention ∧
    ReadValueMonotone E.mind.reads.output ∧
    (∀ (H : ℝ≥0) (k : ℕ),
      let G := E.supportHistory ω
    let S := (G.native H true).search k
    (∀ t i, S.event=some (t,i) ↔ (G.native H true).release k ≤ t ∧ t ≤ H ∧
      0 ≤ G.reads.guards true (G.realPath t) i ∧
      (∀ s, (G.native H true).release k ≤ s → s<t →
        ∀ j, G.reads.guards true (G.realPath s) j<0) ∧
      (∀ j, 0 ≤ G.reads.guards true (G.realPath t) j →
        G.reads.scores true (G.realPath t) j ≤ G.reads.scores true (G.realPath t) i) ∧
      (∀ j, 0 ≤ G.reads.guards true (G.realPath t) j →
        G.reads.scores true (G.realPath t) j=G.reads.scores true (G.realPath t) i → i ≤ j)) ∧
    (∀ t j, G.pulse t j=0 →
      let u := G.input t
      let q := G.pulse t
      let s := G.state t
      let q' := Function.update q j 1
      let z := assembledInputs E.mind.drift u q s
      let z' := assembledInputs E.mind.drift u q' s
      let de := E.mind.drive (u j) 1 (mindValue s j)-E.mind.drive (u j) 0 (mindValue s j)
      0<de ∧ 0 ≤ z' j-z j ∧
      pool E.mind.activity.σ z'=pool E.mind.activity.σ z+(z' j-z j) ∧
      normalizedTarget E.mind.activity.σ E.mind.activity.g z j ≤
        normalizedTarget E.mind.activity.σ E.mind.activity.g z' j ∧
      (∀ i, i ≠ j → normalizedTarget E.mind.activity.σ E.mind.activity.g z' i ≤
        normalizedTarget E.mind.activity.σ E.mind.activity.g z i) ∧
      (∀ h, assembledDrift E.mind.drift u q' s (.inl (j,h))-
        assembledDrift E.mind.drift u q s (.inl (j,h))=
          currentGain E.mind.drift u s*(1-E.mind.β)*E.mind.presence (mindTrace s h)*de) ∧
      (∀ i h, i ≠ j → assembledDrift E.mind.drift u q' s (.inl (i,h))=
        assembledDrift E.mind.drift u q s (.inl (i,h))))) :=
  Judgment.vector_value_routes E ω t ht

end
end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

/-- 15.14; ORDER L59. P: the two original StateExperiments, finite complete
load references, labels, cardinal unit and timing intervals. E: all named
reachable-input-box coefficient, drive, read, release, calibration and
finite-margin premises below are PF1.6--PF1.7's primitive conditions,
including every value element, both writers and every chronological input
history. These do not assume an actual-path enclosure, native winner or
native chance. Common mind, event/read unit and coupled ground are explicit.
The complete competing-pool correction and separated calibrated bands are
required, rather than a verbal delay label. We derive the full target
correction and strictly lower actual reported labels on a measurable joint
event with the sum of both original own-noise bills. The arbitrary actual
report slot retains all earlier acts, pauses and returns. No independence
or fitted response law is imposed. -/
@[clause "15.14" 3]
theorem result_15_14_delay_native_L59
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : (p : Bool) → StateExperiment Ω N n T Λ J)
    (H : (p : Bool) → ℝ≥0)
    (hH : (p : Bool) → (H p) ≤ (E p).horizon)
    (stream : (p : Bool) → Set Ω)
    (hstream : (p : Bool) → MeasurableSet (stream p))
    (failure : (p : Bool) → ℝ)
    (hmass : (p : Bool) → 1-(failure p) ≤ (E p).ground.μ.real (stream p))
    (X Xr rw rv KW Kv bx bW bv lam : (p : Bool) → ℝ)
    (allowance loading : (p : Bool) → CoordinateIndex (Fin N) n T Λ → ℝ)
    (ha : (p : Bool) → ∀ c, 0 < (allowance p) c)
    (hax : (p : Bool) → ∀ i, (allowance p) (.inr (.inl i)) ≤ (bx p))
    (haW : (p : Bool) → ∀ i j, (allowance p) (.inl (i,j)) ≤ (bW p))
    (hav : (p : Bool) → ∀ i b a, (allowance p) (.inr (.inr (.inl (i,b,a)))) ≤ (bv p))
    (htrace : (p : Bool) → (X p) ≤ (Xr p))
    (htrace0 : (p : Bool) → ∀ ω ∈ (stream p), ∀ i l, mindTrace ((E p).start.state ω).val i l ≤ (Xr p))
    (hrate : (p : Bool) → ∀ l, (E p).mind.drift.rate l ≤ (lam p))
    (hKW : (p : Bool) → 0 ≤ (KW p))
    (hKv : (p : Bool) → 0 ≤ (Kv p))
    (relation : (p : Bool) → ∀ ω ∈ (stream p), ∀ t ∈ Icc (0 : ℝ) (H p), ∀ s,
      InCorridorBox ((E p).start.state ω).val (X p) (Xr p) (rw p) (rv p) s → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i j,
      |assembledDrift (E p).mind.drift (((E p).supportHistory ω).input t) q s (.inl (i,j))| ≤ (KW p))
    (value : (p : Bool) → ∀ ω ∈ (stream p), ∀ t ∈ Icc (0 : ℝ) (H p), ∀ s,
      InCorridorBox ((E p).start.state ω).val (X p) (Xr p) (rw p) (rv p) s → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i b a,
      |assembledDrift (E p).mind.drift (((E p).supportHistory ω).input t) q s
        (.inr (.inr (.inl (i,b,a))))| ≤ (Kv p))
    (amplitude : (p : Bool) → ∀ ω ∈ (stream p), ∀ t ∈ Icc (0 : ℝ) (H p), ∀ s,
      PhysicalMindState s → InCorridorBox ((E p).start.state ω).val (X p) (Xr p) (rw p) (rv p) s →
      ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ c,
      ∑ j, ((E p).mind.amplitude (s,((E p).supportHistory ω).input t,q) c j)^2 ≤ (loading p) c^2)
    (hcloseW : (p : Bool) → (KW p)*(H p)+(bW p) < (rw p))
    (hclosev : (p : Bool) → (Kv p)*(H p)+(bv p) < (rv p))
    (hclosex : (p : Bool) → ∀ ω ∈ (stream p), ∀ i,
      max (mindActivity ((E p).start.state ω).val i) (1-(E p).mind.drift.activity.g)+2*(bx p) ≤ (X p))
    (cells : (p : Bool) → ℕ)
    (cut : (p : Bool) → ℕ → ℝ)
    (ordered : (p : Bool) → Monotone (cut p))
    (first : (p : Bool) → (cut p) 0=0)
    (last : (p : Bool) → (cut p) (cells p)=(H p))
    (load loadError : (p : Bool) → ℕ → Fin N → ℝ)
    (hload : (p : Bool) → ∀ k i, 0 ≤ (load p) k i)
    (start startError : (p : Bool) → Fin N → ℝ)
    (hinitial : (p : Bool) → ∀ ω ∈ (stream p), ∀ i, |mindActivity ((E p).start.state ω).val i-(start p) i| ≤ (startError p) i)
    (support : (p : Bool) → ∀ ω ∈ (stream p), ∀ k < (cells p), ∀ t ∈ Ioo ((cut p) k) ((cut p) (k+1)),
      ∀ s, InCorridorBox ((E p).start.state ω).val (X p) (Xr p) (rw p) (rv p) s → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i,
      |assembledInputs (E p).mind.drift (((E p).supportHistory ω).input t) q s i-(load p) k i| ≤ (loadError p) k i)
    (slot : (p : Bool) → Ω → ℕ)
    (on w : (p : Bool) → Fin N)
    (band : (p : Bool) → Set (Fin N))
    (ell : (p : Bool) → Fin N → ℝ)
    (score scoreError : (p : Bool) → ℝ → Fin N → ℝ)
    (L U d low high : (p : Bool) → ℝ)
    (χ : ℝ)
    (hχ : 0 < χ)
    (hL : (p : Bool) → 0 ≤ (L p))
    (hLU : (p : Bool) → (L p) ≤ (U p))
    (hU : (p : Bool) → (U p) ≤ (H p))
    (read : (p : Bool) → ∀ ω ∈ (stream p), ∀ t ∈ Icc (0 : ℝ) (H p), ∀ s : PhysicalState N n T Λ,
      InCorridorBox ((E p).start.state ω).val (X p) (Xr p) (rw p) (rv p) s.val → ∀ j,
      |(E p).mind.reads.output (physicalReadState j s)-(score p) t j| ≤ (scoreError p) t j)
    (release : (p : Bool) → ∀ ω ∈ (stream p), (((E p).supportHistory ω).native (H p) false).release ((slot p) ω) ∈ Icc (0 : ℝ) (U p))
    (before : (p : Bool) → ∀ ω ∈ (stream p), ∀ t ∈ Ico (0 : ℝ) (L p),
      (((E p).supportHistory ω).native (H p) false).release ((slot p) ω) ≤ t → ∀ j,
      (E p).mind.reads.outputs j=true → (score p) t j+(scoreError p) t j < (E p).mind.reads.actionBar)
    (hw : (p : Bool) → (E p).mind.reads.outputs (w p)=true)
    (qualifies : (p : Bool) → (E p).mind.reads.actionBar ≤ (score p) (U p) (w p)-(scoreError p) (U p) (w p))
    (outside : (p : Bool) → ∀ t ∈ Icc (L p) (U p), ∀ j, (E p).mind.reads.outputs j=true → j ∉ (band p) →
      (score p) t j+(scoreError p) t j < (E p).mind.reads.actionBar ∨
      ∃ i ∈ (band p), (E p).mind.reads.outputs i=true ∧ (score p) t j+(scoreError p) t j < (score p) t i-(scoreError p) t i)
    (bridge : (p : Bool) → ∀ ω ∈ (stream p), ∀ t ∈ Icc (L p) (U p), ∀ j ∈ (band p),
      (E p).supportRecord (H p) false ((slot p) ω) ω=(t,Sum.inl j) →
      |(ell p) j-((E p).supportHistory ω).x t (on p)/χ| ≤ (d p))
    (low_bound : (p : Bool) → ∀ t ∈ Icc (L p) (U p), (low p) ≤
      (piecewiseComparison (E p).mind.activity.ν ((start p) (on p)) (cut p)
        (fun k ↦ normalizedTarget (E p).mind.activity.σ (E p).mind.activity.g ((load p) k) (on p)) (cells p) t -
       (Real.exp (-(E p).mind.activity.ν*t)*(startError p) (on p)+
        ∑ k ∈ Finset.range (cells p), comparisonWeight (E p).mind.activity.ν t ((cut p) k) ((cut p) (k+1))*
          comparisonTargetError (E p).mind.activity.σ ((load p) k) ((loadError p) k) (on p)+
        2*(allowance p) (.inr (.inl (on p)))))/χ)
    (high_bound : (p : Bool) → ∀ t ∈ Icc (L p) (U p),
      (piecewiseComparison (E p).mind.activity.ν ((start p) (on p)) (cut p)
        (fun k ↦ normalizedTarget (E p).mind.activity.σ (E p).mind.activity.g ((load p) k) (on p)) (cells p) t +
       (Real.exp (-(E p).mind.activity.ν*t)*(startError p) (on p)+
        ∑ k ∈ Finset.range (cells p), comparisonWeight (E p).mind.activity.ν t ((cut p) k) ((cut p) (k+1))*
          comparisonTargetError (E p).mind.activity.σ ((load p) k) ((loadError p) k) (on p)+
        2*(allowance p) (.inr (.inl (on p)))))/χ ≤ (high p))
    (labels : (p : Bool) → ∀ j ∈ (band p), (ell p) j ∈ Icc (0 : ℝ) 1)
    (hmind : (E true).mind = (E false).mind)
    (hon : on true = on false)
    (hμ : (E true).ground.μ = (E false).ground.μ)
    (branches : ∀ p k, k < cells p → (E p).mind.activity.g ≤
      load p k (on p)/pool (E p).mind.activity.σ (load p k))
    (correction : ∀ k < min (cells false) (cells true),
      (pool (E false).mind.activity.σ (load false k)-load false k (on false))*
        (load true k (on true)-load false k (on false))-
      load false k (on false)*
        ((pool (E false).mind.activity.σ (load true k)-load true k (on true))-
         (pool (E false).mind.activity.σ (load false k)-load false k (on false))) < 0)
    (separated : high true+d true < low false-d false) :
    (∀ k < min (cells false) (cells true),
      normalizedTarget (E true).mind.activity.σ (E true).mind.activity.g
        (load true k) (on true) <
      normalizedTarget (E false).mind.activity.σ (E false).mind.activity.g
        (load false k) (on false)) ∧
    ∃ good : Set Ω, MeasurableSet good ∧
      1-(fun p ↦ min 1 (failure p+∑ c ∈ Finset.univ.filter (fun c ↦ loading p c ≠ 0), 2*Real.exp (-(allowance p c^2/(2*loading p c^2*H p))))) false-(fun p ↦ min 1 (failure p+∑ c ∈ Finset.univ.filter (fun c ↦ loading p c ≠ 0), 2*Real.exp (-(allowance p c^2/(2*loading p c^2*H p))))) true ≤
        (E false).ground.μ.real good ∧
      ∀ ω ∈ good, ∃ t0 ∈ Icc (L false) (U false), ∃ j0 ∈ band false,
        ∃ t1 ∈ Icc (L true) (U true), ∃ j1 ∈ band true,
        (E false).supportRecord (H false) false (slot false ω) ω=(t0,Sum.inl j0) ∧
        (E true).supportRecord (H true) false (slot true ω) ω=(t1,Sum.inl j1) ∧
        ell true j1 < ell false j0 := by
  constructor
  · intro k hk
    have hk0 : k < cells false := lt_of_lt_of_le hk (min_le_left _ _)
    have hk1 : k < cells true := lt_of_lt_of_le hk (min_le_right _ _)
    have hp0 := pool_pos (E false).mind.activity.σ (load false k)
      (E false).mind.activity.σ_pos (hload false k)
    have hp1 : 0 < pool (E false).mind.activity.σ (load true k) := by
      rw [← hmind]
      exact pool_pos _ _ (E true).mind.activity.σ_pos (hload true k)
    have hb1 := branches true k hk1
    rw [hmind,hon] at hb1
    have he := result_15_14_support_change_L45 (load false k) (load true k)
      (E false).mind.activity.σ (E false).mind.activity.g χ 0 (on false)
      hp0 hp1 (branches false k hk0) hb1
    have hn := div_neg_of_neg_of_pos (correction k hk) (mul_pos hp0 hp1)
    rw [hon] at hn
    rw [← he.1] at hn
    simpa only [hmind,hon] using (sub_neg.mp hn)
  · have reports (p : Bool) := reachable_report_transfer (E p) (H p) (hH p) (stream p) (hstream p) (failure p) (hmass p) (X p) (Xr p) (rw p) (rv p) (KW p) (Kv p) (bx p) (bW p) (bv p) (lam p) (allowance p) (loading p) (ha p) (hax p) (haW p) (hav p) (htrace p) (htrace0 p) (hrate p) (hKW p) (hKv p) (relation p) (value p) (amplitude p) (hcloseW p) (hclosev p) (hclosex p) (cells p) (cut p) (ordered p) (first p) (last p) (load p) (loadError p) (hload p) (start p) (startError p) (hinitial p) (support p) (slot p) (on p) (w p) (band p) (ell p) (score p) (scoreError p) (L p) (U p) χ (d p) (low p) (high p) 0 hχ (hL p) (hLU p) (hU p) (read p) (release p) (before p) (hw p) (qualifies p) (outside p) (bridge p) (low_bound p) (high_bound p) (labels p)
    obtain ⟨g0,hm0,_,hp0,hg0⟩ := reports false
    obtain ⟨g1,hm1,_,hp1,hg1⟩ := reports true
    let : IsProbabilityMeasure (E false).ground.μ := (E false).ground.probability
    rw [hμ] at hp1
    refine ⟨g0 ∩ g1,hm0.inter hm1,?_,?_⟩
    · have h0 := probReal_add_probReal_compl (μ := (E false).ground.μ) hm0
      have h1 := probReal_add_probReal_compl (μ := (E false).ground.μ) hm1
      have hj := probReal_add_probReal_compl (μ := (E false).ground.μ) (hm0.inter hm1)
      have hu := measureReal_union_le (μ := (E false).ground.μ) g0ᶜ g1ᶜ
      rw [compl_inter] at hj
      linarith
    · intro ω hω
      obtain ⟨t0,ht0,j0,hj0,hr0,hl0,_,_,_⟩ := (hg0 ω hω.1).2
      obtain ⟨t1,ht1,j1,hj1,hr1,_,hu1,_,_⟩ := (hg1 ω hω.2).2
      refine ⟨t0,ht0,j0,hj0,t1,ht1,j1,hj1,hr0,hr1,?_⟩
      exact (hu1.trans (min_le_right _ _)).trans_lt
        (separated.trans_le ((le_max_right _ _).trans hl0))

end
end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory Judgment
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- 15.12; ORDER L59. P: the original experiment and native schedule,
finite numerical report set and estimation start after preparation, the
full time-varying complete-support reference and fixed reference value bank.
E: hH, hstream/hmass, ha/hax/haW/hav, htrace/htrace0/hrate,
hKW/hKv, relation/value/amplitude and hcloseW/hclosev/hclosex are AN7's
primitive full-state and own-loading caps, restricted to the actual pending
prefix; initial/initial_value and reference_integrable/error_integrable
are AN8's entering uncertainty and convolution conditions; hZ/support,
hLx/hLv/read are its complete-pool and full vector read inequalities over
arbitrary box states and every binary focus mode. hw/outputs/release and
qualifies/rivals are AN1's numerical interpretation and eligibility and
AN9's strict computed score margins. No path enclosure, winner, chance or
stopping law is supplied. The conclusion derives the pending activity
comparison and first numerical winner, retaining every earlier action,
release and returned input. The sharper reflected 2b bound pays the source's
4b allowance. Post-answer bounds and independence are unnecessary. -/
@[clause "15.12" 2]
theorem result_15_12_pending_answer_L59
    (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (hH : H ≤ E.horizon)
    (numbers : Set (Fin N)) (after : ℝ)
    (stream : Set Ω) (hstream : MeasurableSet stream) (failure : ℝ)
    (hmass : 1-failure ≤ E.ground.μ.real stream)
    (X Xr rw rv KW Kv bx bW bv lam : ℝ)
    (allowance loading : CoordinateIndex (Fin N) n T Λ → ℝ)
    (ha : ∀ c, 0 < allowance c)
    (hax : ∀ i, allowance (.inr (.inl i)) ≤ bx)
    (haW : ∀ i j, allowance (.inl (i,j)) ≤ bW)
    (hav : ∀ i b a, allowance (.inr (.inr (.inl (i,b,a)))) ≤ bv)
    (htrace : X ≤ Xr)
    (htrace0 : ∀ ω ∈ stream, ∀ i l, mindTrace (E.start.state ω).val i l ≤ Xr)
    (hrate : ∀ l, E.mind.drift.rate l ≤ lam) (hKW : 0 ≤ KW) (hKv : 0 ≤ Kv)
    (relation : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) (numericalStop E H numbers after ω), ∀ s,
      InCorridorBox (E.start.state ω).val X Xr rw rv s → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i j,
      |assembledDrift E.mind.drift ((E.supportHistory ω).input t) q s (.inl (i,j))| ≤ KW)
    (value : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) (numericalStop E H numbers after ω), ∀ s,
      InCorridorBox (E.start.state ω).val X Xr rw rv s → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i b a,
      |assembledDrift E.mind.drift ((E.supportHistory ω).input t) q s
        (.inr (.inr (.inl (i,b,a))))| ≤ Kv)
    (amplitude : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) (numericalStop E H numbers after ω), ∀ s,
      PhysicalMindState s → InCorridorBox (E.start.state ω).val X Xr rw rv s →
      ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ c,
      ∑ j, (E.mind.amplitude (s,(E.supportHistory ω).input t,q) c j)^2 ≤ loading c^2)
    (hcloseW : KW*H+bW < rw) (hclosev : Kv*H+bv < rv)
    (hclosex : ∀ ω ∈ stream, ∀ i,
      max (mindActivity (E.start.state ω).val i) (1-E.mind.drift.activity.g)+2*bx ≤ X)
    (start startError : Fin N → ℝ)
    (initial : ∀ ω ∈ stream, ∀ i,
      |mindActivity (E.start.state ω).val i-start i| ≤ startError i)
    (Z d : ℝ → Fin N → ℝ) (hZ : ∀ t ∈ Icc (0:ℝ) H, ∀ i, 0 ≤ Z t i)
    (reference_integrable : ∀ i, IntervalIntegrable
      (fun t ↦ normalizedTarget E.mind.activity.σ E.mind.activity.g (Z t) i) volume 0 H)
    (error_integrable : ∀ i, IntervalIntegrable
      (fun t ↦ comparisonTargetError E.mind.activity.σ (Z t) (d t) i) volume 0 H)
    (support : ∀ ω ∈ stream, ∀ t ∈ Icc (0:ℝ) (numericalStop E H numbers after ω),
      ∀ s, InCorridorBox (E.start.state ω).val X Xr rw rv s →
      ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0,1}:Set ℝ)) → ∀ i,
        |assembledInputs E.mind.drift ((E.supportHistory ω).input t) q s i-Z t i| ≤ d t i)
    (vstart valueError : Fin N → Fin n → T → ℝ)
    (initial_value : ∀ ω ∈ stream, ∀ i b a,
      |mindValue (E.start.state ω).val i b a-vstart i b a| ≤ valueError i b a)
    (Lx : Fin N → ℝ) (Lv : Fin N → Fin n → T → ℝ)
    (hLx : ∀ i, 0 ≤ Lx i) (hLv : ∀ i b a, 0 ≤ Lv i b a)
    (score : ℝ → Fin N → ℝ)
    (read : ∀ ω ∈ stream, ∀ t ∈ Icc (0:ℝ) (numericalStop E H numbers after ω),
      ∀ s : PhysicalState N n T Λ, InCorridorBox (E.start.state ω).val X Xr rw rv s.val → ∀ i,
      |E.mind.reads.output (physicalReadState i s)-score t i| ≤
        Lx i*|mindActivity s.val i-pendingReference E start Z i t|+
          ∑ b, ∑ a, Lv i b a*|mindValue s.val i b a-vstart i b a|)
    (w : Fin N) (hw : w ∈ numbers)
    (outputs : ∀ j ∈ numbers, E.mind.reads.outputs j=true)
    (release : ∀ ω ∈ stream,
      ((E.supportHistory ω).native H false).release
        (firstNumberIndex ((E.supportHistory ω).native H false) numbers after) ≤ H)
    (qualifies : E.mind.reads.actionBar < score H w-
      pendingScoreBill E startError Z d allowance valueError Kv Lx Lv w H)
    (rivals : ∀ t ∈ Icc after H, ∀ j ∈ numbers, j ≠ w →
      score t j+pendingScoreBill E startError Z d allowance valueError Kv Lx Lv j t <
        E.mind.reads.actionBar) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ stream ∧
      1-min 1 (failure+∑ c ∈ Finset.univ.filter (fun c ↦ loading c ≠ 0),
        2*Real.exp (-(allowance c^2/(2*loading c^2*H)))) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good,
        (∀ t ∈ Icc (0:ℝ) (numericalStop E H numbers after ω), ∀ i,
          |(E.supportHistory ω).x t i-pendingReference E start Z i t| ≤
            pendingActivityBill E startError Z d allowance i t) ∧
        ∃ t ∈ Icc (0:ℝ) H, after ≤ t ∧
          E.supportRecord H false
            (firstNumberIndex ((E.supportHistory ω).native H false) numbers after) ω=(t,Sum.inl w) ∧
          ∀ k < firstNumberIndex ((E.supportHistory ω).native H false) numbers after,
            ∃ s j, E.supportRecord H false k ω=(s,Sum.inl j) ∧ (j ∉ numbers ∨ s < after) :=
  Judgment.pending_numerical_transfer E H hH numbers after stream hstream failure hmass X Xr rw rv KW Kv bx bW bv lam allowance loading ha hax haW hav htrace htrace0 hrate hKW hKv relation value amplitude hcloseW hclosev hclosex start startError initial Z d hZ reference_integrable error_integrable support vstart valueError initial_value Lx Lv hLx hLv score read w hw outputs release qualifies rivals

/-- 15.12; ORDER L59. P: every declared preparation p, with its original
experiment, numerical labels/search, and separately computed preparation and
read reference. E: each indexed premise has exactly the P/E classification
of result_15_12_pending_answer_L59; in particular initial and initial_value
carry preparation uncertainty, stream/hmass includes its failure, after
marks the estimation start, and Z/d retain the entire preparation and read
support history. The reference holds are used only in those deterministic
comparisons. For every preparation the full AN7--AN9 activity enclosure and
actual first numerical answer follow on a derived own-noise event. Earlier
comparison acts and the native delay remain in the original history. -/
@[clause "15.12" 8]
theorem result_15_12_prepared_transfer_L59 {Prep : Type*}
    (E : (p : Prep) → StateExperiment Ω N n T Λ J)
    (H : (p : Prep) → ℝ≥0)
    (hH : (p : Prep) → (H p) ≤ (E p).horizon)
    (numbers : (p : Prep) → Set (Fin N))
    (after : (p : Prep) → ℝ)
    (stream : (p : Prep) → Set Ω)
    (hstream : (p : Prep) → MeasurableSet (stream p))
    (failure : (p : Prep) → ℝ)
    (hmass : (p : Prep) → 1-(failure p) ≤ (E p).ground.μ.real (stream p))
    (X Xr rw rv KW Kv bx bW bv lam : (p : Prep) → ℝ)
    (allowance loading : (p : Prep) → CoordinateIndex (Fin N) n T Λ → ℝ)
    (ha : (p : Prep) → ∀ c, 0 < (allowance p) c)
    (hax : (p : Prep) → ∀ i, (allowance p) (.inr (.inl i)) ≤ (bx p))
    (haW : (p : Prep) → ∀ i j, (allowance p) (.inl (i,j)) ≤ (bW p))
    (hav : (p : Prep) → ∀ i b a, (allowance p) (.inr (.inr (.inl (i,b,a)))) ≤ (bv p))
    (htrace : (p : Prep) → (X p) ≤ (Xr p))
    (htrace0 : (p : Prep) → ∀ ω ∈ (stream p), ∀ i l, mindTrace ((E p).start.state ω).val i l ≤ (Xr p))
    (hrate : (p : Prep) → ∀ l, (E p).mind.drift.rate l ≤ (lam p))
    (hKW : (p : Prep) → 0 ≤ (KW p))
    (hKv : (p : Prep) → 0 ≤ (Kv p))
    (relation : (p : Prep) → ∀ ω ∈ (stream p), ∀ t ∈ Icc (0 : ℝ) (numericalStop (E p) (H p) (numbers p) (after p) ω), ∀ s,
      InCorridorBox ((E p).start.state ω).val (X p) (Xr p) (rw p) (rv p) s → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i j,
      |assembledDrift (E p).mind.drift (((E p).supportHistory ω).input t) q s (.inl (i,j))| ≤ (KW p))
    (value : (p : Prep) → ∀ ω ∈ (stream p), ∀ t ∈ Icc (0 : ℝ) (numericalStop (E p) (H p) (numbers p) (after p) ω), ∀ s,
      InCorridorBox ((E p).start.state ω).val (X p) (Xr p) (rw p) (rv p) s → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i b a,
      |assembledDrift (E p).mind.drift (((E p).supportHistory ω).input t) q s
        (.inr (.inr (.inl (i,b,a))))| ≤ (Kv p))
    (amplitude : (p : Prep) → ∀ ω ∈ (stream p), ∀ t ∈ Icc (0 : ℝ) (numericalStop (E p) (H p) (numbers p) (after p) ω), ∀ s,
      PhysicalMindState s → InCorridorBox ((E p).start.state ω).val (X p) (Xr p) (rw p) (rv p) s →
      ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ c,
      ∑ j, ((E p).mind.amplitude (s,((E p).supportHistory ω).input t,q) c j)^2 ≤ (loading p) c^2)
    (hcloseW : (p : Prep) → (KW p)*(H p)+(bW p) < (rw p))
    (hclosev : (p : Prep) → (Kv p)*(H p)+(bv p) < (rv p))
    (hclosex : (p : Prep) → ∀ ω ∈ (stream p), ∀ i,
      max (mindActivity ((E p).start.state ω).val i) (1-(E p).mind.drift.activity.g)+2*(bx p) ≤ (X p))
    (start startError : (p : Prep) → Fin N → ℝ)
    (initial : (p : Prep) → ∀ ω ∈ (stream p), ∀ i,
      |mindActivity ((E p).start.state ω).val i-(start p) i| ≤ (startError p) i)
    (Z d : (p : Prep) → ℝ → Fin N → ℝ)
    (hZ : (p : Prep) → ∀ t ∈ Icc (0:ℝ) (H p), ∀ i, 0 ≤ (Z p) t i)
    (reference_integrable : (p : Prep) → ∀ i, IntervalIntegrable
      (fun t ↦ normalizedTarget (E p).mind.activity.σ (E p).mind.activity.g ((Z p) t) i) volume 0 (H p))
    (error_integrable : (p : Prep) → ∀ i, IntervalIntegrable
      (fun t ↦ comparisonTargetError (E p).mind.activity.σ ((Z p) t) ((d p) t) i) volume 0 (H p))
    (support : (p : Prep) → ∀ ω ∈ (stream p), ∀ t ∈ Icc (0:ℝ) (numericalStop (E p) (H p) (numbers p) (after p) ω),
      ∀ s, InCorridorBox ((E p).start.state ω).val (X p) (Xr p) (rw p) (rv p) s →
      ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0,1}:Set ℝ)) → ∀ i,
        |assembledInputs (E p).mind.drift (((E p).supportHistory ω).input t) q s i-(Z p) t i| ≤ (d p) t i)
    (vstart valueError : (p : Prep) → Fin N → Fin n → T → ℝ)
    (initial_value : (p : Prep) → ∀ ω ∈ (stream p), ∀ i b a,
      |mindValue ((E p).start.state ω).val i b a-(vstart p) i b a| ≤ (valueError p) i b a)
    (Lx : (p : Prep) → Fin N → ℝ)
    (Lv : (p : Prep) → Fin N → Fin n → T → ℝ)
    (hLx : (p : Prep) → ∀ i, 0 ≤ (Lx p) i)
    (hLv : (p : Prep) → ∀ i b a, 0 ≤ (Lv p) i b a)
    (score : (p : Prep) → ℝ → Fin N → ℝ)
    (read : (p : Prep) → ∀ ω ∈ (stream p), ∀ t ∈ Icc (0:ℝ) (numericalStop (E p) (H p) (numbers p) (after p) ω),
      ∀ s : PhysicalState N n T Λ, InCorridorBox ((E p).start.state ω).val (X p) (Xr p) (rw p) (rv p) s.val → ∀ i,
      |(E p).mind.reads.output (physicalReadState i s)-(score p) t i| ≤
        (Lx p) i*|mindActivity s.val i-pendingReference (E p) (start p) (Z p) i t|+
          ∑ b, ∑ a, (Lv p) i b a*|mindValue s.val i b a-(vstart p) i b a|)
    (w : (p : Prep) → Fin N)
    (hw : (p : Prep) → (w p) ∈ (numbers p))
    (outputs : (p : Prep) → ∀ j ∈ (numbers p), (E p).mind.reads.outputs j=true)
    (release : (p : Prep) → ∀ ω ∈ (stream p),
      (((E p).supportHistory ω).native (H p) false).release
        (firstNumberIndex (((E p).supportHistory ω).native (H p) false) (numbers p) (after p)) ≤ (H p))
    (qualifies : (p : Prep) → (E p).mind.reads.actionBar < (score p) (H p) (w p)-
      pendingScoreBill (E p) (startError p) (Z p) (d p) (allowance p) (valueError p) (Kv p) (Lx p) (Lv p) (w p) (H p))
    (rivals : (p : Prep) → ∀ t ∈ Icc (after p) (H p), ∀ j ∈ (numbers p), j ≠ (w p) →
      (score p) t j+pendingScoreBill (E p) (startError p) (Z p) (d p) (allowance p) (valueError p) (Kv p) (Lx p) (Lv p) j t <
        (E p).mind.reads.actionBar) :
    ∀ p, ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ (stream p) ∧
      1-min 1 ((failure p)+∑ c ∈ Finset.univ.filter (fun c ↦ (loading p) c ≠ 0),
        2*Real.exp (-((allowance p) c^2/(2*(loading p) c^2*(H p))))) ≤ (E p).ground.μ.real good ∧
      ∀ ω ∈ good,
        (∀ t ∈ Icc (0:ℝ) (numericalStop (E p) (H p) (numbers p) (after p) ω), ∀ i,
          |((E p).supportHistory ω).x t i-pendingReference (E p) (start p) (Z p) i t| ≤
            pendingActivityBill (E p) (startError p) (Z p) (d p) (allowance p) i t) ∧
        ∃ t ∈ Icc (0:ℝ) (H p), (after p) ≤ t ∧
          (E p).supportRecord (H p) false
            (firstNumberIndex (((E p).supportHistory ω).native (H p) false) (numbers p) (after p)) ω=(t,Sum.inl (w p)) ∧
          ∀ k < firstNumberIndex (((E p).supportHistory ω).native (H p) false) (numbers p) (after p),
            ∃ s j, (E p).supportRecord (H p) false k ω=(s,Sum.inl j) ∧ (j ∉ (numbers p) ∨ s < (after p)) := by
  intro p
  exact Judgment.pending_numerical_transfer (E p) (H p) (hH p) (numbers p) (after p) (stream p) (hstream p) (failure p) (hmass p) (X p) (Xr p) (rw p) (rv p) (KW p) (Kv p) (bx p) (bW p) (bv p) (lam p) (allowance p) (loading p) (ha p) (hax p) (haW p) (hav p) (htrace p) (htrace0 p) (hrate p) (hKW p) (hKv p) (relation p) (value p) (amplitude p) (hcloseW p) (hclosev p) (hclosex p) (start p) (startError p) (initial p) (Z p) (d p) (hZ p) (reference_integrable p) (error_integrable p) (support p) (vstart p) (valueError p) (initial_value p) (Lx p) (Lv p) (hLx p) (hLv p) (score p) (read p) (w p) (hw p) (outputs p) (release p) (qualifies p) (rivals p)

/-- 15.12; ORDER L59. P: any two allowed anchor preparations in their
original experiments on a coupled ground, with a declared common numerical
candidate. E: every indexed primitive coefficient, entering uncertainty,
stream, all-mode support/read and clock condition has the same classification
as result_15_12_pending_answer_L59. sameGround identifies the coupled measure;
sameWinner states that AN9's computed complete question margin selects the
same candidate in both reference comparisons. The two native first numerical
answers are derived on a measurable joint event of mass at least one minus
both own-noise bills. No native equality or supplied winning probability is a
premise, and no fixed native slot or independent-noise reduction is used. -/
@[clause "15.12" 10]
theorem result_15_12_strong_question_L59
    (E : (p : Bool) → StateExperiment Ω N n T Λ J)
    (H : (p : Bool) → ℝ≥0)
    (hH : (p : Bool) → (H p) ≤ (E p).horizon)
    (numbers : (p : Bool) → Set (Fin N))
    (after : (p : Bool) → ℝ)
    (stream : (p : Bool) → Set Ω)
    (hstream : (p : Bool) → MeasurableSet (stream p))
    (failure : (p : Bool) → ℝ)
    (hmass : (p : Bool) → 1-(failure p) ≤ (E p).ground.μ.real (stream p))
    (X Xr rw rv KW Kv bx bW bv lam : (p : Bool) → ℝ)
    (allowance loading : (p : Bool) → CoordinateIndex (Fin N) n T Λ → ℝ)
    (ha : (p : Bool) → ∀ c, 0 < (allowance p) c)
    (hax : (p : Bool) → ∀ i, (allowance p) (.inr (.inl i)) ≤ (bx p))
    (haW : (p : Bool) → ∀ i j, (allowance p) (.inl (i,j)) ≤ (bW p))
    (hav : (p : Bool) → ∀ i b a, (allowance p) (.inr (.inr (.inl (i,b,a)))) ≤ (bv p))
    (htrace : (p : Bool) → (X p) ≤ (Xr p))
    (htrace0 : (p : Bool) → ∀ ω ∈ (stream p), ∀ i l, mindTrace ((E p).start.state ω).val i l ≤ (Xr p))
    (hrate : (p : Bool) → ∀ l, (E p).mind.drift.rate l ≤ (lam p))
    (hKW : (p : Bool) → 0 ≤ (KW p))
    (hKv : (p : Bool) → 0 ≤ (Kv p))
    (relation : (p : Bool) → ∀ ω ∈ (stream p), ∀ t ∈ Icc (0 : ℝ) (numericalStop (E p) (H p) (numbers p) (after p) ω), ∀ s,
      InCorridorBox ((E p).start.state ω).val (X p) (Xr p) (rw p) (rv p) s → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i j,
      |assembledDrift (E p).mind.drift (((E p).supportHistory ω).input t) q s (.inl (i,j))| ≤ (KW p))
    (value : (p : Bool) → ∀ ω ∈ (stream p), ∀ t ∈ Icc (0 : ℝ) (numericalStop (E p) (H p) (numbers p) (after p) ω), ∀ s,
      InCorridorBox ((E p).start.state ω).val (X p) (Xr p) (rw p) (rv p) s → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i b a,
      |assembledDrift (E p).mind.drift (((E p).supportHistory ω).input t) q s
        (.inr (.inr (.inl (i,b,a))))| ≤ (Kv p))
    (amplitude : (p : Bool) → ∀ ω ∈ (stream p), ∀ t ∈ Icc (0 : ℝ) (numericalStop (E p) (H p) (numbers p) (after p) ω), ∀ s,
      PhysicalMindState s → InCorridorBox ((E p).start.state ω).val (X p) (Xr p) (rw p) (rv p) s →
      ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ c,
      ∑ j, ((E p).mind.amplitude (s,((E p).supportHistory ω).input t,q) c j)^2 ≤ (loading p) c^2)
    (hcloseW : (p : Bool) → (KW p)*(H p)+(bW p) < (rw p))
    (hclosev : (p : Bool) → (Kv p)*(H p)+(bv p) < (rv p))
    (hclosex : (p : Bool) → ∀ ω ∈ (stream p), ∀ i,
      max (mindActivity ((E p).start.state ω).val i) (1-(E p).mind.drift.activity.g)+2*(bx p) ≤ (X p))
    (start startError : (p : Bool) → Fin N → ℝ)
    (initial : (p : Bool) → ∀ ω ∈ (stream p), ∀ i,
      |mindActivity ((E p).start.state ω).val i-(start p) i| ≤ (startError p) i)
    (Z d : (p : Bool) → ℝ → Fin N → ℝ)
    (hZ : (p : Bool) → ∀ t ∈ Icc (0:ℝ) (H p), ∀ i, 0 ≤ (Z p) t i)
    (reference_integrable : (p : Bool) → ∀ i, IntervalIntegrable
      (fun t ↦ normalizedTarget (E p).mind.activity.σ (E p).mind.activity.g ((Z p) t) i) volume 0 (H p))
    (error_integrable : (p : Bool) → ∀ i, IntervalIntegrable
      (fun t ↦ comparisonTargetError (E p).mind.activity.σ ((Z p) t) ((d p) t) i) volume 0 (H p))
    (support : (p : Bool) → ∀ ω ∈ (stream p), ∀ t ∈ Icc (0:ℝ) (numericalStop (E p) (H p) (numbers p) (after p) ω),
      ∀ s, InCorridorBox ((E p).start.state ω).val (X p) (Xr p) (rw p) (rv p) s →
      ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0,1}:Set ℝ)) → ∀ i,
        |assembledInputs (E p).mind.drift (((E p).supportHistory ω).input t) q s i-(Z p) t i| ≤ (d p) t i)
    (vstart valueError : (p : Bool) → Fin N → Fin n → T → ℝ)
    (initial_value : (p : Bool) → ∀ ω ∈ (stream p), ∀ i b a,
      |mindValue ((E p).start.state ω).val i b a-(vstart p) i b a| ≤ (valueError p) i b a)
    (Lx : (p : Bool) → Fin N → ℝ)
    (Lv : (p : Bool) → Fin N → Fin n → T → ℝ)
    (hLx : (p : Bool) → ∀ i, 0 ≤ (Lx p) i)
    (hLv : (p : Bool) → ∀ i b a, 0 ≤ (Lv p) i b a)
    (score : (p : Bool) → ℝ → Fin N → ℝ)
    (read : (p : Bool) → ∀ ω ∈ (stream p), ∀ t ∈ Icc (0:ℝ) (numericalStop (E p) (H p) (numbers p) (after p) ω),
      ∀ s : PhysicalState N n T Λ, InCorridorBox ((E p).start.state ω).val (X p) (Xr p) (rw p) (rv p) s.val → ∀ i,
      |(E p).mind.reads.output (physicalReadState i s)-(score p) t i| ≤
        (Lx p) i*|mindActivity s.val i-pendingReference (E p) (start p) (Z p) i t|+
          ∑ b, ∑ a, (Lv p) i b a*|mindValue s.val i b a-(vstart p) i b a|)
    (w : (p : Bool) → Fin N)
    (hw : (p : Bool) → (w p) ∈ (numbers p))
    (outputs : (p : Bool) → ∀ j ∈ (numbers p), (E p).mind.reads.outputs j=true)
    (release : (p : Bool) → ∀ ω ∈ (stream p),
      (((E p).supportHistory ω).native (H p) false).release
        (firstNumberIndex (((E p).supportHistory ω).native (H p) false) (numbers p) (after p)) ≤ (H p))
    (qualifies : (p : Bool) → (E p).mind.reads.actionBar < (score p) (H p) (w p)-
      pendingScoreBill (E p) (startError p) (Z p) (d p) (allowance p) (valueError p) (Kv p) (Lx p) (Lv p) (w p) (H p))
    (rivals : (p : Bool) → ∀ t ∈ Icc (after p) (H p), ∀ j ∈ (numbers p), j ≠ (w p) →
      (score p) t j+pendingScoreBill (E p) (startError p) (Z p) (d p) (allowance p) (valueError p) (Kv p) (Lx p) (Lv p) j t <
        (E p).mind.reads.actionBar)
    (commonWinner : Fin N) (sameWinner : ∀ p, w p=commonWinner)
    (sameGround : (E true).ground.μ=(E false).ground.μ) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1-min 1 ((failure false)+∑ c ∈ Finset.univ.filter (fun c ↦ (loading false) c ≠ 0), 2*Real.exp (-((allowance false) c^2/(2*(loading false) c^2*(H false)))))-min 1 ((failure true)+∑ c ∈ Finset.univ.filter (fun c ↦ (loading true) c ≠ 0), 2*Real.exp (-((allowance true) c^2/(2*(loading true) c^2*(H true))))) ≤ (E false).ground.μ.real good ∧
      ∀ ω ∈ good, ∀ p, ∃ t ∈ Icc (0:ℝ) (H p), (after p) ≤ t ∧
        (E p).supportRecord (H p) false
          (firstNumberIndex (((E p).supportHistory ω).native (H p) false) (numbers p) (after p)) ω=
            (t,Sum.inl commonWinner) := by
  have transfer (p : Bool) := Judgment.pending_numerical_transfer (E p) (H p) (hH p) (numbers p) (after p) (stream p) (hstream p) (failure p) (hmass p) (X p) (Xr p) (rw p) (rv p) (KW p) (Kv p) (bx p) (bW p) (bv p) (lam p) (allowance p) (loading p) (ha p) (hax p) (haW p) (hav p) (htrace p) (htrace0 p) (hrate p) (hKW p) (hKv p) (relation p) (value p) (amplitude p) (hcloseW p) (hclosev p) (hclosex p) (start p) (startError p) (initial p) (Z p) (d p) (hZ p) (reference_integrable p) (error_integrable p) (support p) (vstart p) (valueError p) (initial_value p) (Lx p) (Lv p) (hLx p) (hLv p) (score p) (read p) (w p) (hw p) (outputs p) (release p) (qualifies p) (rivals p)
  obtain ⟨g0,hm0,_,hp0,hg0⟩ := transfer false
  obtain ⟨g1,hm1,_,hp1,hg1⟩ := transfer true
  let : IsProbabilityMeasure (E false).ground.μ := (E false).ground.probability
  rw [sameGround] at hp1
  refine ⟨g0 ∩ g1,hm0.inter hm1,?_,?_⟩
  · have h0 := probReal_add_probReal_compl (μ := (E false).ground.μ) hm0
    have h1 := probReal_add_probReal_compl (μ := (E false).ground.μ) hm1
    have hj := probReal_add_probReal_compl (μ := (E false).ground.μ) (hm0.inter hm1)
    have hu := measureReal_union_le (μ := (E false).ground.μ) g0ᶜ g1ᶜ
    rw [compl_inter] at hj
    linarith
  · intro ω hω p
    cases p with
    | false =>
      obtain ⟨t,ht,ha,hit,_⟩ := (hg0 ω hω.1).2
      exact ⟨t,ht,ha,by simpa only [sameWinner false] using hit⟩
    | true =>
      obtain ⟨t,ht,ha,hit,_⟩ := (hg1 ω hω.2).2
      exact ⟨t,ht,ha,by simpa only [sameWinner true] using hit⟩

end
end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory Judgment
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- 15.12; ORDER L59. P: the source's held-chain matrix and unfamiliar
symbol, and the same two complete native preparations as the strong-question
comparison. E: missing is the absence of every directed nonzero-edge path
from the symbol to any numerical report; all other named premises have the
AN7--AN9 P/E classification of result_15_12_strong_question_L59 and include
the combined indirect writer, value, focus, return and common-pool effects
in the unchanged winner's complete score margin. Every matrix-power route
coefficient is zero, including the direct-start coefficient, and the symbol
is not reportable. The two actual first numerical answers coincide on the
derived joint own-noise event. This asserts the source's protected first
answer null; equality of later records is not its claim. -/
@[clause "15.12" 11]
theorem result_15_12_disconnected_anchor_L59
    (E : (p : Bool) → StateExperiment Ω N n T Λ J)
    (H : (p : Bool) → ℝ≥0)
    (hH : (p : Bool) → (H p) ≤ (E p).horizon)
    (numbers : (p : Bool) → Set (Fin N))
    (after : (p : Bool) → ℝ)
    (stream : (p : Bool) → Set Ω)
    (hstream : (p : Bool) → MeasurableSet (stream p))
    (failure : (p : Bool) → ℝ)
    (hmass : (p : Bool) → 1-(failure p) ≤ (E p).ground.μ.real (stream p))
    (X Xr rw rv KW Kv bx bW bv lam : (p : Bool) → ℝ)
    (allowance loading : (p : Bool) → CoordinateIndex (Fin N) n T Λ → ℝ)
    (ha : (p : Bool) → ∀ c, 0 < (allowance p) c)
    (hax : (p : Bool) → ∀ i, (allowance p) (.inr (.inl i)) ≤ (bx p))
    (haW : (p : Bool) → ∀ i j, (allowance p) (.inl (i,j)) ≤ (bW p))
    (hav : (p : Bool) → ∀ i b a, (allowance p) (.inr (.inr (.inl (i,b,a)))) ≤ (bv p))
    (htrace : (p : Bool) → (X p) ≤ (Xr p))
    (htrace0 : (p : Bool) → ∀ ω ∈ (stream p), ∀ i l, mindTrace ((E p).start.state ω).val i l ≤ (Xr p))
    (hrate : (p : Bool) → ∀ l, (E p).mind.drift.rate l ≤ (lam p))
    (hKW : (p : Bool) → 0 ≤ (KW p))
    (hKv : (p : Bool) → 0 ≤ (Kv p))
    (relation : (p : Bool) → ∀ ω ∈ (stream p), ∀ t ∈ Icc (0 : ℝ) (numericalStop (E p) (H p) (numbers p) (after p) ω), ∀ s,
      InCorridorBox ((E p).start.state ω).val (X p) (Xr p) (rw p) (rv p) s → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i j,
      |assembledDrift (E p).mind.drift (((E p).supportHistory ω).input t) q s (.inl (i,j))| ≤ (KW p))
    (value : (p : Bool) → ∀ ω ∈ (stream p), ∀ t ∈ Icc (0 : ℝ) (numericalStop (E p) (H p) (numbers p) (after p) ω), ∀ s,
      InCorridorBox ((E p).start.state ω).val (X p) (Xr p) (rw p) (rv p) s → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i b a,
      |assembledDrift (E p).mind.drift (((E p).supportHistory ω).input t) q s
        (.inr (.inr (.inl (i,b,a))))| ≤ (Kv p))
    (amplitude : (p : Bool) → ∀ ω ∈ (stream p), ∀ t ∈ Icc (0 : ℝ) (numericalStop (E p) (H p) (numbers p) (after p) ω), ∀ s,
      PhysicalMindState s → InCorridorBox ((E p).start.state ω).val (X p) (Xr p) (rw p) (rv p) s →
      ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ c,
      ∑ j, ((E p).mind.amplitude (s,((E p).supportHistory ω).input t,q) c j)^2 ≤ (loading p) c^2)
    (hcloseW : (p : Bool) → (KW p)*(H p)+(bW p) < (rw p))
    (hclosev : (p : Bool) → (Kv p)*(H p)+(bv p) < (rv p))
    (hclosex : (p : Bool) → ∀ ω ∈ (stream p), ∀ i,
      max (mindActivity ((E p).start.state ω).val i) (1-(E p).mind.drift.activity.g)+2*(bx p) ≤ (X p))
    (start startError : (p : Bool) → Fin N → ℝ)
    (initial : (p : Bool) → ∀ ω ∈ (stream p), ∀ i,
      |mindActivity ((E p).start.state ω).val i-(start p) i| ≤ (startError p) i)
    (Z d : (p : Bool) → ℝ → Fin N → ℝ)
    (hZ : (p : Bool) → ∀ t ∈ Icc (0:ℝ) (H p), ∀ i, 0 ≤ (Z p) t i)
    (reference_integrable : (p : Bool) → ∀ i, IntervalIntegrable
      (fun t ↦ normalizedTarget (E p).mind.activity.σ (E p).mind.activity.g ((Z p) t) i) volume 0 (H p))
    (error_integrable : (p : Bool) → ∀ i, IntervalIntegrable
      (fun t ↦ comparisonTargetError (E p).mind.activity.σ ((Z p) t) ((d p) t) i) volume 0 (H p))
    (support : (p : Bool) → ∀ ω ∈ (stream p), ∀ t ∈ Icc (0:ℝ) (numericalStop (E p) (H p) (numbers p) (after p) ω),
      ∀ s, InCorridorBox ((E p).start.state ω).val (X p) (Xr p) (rw p) (rv p) s →
      ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0,1}:Set ℝ)) → ∀ i,
        |assembledInputs (E p).mind.drift (((E p).supportHistory ω).input t) q s i-(Z p) t i| ≤ (d p) t i)
    (vstart valueError : (p : Bool) → Fin N → Fin n → T → ℝ)
    (initial_value : (p : Bool) → ∀ ω ∈ (stream p), ∀ i b a,
      |mindValue ((E p).start.state ω).val i b a-(vstart p) i b a| ≤ (valueError p) i b a)
    (Lx : (p : Bool) → Fin N → ℝ)
    (Lv : (p : Bool) → Fin N → Fin n → T → ℝ)
    (hLx : (p : Bool) → ∀ i, 0 ≤ (Lx p) i)
    (hLv : (p : Bool) → ∀ i b a, 0 ≤ (Lv p) i b a)
    (score : (p : Bool) → ℝ → Fin N → ℝ)
    (read : (p : Bool) → ∀ ω ∈ (stream p), ∀ t ∈ Icc (0:ℝ) (numericalStop (E p) (H p) (numbers p) (after p) ω),
      ∀ s : PhysicalState N n T Λ, InCorridorBox ((E p).start.state ω).val (X p) (Xr p) (rw p) (rv p) s.val → ∀ i,
      |(E p).mind.reads.output (physicalReadState i s)-(score p) t i| ≤
        (Lx p) i*|mindActivity s.val i-pendingReference (E p) (start p) (Z p) i t|+
          ∑ b, ∑ a, (Lv p) i b a*|mindValue s.val i b a-(vstart p) i b a|)
    (w : (p : Bool) → Fin N)
    (hw : (p : Bool) → (w p) ∈ (numbers p))
    (outputs : (p : Bool) → ∀ j ∈ (numbers p), (E p).mind.reads.outputs j=true)
    (release : (p : Bool) → ∀ ω ∈ (stream p),
      (((E p).supportHistory ω).native (H p) false).release
        (firstNumberIndex (((E p).supportHistory ω).native (H p) false) (numbers p) (after p)) ≤ (H p))
    (qualifies : (p : Bool) → (E p).mind.reads.actionBar < (score p) (H p) (w p)-
      pendingScoreBill (E p) (startError p) (Z p) (d p) (allowance p) (valueError p) (Kv p) (Lx p) (Lv p) (w p) (H p))
    (rivals : (p : Bool) → ∀ t ∈ Icc (after p) (H p), ∀ j ∈ (numbers p), j ≠ (w p) →
      (score p) t j+pendingScoreBill (E p) (startError p) (Z p) (d p) (allowance p) (valueError p) (Kv p) (Lx p) (Lv p) j t <
        (E p).mind.reads.actionBar)
    (commonWinner : Fin N) (sameWinner : ∀ p, w p=commonWinner)
    (sameGround : (E true).ground.μ=(E false).ground.μ)
    (R : Matrix (Fin N) (Fin N) ℝ) (symbol : Fin N)
    (missing : ∀ p, ∀ i ∈ numbers p,
      ¬ Relation.ReflTransGen (fun j l ↦ R l j ≠ 0) symbol i) :
    (∀ p, symbol ∉ numbers p) ∧
    (∀ p, ∀ i ∈ numbers p, ∀ k, (R^k) i symbol=0) ∧
∃ good : Set Ω, MeasurableSet good ∧
      1-min 1 ((failure false)+∑ c ∈ Finset.univ.filter (fun c ↦ (loading false) c ≠ 0), 2*Real.exp (-((allowance false) c^2/(2*(loading false) c^2*(H false)))))-min 1 ((failure true)+∑ c ∈ Finset.univ.filter (fun c ↦ (loading true) c ≠ 0), 2*Real.exp (-((allowance true) c^2/(2*(loading true) c^2*(H true))))) ≤ (E false).ground.μ.real good ∧
      ∀ ω ∈ good, ∀ p, ∃ t ∈ Icc (0:ℝ) (H p), (after p) ≤ t ∧
        (E p).supportRecord (H p) false
          (firstNumberIndex (((E p).supportHistory ω).native (H p) false) (numbers p) (after p)) ω=
            (t,Sum.inl commonWinner) := by
  refine ⟨?_,?_,result_15_12_strong_question_L59 E H hH numbers after stream hstream failure hmass X Xr rw rv KW Kv bx bW bv lam allowance loading ha hax haW hav htrace htrace0 hrate hKW hKv relation value amplitude hcloseW hclosev hclosex start startError initial Z d hZ reference_integrable error_integrable support vstart valueError initial_value Lx Lv hLx hLv score read w hw outputs release qualifies rivals commonWinner sameWinner sameGround⟩
  · intro p hp
    exact missing p symbol hp Relation.ReflTransGen.refl
  · intro p i hi
    exact Judgment.disconnected_powers R symbol i (missing p i hi)

end
end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory Judgment
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable
variable {Ω Prep : Type*} [MeasurableSpace Ω] [MeasurableSpace Prep]
  {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]

/-- 15.12; ORDER L59. AN10: the full derived individual mechanism integrates over disjoint certified preparations to the conditional report CDF and strict lower-median ordering, including uncertified preparation mass and deferrals.
P: Ω, Prep and their measurable spaces; N,n,T,Λ,J and finite instances; E,H,
numbers,after,stream,failure,X,Xr,rw,rv,KW,Kv,bx,bW,bv,lam,allowance,loading,
start,startError,Z,d,vstart,valueError,Lx,Lv,score,w,certified,ρ,ell,z.
E: hH,hstream,hmass,ha,hax,haW,hav,htrace,htrace0,hrate,hKW,hKv,relation,
value,amplitude,hcloseW,hclosev,hclosex,initial,hZ,reference_integrable,
error_integrable,support,initial_value,hLx,hLv,read,hw,outputs,release,
qualifies,rivals are the primitive source entering, pending-prefix coefficient,
read, actual eligibility and computed AN9 margins. The proof hypotheses are
required only on certified preparations. population,weights,statistics supply
the named conditional stream/population probability and integrability regime.
low,high are AN10 computed certified half-mass tests, not actual winner chances.
All actual winner events and conditional CDF bounds are derived. U: none. -/
@[clause "15.12" 3]
theorem result_15_12_group_medians_L59
    (certified : Set Prep)
    (E : (p : Prep) → StateExperiment Ω N n T Λ J)
    (H : (p : Prep) → ℝ≥0)
    (hH : (p : Prep) → p ∈ certified → (H p) ≤ (E p).horizon)
    (numbers : (p : Prep) → Set (Fin N))
    (after : (p : Prep) → ℝ)
    (stream : (p : Prep) → Set Ω)
    (hstream : (p : Prep) → p ∈ certified → MeasurableSet (stream p))
    (failure : (p : Prep) → ℝ)
    (hmass : (p : Prep) → p ∈ certified → 1-(failure p) ≤ (E p).ground.μ.real (stream p))
    (X Xr rw rv KW Kv bx bW bv lam : (p : Prep) → ℝ)
    (allowance loading : (p : Prep) → CoordinateIndex (Fin N) n T Λ → ℝ)
    (ha : (p : Prep) → p ∈ certified → ∀ c, 0 < (allowance p) c)
    (hax : (p : Prep) → p ∈ certified → ∀ i, (allowance p) (.inr (.inl i)) ≤ (bx p))
    (haW : (p : Prep) → p ∈ certified → ∀ i j, (allowance p) (.inl (i,j)) ≤ (bW p))
    (hav : (p : Prep) → p ∈ certified → ∀ i b a, (allowance p) (.inr (.inr (.inl (i,b,a)))) ≤ (bv p))
    (htrace : (p : Prep) → p ∈ certified → (X p) ≤ (Xr p))
    (htrace0 : (p : Prep) → p ∈ certified → ∀ ω ∈ (stream p), ∀ i l, mindTrace ((E p).start.state ω).val i l ≤ (Xr p))
    (hrate : (p : Prep) → p ∈ certified → ∀ l, (E p).mind.drift.rate l ≤ (lam p))
    (hKW : (p : Prep) → p ∈ certified → 0 ≤ (KW p))
    (hKv : (p : Prep) → p ∈ certified → 0 ≤ (Kv p))
    (relation : (p : Prep) → p ∈ certified → ∀ ω ∈ (stream p), ∀ t ∈ Icc (0 : ℝ) (numericalStop (E p) (H p) (numbers p) (after p) ω), ∀ s,
      InCorridorBox ((E p).start.state ω).val (X p) (Xr p) (rw p) (rv p) s → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i j,
      |assembledDrift (E p).mind.drift (((E p).supportHistory ω).input t) q s (.inl (i,j))| ≤ (KW p))
    (value : (p : Prep) → p ∈ certified → ∀ ω ∈ (stream p), ∀ t ∈ Icc (0 : ℝ) (numericalStop (E p) (H p) (numbers p) (after p) ω), ∀ s,
      InCorridorBox ((E p).start.state ω).val (X p) (Xr p) (rw p) (rv p) s → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i b a,
      |assembledDrift (E p).mind.drift (((E p).supportHistory ω).input t) q s
        (.inr (.inr (.inl (i,b,a))))| ≤ (Kv p))
    (amplitude : (p : Prep) → p ∈ certified → ∀ ω ∈ (stream p), ∀ t ∈ Icc (0 : ℝ) (numericalStop (E p) (H p) (numbers p) (after p) ω), ∀ s,
      PhysicalMindState s → InCorridorBox ((E p).start.state ω).val (X p) (Xr p) (rw p) (rv p) s →
      ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ c,
      ∑ j, ((E p).mind.amplitude (s,((E p).supportHistory ω).input t,q) c j)^2 ≤ (loading p) c^2)
    (hcloseW : (p : Prep) → p ∈ certified → (KW p)*(H p)+(bW p) < (rw p))
    (hclosev : (p : Prep) → p ∈ certified → (Kv p)*(H p)+(bv p) < (rv p))
    (hclosex : (p : Prep) → p ∈ certified → ∀ ω ∈ (stream p), ∀ i,
      max (mindActivity ((E p).start.state ω).val i) (1-(E p).mind.drift.activity.g)+2*(bx p) ≤ (X p))
    (start startError : (p : Prep) → Fin N → ℝ)
    (initial : (p : Prep) → p ∈ certified → ∀ ω ∈ (stream p), ∀ i,
      |mindActivity ((E p).start.state ω).val i-(start p) i| ≤ (startError p) i)
    (Z d : (p : Prep) → ℝ → Fin N → ℝ)
    (hZ : (p : Prep) → p ∈ certified → ∀ t ∈ Icc (0:ℝ) (H p), ∀ i, 0 ≤ (Z p) t i)
    (reference_integrable : (p : Prep) → p ∈ certified → ∀ i, IntervalIntegrable
      (fun t ↦ normalizedTarget (E p).mind.activity.σ (E p).mind.activity.g ((Z p) t) i) volume 0 (H p))
    (error_integrable : (p : Prep) → p ∈ certified → ∀ i, IntervalIntegrable
      (fun t ↦ comparisonTargetError (E p).mind.activity.σ ((Z p) t) ((d p) t) i) volume 0 (H p))
    (support : (p : Prep) → p ∈ certified → ∀ ω ∈ (stream p), ∀ t ∈ Icc (0:ℝ) (numericalStop (E p) (H p) (numbers p) (after p) ω),
      ∀ s, InCorridorBox ((E p).start.state ω).val (X p) (Xr p) (rw p) (rv p) s →
      ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0,1}:Set ℝ)) → ∀ i,
        |assembledInputs (E p).mind.drift (((E p).supportHistory ω).input t) q s i-(Z p) t i| ≤ (d p) t i)
    (vstart valueError : (p : Prep) → Fin N → Fin n → T → ℝ)
    (initial_value : (p : Prep) → p ∈ certified → ∀ ω ∈ (stream p), ∀ i b a,
      |mindValue ((E p).start.state ω).val i b a-(vstart p) i b a| ≤ (valueError p) i b a)
    (Lx : (p : Prep) → Fin N → ℝ)
    (Lv : (p : Prep) → Fin N → Fin n → T → ℝ)
    (hLx : (p : Prep) → p ∈ certified → ∀ i, 0 ≤ (Lx p) i)
    (hLv : (p : Prep) → p ∈ certified → ∀ i b a, 0 ≤ (Lv p) i b a)
    (score : (p : Prep) → ℝ → Fin N → ℝ)
    (read : (p : Prep) → p ∈ certified → ∀ ω ∈ (stream p), ∀ t ∈ Icc (0:ℝ) (numericalStop (E p) (H p) (numbers p) (after p) ω),
      ∀ s : PhysicalState N n T Λ, InCorridorBox ((E p).start.state ω).val (X p) (Xr p) (rw p) (rv p) s.val → ∀ i,
      |(E p).mind.reads.output (physicalReadState i s)-(score p) t i| ≤
        (Lx p) i*|mindActivity s.val i-pendingReference (E p) (start p) (Z p) i t|+
          ∑ b, ∑ a, (Lv p) i b a*|mindValue s.val i b a-(vstart p) i b a|)
    (w : (p : Prep) → Fin N)
    (hw : (p : Prep) → p ∈ certified → (w p) ∈ (numbers p))
    (outputs : (p : Prep) → p ∈ certified → ∀ j ∈ (numbers p), (E p).mind.reads.outputs j=true)
    (release : (p : Prep) → p ∈ certified → ∀ ω ∈ (stream p),
      (((E p).supportHistory ω).native (H p) false).release
        (firstNumberIndex (((E p).supportHistory ω).native (H p) false) (numbers p) (after p)) ≤ (H p))
    (qualifies : (p : Prep) → p ∈ certified → (E p).mind.reads.actionBar < (score p) (H p) (w p)-
      pendingScoreBill (E p) (startError p) (Z p) (d p) (allowance p) (valueError p) (Kv p) (Lx p) (Lv p) (w p) (H p))
    (rivals : (p : Prep) → p ∈ certified → ∀ t ∈ Icc (after p) (H p), ∀ j ∈ (numbers p), j ≠ (w p) →
      (score p) t j+pendingScoreBill (E p) (startError p) (Z p) (d p) (allowance p) (valueError p) (Kv p) (Lx p) (Lv p) j t <
        (E p).mind.reads.actionBar)
    (ρ : Bool → Measure Prep) (population : ∀ a, IsProbabilityMeasure (ρ a))
    (ell : Fin N → ℝ) (z : ℝ)
    (weights : ∀ (a : Bool) (side : Set (Fin N)), Integrable (fun p ↦ if p ∈ certified ∧ w p ∈ side then 1-min 1 ((failure p)+∑ c ∈ Finset.univ.filter (fun c ↦ (loading p) c ≠ 0), 2*Real.exp (-((allowance p) c^2/(2*(loading p) c^2*(H p))))) else 0) (ρ a))
    (statistics : ∀ (a : Bool) (side : Set (Fin N)), Integrable
      (fun p ↦ (E p).ground.μ.real (numericalSide (E p) (H p) (numbers p) (after p) side)) (ρ a))
    (low : 1/2 < ∫ p, (if p ∈ certified ∧ ell (w p) ≤ z then 1-min 1 ((failure p)+∑ c ∈ Finset.univ.filter (fun c ↦ (loading p) c ≠ 0), 2*Real.exp (-((allowance p) c^2/(2*(loading p) c^2*(H p))))) else 0) ∂ρ false)
    (high : 1/2 < ∫ p, (if p ∈ certified ∧ z < ell (w p) then 1-min 1 ((failure p)+∑ c ∈ Finset.univ.filter (fun c ↦ (loading p) c ≠ 0), 2*Real.exp (-((allowance p) c^2/(2*(loading p) c^2*(H p))))) else 0) ∂ρ true) :
    let F := fun a u ↦ ∫ p, (E p).ground.μ.real
      (numericalSide (E p) (H p) (numbers p) (after p) {i | ell i ≤ u}) ∂ρ a
    let R := fun a ↦ ∫ p, (E p).ground.μ.real
      (numericalSide (E p) (H p) (numbers p) (after p) univ) ∂ρ a
    let L := fun a u ↦ ∫ p, (if p ∈ certified ∧ ell (w p) ≤ u then 1-min 1 ((failure p)+∑ c ∈ Finset.univ.filter (fun c ↦ (loading p) c ≠ 0), 2*Real.exp (-((allowance p) c^2/(2*(loading p) c^2*(H p))))) else 0) ∂ρ a
    let U := fun a u ↦ ∫ p, (if p ∈ certified ∧ u < ell (w p) then 1-min 1 ((failure p)+∑ c ∈ Finset.univ.filter (fun c ↦ (loading p) c ≠ 0), 2*Real.exp (-((allowance p) c^2/(2*(loading p) c^2*(H p))))) else 0) ∂ρ a
    (∀ a u, 0 < R a → L a u ≤ F a u/R a ∧ F a u/R a ≤ 1-U a u) ∧
      0 < R false ∧ 0 < R true ∧
      ∀ ml mh, (1/2 ≤ F false ml/R false) →
        (∀ y < ml, F false y/R false < 1/2) →
        (1/2 ≤ F true mh/R true) → (∀ y < mh, F true y/R true < 1/2) →
        ml ≤ z ∧ z < mh :=
  Judgment.pending_numerical_medians certified E H hH numbers after stream hstream failure hmass X Xr rw rv KW Kv bx bW bv lam allowance loading ha hax haW hav htrace htrace0 hrate hKW hKv relation value amplitude hcloseW hclosev hclosex start startError initial Z d hZ reference_integrable error_integrable support vstart valueError initial_value Lx Lv hLx hLv score read w hw outputs release qualifies rivals ρ population ell z weights statistics low high

/-- 15.12; ORDER L59. The conditional population anchoring mechanism: AN2/AN3 full-pool reference and AN7/AN9 original native first-number transfer, integrated under AN10, yield the higher numerical median. This is the stated conditional population direction, with arbitrary learned finite numerical labels; no empirical wheel calibration is inferred.
P: Ω, Prep and their measurable spaces; N,n,T,Λ,J and finite instances; E,H,
numbers,after,stream,failure,X,Xr,rw,rv,KW,Kv,bx,bW,bv,lam,allowance,loading,
start,startError,Z,d,vstart,valueError,Lx,Lv,score,w,certified,ρ,ell,z.
E: hH,hstream,hmass,ha,hax,haW,hav,htrace,htrace0,hrate,hKW,hKv,relation,
value,amplitude,hcloseW,hclosev,hclosex,initial,hZ,reference_integrable,
error_integrable,support,initial_value,hLx,hLv,read,hw,outputs,release,
qualifies,rivals are the primitive source entering, pending-prefix coefficient,
read, actual eligibility and computed AN9 margins. The proof hypotheses are
required only on certified preparations. population,weights,statistics supply
the named conditional stream/population probability and integrability regime.
low,high are AN10 computed certified half-mass tests, not actual winner chances.
All actual winner events and conditional CDF bounds are derived. U: none. -/
@[clause "15.12" 1]
theorem result_15_12_median_mechanism_L59
    (certified : Set Prep)
    (E : (p : Prep) → StateExperiment Ω N n T Λ J)
    (H : (p : Prep) → ℝ≥0)
    (hH : (p : Prep) → p ∈ certified → (H p) ≤ (E p).horizon)
    (numbers : (p : Prep) → Set (Fin N))
    (after : (p : Prep) → ℝ)
    (stream : (p : Prep) → Set Ω)
    (hstream : (p : Prep) → p ∈ certified → MeasurableSet (stream p))
    (failure : (p : Prep) → ℝ)
    (hmass : (p : Prep) → p ∈ certified → 1-(failure p) ≤ (E p).ground.μ.real (stream p))
    (X Xr rw rv KW Kv bx bW bv lam : (p : Prep) → ℝ)
    (allowance loading : (p : Prep) → CoordinateIndex (Fin N) n T Λ → ℝ)
    (ha : (p : Prep) → p ∈ certified → ∀ c, 0 < (allowance p) c)
    (hax : (p : Prep) → p ∈ certified → ∀ i, (allowance p) (.inr (.inl i)) ≤ (bx p))
    (haW : (p : Prep) → p ∈ certified → ∀ i j, (allowance p) (.inl (i,j)) ≤ (bW p))
    (hav : (p : Prep) → p ∈ certified → ∀ i b a, (allowance p) (.inr (.inr (.inl (i,b,a)))) ≤ (bv p))
    (htrace : (p : Prep) → p ∈ certified → (X p) ≤ (Xr p))
    (htrace0 : (p : Prep) → p ∈ certified → ∀ ω ∈ (stream p), ∀ i l, mindTrace ((E p).start.state ω).val i l ≤ (Xr p))
    (hrate : (p : Prep) → p ∈ certified → ∀ l, (E p).mind.drift.rate l ≤ (lam p))
    (hKW : (p : Prep) → p ∈ certified → 0 ≤ (KW p))
    (hKv : (p : Prep) → p ∈ certified → 0 ≤ (Kv p))
    (relation : (p : Prep) → p ∈ certified → ∀ ω ∈ (stream p), ∀ t ∈ Icc (0 : ℝ) (numericalStop (E p) (H p) (numbers p) (after p) ω), ∀ s,
      InCorridorBox ((E p).start.state ω).val (X p) (Xr p) (rw p) (rv p) s → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i j,
      |assembledDrift (E p).mind.drift (((E p).supportHistory ω).input t) q s (.inl (i,j))| ≤ (KW p))
    (value : (p : Prep) → p ∈ certified → ∀ ω ∈ (stream p), ∀ t ∈ Icc (0 : ℝ) (numericalStop (E p) (H p) (numbers p) (after p) ω), ∀ s,
      InCorridorBox ((E p).start.state ω).val (X p) (Xr p) (rw p) (rv p) s → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i b a,
      |assembledDrift (E p).mind.drift (((E p).supportHistory ω).input t) q s
        (.inr (.inr (.inl (i,b,a))))| ≤ (Kv p))
    (amplitude : (p : Prep) → p ∈ certified → ∀ ω ∈ (stream p), ∀ t ∈ Icc (0 : ℝ) (numericalStop (E p) (H p) (numbers p) (after p) ω), ∀ s,
      PhysicalMindState s → InCorridorBox ((E p).start.state ω).val (X p) (Xr p) (rw p) (rv p) s →
      ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ c,
      ∑ j, ((E p).mind.amplitude (s,((E p).supportHistory ω).input t,q) c j)^2 ≤ (loading p) c^2)
    (hcloseW : (p : Prep) → p ∈ certified → (KW p)*(H p)+(bW p) < (rw p))
    (hclosev : (p : Prep) → p ∈ certified → (Kv p)*(H p)+(bv p) < (rv p))
    (hclosex : (p : Prep) → p ∈ certified → ∀ ω ∈ (stream p), ∀ i,
      max (mindActivity ((E p).start.state ω).val i) (1-(E p).mind.drift.activity.g)+2*(bx p) ≤ (X p))
    (start startError : (p : Prep) → Fin N → ℝ)
    (initial : (p : Prep) → p ∈ certified → ∀ ω ∈ (stream p), ∀ i,
      |mindActivity ((E p).start.state ω).val i-(start p) i| ≤ (startError p) i)
    (Z d : (p : Prep) → ℝ → Fin N → ℝ)
    (hZ : (p : Prep) → p ∈ certified → ∀ t ∈ Icc (0:ℝ) (H p), ∀ i, 0 ≤ (Z p) t i)
    (reference_integrable : (p : Prep) → p ∈ certified → ∀ i, IntervalIntegrable
      (fun t ↦ normalizedTarget (E p).mind.activity.σ (E p).mind.activity.g ((Z p) t) i) volume 0 (H p))
    (error_integrable : (p : Prep) → p ∈ certified → ∀ i, IntervalIntegrable
      (fun t ↦ comparisonTargetError (E p).mind.activity.σ ((Z p) t) ((d p) t) i) volume 0 (H p))
    (support : (p : Prep) → p ∈ certified → ∀ ω ∈ (stream p), ∀ t ∈ Icc (0:ℝ) (numericalStop (E p) (H p) (numbers p) (after p) ω),
      ∀ s, InCorridorBox ((E p).start.state ω).val (X p) (Xr p) (rw p) (rv p) s →
      ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0,1}:Set ℝ)) → ∀ i,
        |assembledInputs (E p).mind.drift (((E p).supportHistory ω).input t) q s i-(Z p) t i| ≤ (d p) t i)
    (vstart valueError : (p : Prep) → Fin N → Fin n → T → ℝ)
    (initial_value : (p : Prep) → p ∈ certified → ∀ ω ∈ (stream p), ∀ i b a,
      |mindValue ((E p).start.state ω).val i b a-(vstart p) i b a| ≤ (valueError p) i b a)
    (Lx : (p : Prep) → Fin N → ℝ)
    (Lv : (p : Prep) → Fin N → Fin n → T → ℝ)
    (hLx : (p : Prep) → p ∈ certified → ∀ i, 0 ≤ (Lx p) i)
    (hLv : (p : Prep) → p ∈ certified → ∀ i b a, 0 ≤ (Lv p) i b a)
    (score : (p : Prep) → ℝ → Fin N → ℝ)
    (read : (p : Prep) → p ∈ certified → ∀ ω ∈ (stream p), ∀ t ∈ Icc (0:ℝ) (numericalStop (E p) (H p) (numbers p) (after p) ω),
      ∀ s : PhysicalState N n T Λ, InCorridorBox ((E p).start.state ω).val (X p) (Xr p) (rw p) (rv p) s.val → ∀ i,
      |(E p).mind.reads.output (physicalReadState i s)-(score p) t i| ≤
        (Lx p) i*|mindActivity s.val i-pendingReference (E p) (start p) (Z p) i t|+
          ∑ b, ∑ a, (Lv p) i b a*|mindValue s.val i b a-(vstart p) i b a|)
    (w : (p : Prep) → Fin N)
    (hw : (p : Prep) → p ∈ certified → (w p) ∈ (numbers p))
    (outputs : (p : Prep) → p ∈ certified → ∀ j ∈ (numbers p), (E p).mind.reads.outputs j=true)
    (release : (p : Prep) → p ∈ certified → ∀ ω ∈ (stream p),
      (((E p).supportHistory ω).native (H p) false).release
        (firstNumberIndex (((E p).supportHistory ω).native (H p) false) (numbers p) (after p)) ≤ (H p))
    (qualifies : (p : Prep) → p ∈ certified → (E p).mind.reads.actionBar < (score p) (H p) (w p)-
      pendingScoreBill (E p) (startError p) (Z p) (d p) (allowance p) (valueError p) (Kv p) (Lx p) (Lv p) (w p) (H p))
    (rivals : (p : Prep) → p ∈ certified → ∀ t ∈ Icc (after p) (H p), ∀ j ∈ (numbers p), j ≠ (w p) →
      (score p) t j+pendingScoreBill (E p) (startError p) (Z p) (d p) (allowance p) (valueError p) (Kv p) (Lx p) (Lv p) j t <
        (E p).mind.reads.actionBar)
    (ρ : Bool → Measure Prep) (population : ∀ a, IsProbabilityMeasure (ρ a))
    (ell : Fin N → ℝ) (z : ℝ)
    (weights : ∀ (a : Bool) (side : Set (Fin N)), Integrable (fun p ↦ if p ∈ certified ∧ w p ∈ side then 1-min 1 ((failure p)+∑ c ∈ Finset.univ.filter (fun c ↦ (loading p) c ≠ 0), 2*Real.exp (-((allowance p) c^2/(2*(loading p) c^2*(H p))))) else 0) (ρ a))
    (statistics : ∀ (a : Bool) (side : Set (Fin N)), Integrable
      (fun p ↦ (E p).ground.μ.real (numericalSide (E p) (H p) (numbers p) (after p) side)) (ρ a))
    (low : 1/2 < ∫ p, (if p ∈ certified ∧ ell (w p) ≤ z then 1-min 1 ((failure p)+∑ c ∈ Finset.univ.filter (fun c ↦ (loading p) c ≠ 0), 2*Real.exp (-((allowance p) c^2/(2*(loading p) c^2*(H p))))) else 0) ∂ρ false)
    (high : 1/2 < ∫ p, (if p ∈ certified ∧ z < ell (w p) then 1-min 1 ((failure p)+∑ c ∈ Finset.univ.filter (fun c ↦ (loading p) c ≠ 0), 2*Real.exp (-((allowance p) c^2/(2*(loading p) c^2*(H p))))) else 0) ∂ρ true) :
    let F := fun a u ↦ ∫ p, (E p).ground.μ.real
      (numericalSide (E p) (H p) (numbers p) (after p) {i | ell i ≤ u}) ∂ρ a
    let R := fun a ↦ ∫ p, (E p).ground.μ.real
      (numericalSide (E p) (H p) (numbers p) (after p) univ) ∂ρ a
    let L := fun a u ↦ ∫ p, (if p ∈ certified ∧ ell (w p) ≤ u then 1-min 1 ((failure p)+∑ c ∈ Finset.univ.filter (fun c ↦ (loading p) c ≠ 0), 2*Real.exp (-((allowance p) c^2/(2*(loading p) c^2*(H p))))) else 0) ∂ρ a
    let U := fun a u ↦ ∫ p, (if p ∈ certified ∧ u < ell (w p) then 1-min 1 ((failure p)+∑ c ∈ Finset.univ.filter (fun c ↦ (loading p) c ≠ 0), 2*Real.exp (-((allowance p) c^2/(2*(loading p) c^2*(H p))))) else 0) ∂ρ a
    (∀ a u, 0 < R a → L a u ≤ F a u/R a ∧ F a u/R a ≤ 1-U a u) ∧
      0 < R false ∧ 0 < R true ∧
      ∀ ml mh, (1/2 ≤ F false ml/R false) →
        (∀ y < ml, F false y/R false < 1/2) →
        (1/2 ≤ F true mh/R true) → (∀ y < mh, F true y/R true < 1/2) →
        ml ≤ z ∧ z < mh :=
  Judgment.pending_numerical_medians certified E H hH numbers after stream hstream failure hmass X Xr rw rv KW Kv bx bW bv lam allowance loading ha hax haW hav htrace htrace0 hrate hKW hKv relation value amplitude hcloseW hclosev hclosex start startError initial Z d hZ reference_integrable error_integrable support vstart valueError initial_value Lx Lv hLx hLv score read w hw outputs release qualifies rivals ρ population ell z weights statistics low high

end
end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory Judgment
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- 15.15; ORDER L59. VN9.6--VN9.7: primitive full-horizon writer/loading and clearance bounds
pay for the later native rating, while answer-side support and requirement
bounds are required only until the actual first answer. All native acts,
returns and IV releases remain in the original history. The good event,
its own-noise failure bill, answer winner, time bracket, answer-time lead
and finite rating error are conclusions. bridge is the source's explicit
retention/report calibration on possible original answer and rating records;
it does not assume either record occurs. held is a verified reference,
activity_budget its computed convolution bill, and the report margins
are checked reference inequalities, not assumptions about native winners.
P: Ω, its measurable instance, N, n, T, Λ, J and their finite instances;
E, H, stream, failure, X, Xr, rw, rv, KW, Kv, bx, bW, bv, lam, allowance, loading, fav, riv, r,
Tf, Tr, χ, dx, dχ, start, startError, Z, d, need, F, LF, drep, delay, slot, band, report_w,
ell, L, U, reportScore, reportError.
E: hH, hstream, hmass, ha, hax, haW, hav, htrace, htrace0, hrate, hKW, hKv, relation, value,
amplitude, hcloseW, hclosev, hclosex, hr, output, hTr, hTf, he, hχ, hreach, margin, deadline,
answer_release, initial, hZ, reference_integrable, error_integrable, support, held,
activity_budget, read_shape, requirement_budget, hLF, scale, times, report_read,
report_release, before, report_output, qualifies, outside, report_clock, bridge.
U: none. Each hypothesis is retained; detailed source mapping is in L59.md. -/
theorem result_15_15_finite_comparison_L59
    (E : StateExperiment Ω N n T Λ J)
    (H : ℝ≥0)
    (hH : H ≤ E.horizon)
    (stream : Set Ω)
    (hstream : MeasurableSet stream)
    (failure : ℝ)
    (hmass : 1-failure ≤ E.ground.μ.real stream)
    (X Xr rw rv KW Kv bx bW bv lam : ℝ)
    (allowance loading : CoordinateIndex (Fin N) n T Λ → ℝ)
    (ha : ∀ c, 0 < allowance c)
    (hax : ∀ i, allowance (.inr (.inl i)) ≤ bx)
    (haW : ∀ i j, allowance (.inl (i,j)) ≤ bW)
    (hav : ∀ i b a, allowance (.inr (.inr (.inl (i,b,a)))) ≤ bv)
    (htrace : X ≤ Xr)
    (htrace0 : ∀ ω ∈ stream, ∀ i l, mindTrace (E.start.state ω).val i l ≤ Xr)
    (hrate : ∀ l, E.mind.drift.rate l ≤ lam)
    (hKW : 0 ≤ KW)
    (hKv : 0 ≤ Kv)
    (relation : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) H, ∀ s,
      InCorridorBox (E.start.state ω).val X Xr rw rv s → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i j,
      |assembledDrift E.mind.drift ((E.supportHistory ω).input t) q s (.inl (i,j))| ≤ KW)
    (value : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) H, ∀ s,
      InCorridorBox (E.start.state ω).val X Xr rw rv s → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i b a,
      |assembledDrift E.mind.drift ((E.supportHistory ω).input t) q s
        (.inr (.inr (.inl (i,b,a))))| ≤ Kv)
    (amplitude : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) H, ∀ s,
      PhysicalMindState s → InCorridorBox (E.start.state ω).val X Xr rw rv s →
      ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ c,
      ∑ j, (E.mind.amplitude (s,(E.supportHistory ω).input t,q) c j)^2 ≤ loading c^2)
    (hcloseW : KW*H+bW < rw)
    (hclosev : Kv*H+bv < rv)
    (hclosex : ∀ ω ∈ stream, ∀ i,
      max (mindActivity (E.start.state ω).val i) (1-E.mind.drift.activity.g)+2*bx ≤ X)
    (fav riv : Ω → Fin N) (r : Ω → ℝ)
    (hr : ∀ ω ∈ stream, 0 ≤ r ω)
    (output : ∀ ω ∈ stream, E.mind.reads.outputs (fav ω)=true ∧ E.mind.reads.outputs (riv ω)=true)
    (Tf Tr χ dx dχ : ℝ) (hTr : 0 < Tr) (hTf : Tr < Tf)
    (he : 0 < dx+dχ) (hχ : dx+dχ < χ) (hreach : χ+(dx+dχ) < Tf)
    (margin : (dx+dχ)*(1+Tr/Tf) < χ*(1-Tr/Tf))
    (deadline : ∀ ω ∈ stream, r ω+passageTime E.mind.activity.ν Tf 0 (χ+(dx+dχ)) ≤ H)
    (answer_release : ∀ ω ∈ stream, ((E.supportHistory ω).native H false).release
      (firstNumberIndex ((E.supportHistory ω).native H false) {fav ω,riv ω} (r ω)) ≤ r ω)
    (start startError : Ω → Fin N → ℝ)
    (initial : ∀ ω ∈ stream, ∀ i, |mindActivity (E.start.state ω).val i-start ω i| ≤ startError ω i)
    (Z d : Ω → ℝ → Fin N → ℝ)
    (hZ : ∀ ω ∈ stream, ∀ t ∈ Icc (0:ℝ) H, ∀ i, 0 ≤ Z ω t i)
    (reference_integrable : ∀ ω ∈ stream, ∀ i, IntervalIntegrable
      (fun t ↦ normalizedTarget E.mind.activity.σ E.mind.activity.g (Z ω t) i) volume 0 H)
    (error_integrable : ∀ ω ∈ stream, ∀ i, IntervalIntegrable
      (fun t ↦ comparisonTargetError E.mind.activity.σ (Z ω t) (d ω t) i) volume 0 H)
    (support : ∀ ω ∈ stream, ∀ t ∈ Icc (0:ℝ) (feeCut E H fav riv r ω),
      ∀ s, InCorridorBox (E.start.state ω).val X Xr rw rv s →
      ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0,1}:Set ℝ)) → ∀ i,
        |assembledInputs E.mind.drift ((E.supportHistory ω).input t) q s i-Z ω t i| ≤ d ω t i)
    (held : ∀ ω ∈ stream, ∀ t ∈ Icc (r ω) H,
      pendingReference E (start ω) (Z ω) (fav ω) t=referenceActivity E.mind.activity.ν Tf 0 (t-r ω) ∧
      pendingReference E (start ω) (Z ω) (riv ω) t=referenceActivity E.mind.activity.ν Tr 0 (t-r ω))
    (activity_budget : ∀ ω ∈ stream, ∀ t ∈ Icc (r ω) H,
      pendingActivityBill E (startError ω) (Z ω) (d ω) allowance (fav ω) t ≤ dx ∧
      pendingActivityBill E (startError ω) (Z ω) (d ω) allowance (riv ω) t ≤ dx)
    (need : ℝ → PhysicalState N n T Λ → Fin N → ℝ)
    (read_shape : ∀ ω ∈ stream, ∀ t ∈ Icc (r ω) (feeCut E H fav riv r ω),
      ∀ s : PhysicalState N n T Λ, InCorridorBox (E.start.state ω).val X Xr rw rv s.val →
      ∀ i ∈ ({fav ω,riv ω}:Set (Fin N)),
      E.mind.reads.output (physicalReadState i s)=mindActivity s.val i+E.mind.reads.actionBar-need t s i)
    (requirement_budget : ∀ ω ∈ stream, ∀ t ∈ Icc (r ω) (feeCut E H fav riv r ω),
      ∀ s : PhysicalState N n T Λ, InCorridorBox (E.start.state ω).val X Xr rw rv s.val →
      ∀ i ∈ ({fav ω,riv ω}:Set (Fin N)), |need t s i-χ| ≤ dχ)
    (F : ℝ → ℝ) (LF drep delay : ℝ) (hLF : 0 ≤ LF)
    (scale : ∀ Γ, |Γ-χ*(1-Tr/Tf)| ≤ (dx+dχ)*(1+Tr/Tf) →
      |F Γ-F (χ*(1-Tr/Tf))| ≤ LF*|Γ-χ*(1-Tr/Tf)|)
    (slot : Ω → ℕ) (band : Set (Fin N)) (report_w : Fin N) (ell : Fin N → ℝ)
    (L U : Ω → ℝ) (times : ∀ ω ∈ stream, 0 ≤ L ω ∧ L ω ≤ U ω ∧ U ω ≤ H)
    (reportScore reportError : Ω → ℝ → Fin N → ℝ)
    (report_read : ∀ ω ∈ stream, ∀ t ∈ Icc (0:ℝ) H,
      ∀ s : PhysicalState N n T Λ, InCorridorBox (E.start.state ω).val X Xr rw rv s.val → ∀ j,
      |E.mind.reads.output (physicalReadState j s)-reportScore ω t j| ≤ reportError ω t j)
    (report_release : ∀ ω ∈ stream,
      ((E.supportHistory ω).native H false).release (slot ω) ∈ Icc (0:ℝ) (U ω))
    (before : ∀ ω ∈ stream, ∀ t ∈ Ico (0:ℝ) (L ω),
      ((E.supportHistory ω).native H false).release (slot ω) ≤ t → ∀ j,
      E.mind.reads.outputs j=true → reportScore ω t j+reportError ω t j < E.mind.reads.actionBar)
    (report_output : E.mind.reads.outputs report_w=true)
    (qualifies : ∀ ω ∈ stream, E.mind.reads.actionBar ≤ reportScore ω (U ω) report_w-reportError ω (U ω) report_w)
    (outside : ∀ ω ∈ stream, ∀ t ∈ Icc (L ω) (U ω), ∀ j, E.mind.reads.outputs j=true → j ∉ band →
      reportScore ω t j+reportError ω t j < E.mind.reads.actionBar ∨
      ∃ i ∈ band, E.mind.reads.outputs i=true ∧ reportScore ω t j+reportError ω t j < reportScore ω t i-reportError ω t i)
    (report_clock : ∀ ω ∈ stream, ∀ ta ∈ Icc
      (r ω+passageTime E.mind.activity.ν Tf 0 (χ-(dx+dχ)))
      (r ω+passageTime E.mind.activity.ν Tf 0 (χ+(dx+dχ))),
      ta ≤ L ω ∧ U ω ≤ ta+delay)
    (bridge : ∀ ω ∈ stream, ∀ ta tr j,
      E.supportRecord H false
        (firstNumberIndex ((E.supportHistory ω).native H false) {fav ω,riv ω} (r ω)) ω=(ta,Sum.inl (fav ω)) →
      tr ∈ Icc (L ω) (U ω) → j ∈ band →
      E.supportRecord H false (slot ω) ω=(tr,Sum.inl j) →
      |ell j-F ((E.supportHistory ω).x ta (fav ω)-(E.supportHistory ω).x ta (riv ω))| ≤ drep) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ stream ∧
      1-min 1 (failure+∑ c ∈ Finset.univ.filter (fun c ↦ loading c ≠ 0),
        2*Real.exp (-(allowance c^2/(2*loading c^2*H)))) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, ∃ ta ∈ Icc
        (r ω+passageTime E.mind.activity.ν Tf 0 (χ-(dx+dχ)))
        (r ω+passageTime E.mind.activity.ν Tf 0 (χ+(dx+dχ))),
        E.supportRecord H false
          (firstNumberIndex ((E.supportHistory ω).native H false) {fav ω,riv ω} (r ω)) ω=(ta,Sum.inl (fav ω)) ∧
        |((E.supportHistory ω).x ta (fav ω)-(E.supportHistory ω).x ta (riv ω))-χ*(1-Tr/Tf)| ≤ (dx+dχ)*(1+Tr/Tf) ∧
        ∃ tr ∈ Icc (L ω) (U ω), ∃ j ∈ band,
          E.supportRecord H false (slot ω) ω=(tr,Sum.inl j) ∧
          ta ≤ tr ∧ tr ≤ ta+delay ∧
          |ell j-F (χ*(1-Tr/Tf))| ≤ LF*((dx+dχ)*(1+Tr/Tf))+drep :=
  Judgment.fee_native_transfer E H hH stream hstream failure hmass X Xr rw rv KW Kv bx bW bv lam allowance loading ha hax haW hav htrace htrace0 hrate hKW hKv relation value amplitude hcloseW hclosev hclosex fav riv r hr output Tf Tr χ dx dχ hTr hTf he hχ hreach margin deadline answer_release start startError initial Z d hZ reference_integrable error_integrable support held activity_budget need read_shape requirement_budget F LF drep delay hLF scale slot band report_w ell L U times reportScore reportError report_read report_release before report_output qualifies outside report_clock bridge

/-- 15.15; ORDER L59. VN9.8 for the original finite answer and rating comparison: D is the
actual completed-answer and in-time rating event, C actual correctness,
and Q the actual native rating. Measurability/integrability and label ranges
are instrument regularity; small_failure is the computed own-noise budget.
Derives positive completion mass and all three conditional calibration
bounds including their denominator. Failed certificates may depend
arbitrarily on the question key. The inherited VN9.6--VN9.7 conditions have
the scope explained by result_15_15_finite_comparison_L59.
P: Ω, its measurable instance, N, n, T, Λ, J and their finite instances;
E, H, stream, failure, X, Xr, rw, rv, KW, Kv, bx, bW, bv, lam, allowance, loading, fav, riv, r,
Tf, Tr, χ, dx, dχ, start, startError, Z, d, need, F, LF, drep, delay, slot, band, report_w,
ell, L, U, reportScore, reportError, key.
E: hH, hstream, hmass, ha, hax, haW, hav, htrace, htrace0, hrate, hKW, hKv, relation, value,
amplitude, hcloseW, hclosev, hclosex, hr, output, hTr, hTf, he, hχ, hreach, margin, deadline,
answer_release, initial, hZ, reference_integrable, error_integrable, support, held,
activity_budget, read_shape, requirement_budget, hLF, scale, times, report_read,
report_release, before, report_output, qualifies, outside, report_clock, bridge,
completed_measurable, rating_integrable, labels, reference_range, small_failure, rating_budget.
U: none. Each hypothesis is retained; detailed source mapping is in L59.md. -/
theorem result_15_15_finite_calibration_L59
    (E : StateExperiment Ω N n T Λ J)
    (H : ℝ≥0)
    (hH : H ≤ E.horizon)
    (stream : Set Ω)
    (hstream : MeasurableSet stream)
    (failure : ℝ)
    (hmass : 1-failure ≤ E.ground.μ.real stream)
    (X Xr rw rv KW Kv bx bW bv lam : ℝ)
    (allowance loading : CoordinateIndex (Fin N) n T Λ → ℝ)
    (ha : ∀ c, 0 < allowance c)
    (hax : ∀ i, allowance (.inr (.inl i)) ≤ bx)
    (haW : ∀ i j, allowance (.inl (i,j)) ≤ bW)
    (hav : ∀ i b a, allowance (.inr (.inr (.inl (i,b,a)))) ≤ bv)
    (htrace : X ≤ Xr)
    (htrace0 : ∀ ω ∈ stream, ∀ i l, mindTrace (E.start.state ω).val i l ≤ Xr)
    (hrate : ∀ l, E.mind.drift.rate l ≤ lam)
    (hKW : 0 ≤ KW)
    (hKv : 0 ≤ Kv)
    (relation : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) H, ∀ s,
      InCorridorBox (E.start.state ω).val X Xr rw rv s → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i j,
      |assembledDrift E.mind.drift ((E.supportHistory ω).input t) q s (.inl (i,j))| ≤ KW)
    (value : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) H, ∀ s,
      InCorridorBox (E.start.state ω).val X Xr rw rv s → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i b a,
      |assembledDrift E.mind.drift ((E.supportHistory ω).input t) q s
        (.inr (.inr (.inl (i,b,a))))| ≤ Kv)
    (amplitude : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) H, ∀ s,
      PhysicalMindState s → InCorridorBox (E.start.state ω).val X Xr rw rv s →
      ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ c,
      ∑ j, (E.mind.amplitude (s,(E.supportHistory ω).input t,q) c j)^2 ≤ loading c^2)
    (hcloseW : KW*H+bW < rw)
    (hclosev : Kv*H+bv < rv)
    (hclosex : ∀ ω ∈ stream, ∀ i,
      max (mindActivity (E.start.state ω).val i) (1-E.mind.drift.activity.g)+2*bx ≤ X)
    (fav riv : Ω → Fin N) (r : Ω → ℝ)
    (hr : ∀ ω ∈ stream, 0 ≤ r ω)
    (output : ∀ ω ∈ stream, E.mind.reads.outputs (fav ω)=true ∧ E.mind.reads.outputs (riv ω)=true)
    (Tf Tr χ dx dχ : ℝ) (hTr : 0 < Tr) (hTf : Tr < Tf)
    (he : 0 < dx+dχ) (hχ : dx+dχ < χ) (hreach : χ+(dx+dχ) < Tf)
    (margin : (dx+dχ)*(1+Tr/Tf) < χ*(1-Tr/Tf))
    (deadline : ∀ ω ∈ stream, r ω+passageTime E.mind.activity.ν Tf 0 (χ+(dx+dχ)) ≤ H)
    (answer_release : ∀ ω ∈ stream, ((E.supportHistory ω).native H false).release
      (firstNumberIndex ((E.supportHistory ω).native H false) {fav ω,riv ω} (r ω)) ≤ r ω)
    (start startError : Ω → Fin N → ℝ)
    (initial : ∀ ω ∈ stream, ∀ i, |mindActivity (E.start.state ω).val i-start ω i| ≤ startError ω i)
    (Z d : Ω → ℝ → Fin N → ℝ)
    (hZ : ∀ ω ∈ stream, ∀ t ∈ Icc (0:ℝ) H, ∀ i, 0 ≤ Z ω t i)
    (reference_integrable : ∀ ω ∈ stream, ∀ i, IntervalIntegrable
      (fun t ↦ normalizedTarget E.mind.activity.σ E.mind.activity.g (Z ω t) i) volume 0 H)
    (error_integrable : ∀ ω ∈ stream, ∀ i, IntervalIntegrable
      (fun t ↦ comparisonTargetError E.mind.activity.σ (Z ω t) (d ω t) i) volume 0 H)
    (support : ∀ ω ∈ stream, ∀ t ∈ Icc (0:ℝ) (feeCut E H fav riv r ω),
      ∀ s, InCorridorBox (E.start.state ω).val X Xr rw rv s →
      ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0,1}:Set ℝ)) → ∀ i,
        |assembledInputs E.mind.drift ((E.supportHistory ω).input t) q s i-Z ω t i| ≤ d ω t i)
    (held : ∀ ω ∈ stream, ∀ t ∈ Icc (r ω) H,
      pendingReference E (start ω) (Z ω) (fav ω) t=referenceActivity E.mind.activity.ν Tf 0 (t-r ω) ∧
      pendingReference E (start ω) (Z ω) (riv ω) t=referenceActivity E.mind.activity.ν Tr 0 (t-r ω))
    (activity_budget : ∀ ω ∈ stream, ∀ t ∈ Icc (r ω) H,
      pendingActivityBill E (startError ω) (Z ω) (d ω) allowance (fav ω) t ≤ dx ∧
      pendingActivityBill E (startError ω) (Z ω) (d ω) allowance (riv ω) t ≤ dx)
    (need : ℝ → PhysicalState N n T Λ → Fin N → ℝ)
    (read_shape : ∀ ω ∈ stream, ∀ t ∈ Icc (r ω) (feeCut E H fav riv r ω),
      ∀ s : PhysicalState N n T Λ, InCorridorBox (E.start.state ω).val X Xr rw rv s.val →
      ∀ i ∈ ({fav ω,riv ω}:Set (Fin N)),
      E.mind.reads.output (physicalReadState i s)=mindActivity s.val i+E.mind.reads.actionBar-need t s i)
    (requirement_budget : ∀ ω ∈ stream, ∀ t ∈ Icc (r ω) (feeCut E H fav riv r ω),
      ∀ s : PhysicalState N n T Λ, InCorridorBox (E.start.state ω).val X Xr rw rv s.val →
      ∀ i ∈ ({fav ω,riv ω}:Set (Fin N)), |need t s i-χ| ≤ dχ)
    (F : ℝ → ℝ) (LF drep delay : ℝ) (hLF : 0 ≤ LF)
    (scale : ∀ Γ, |Γ-χ*(1-Tr/Tf)| ≤ (dx+dχ)*(1+Tr/Tf) →
      |F Γ-F (χ*(1-Tr/Tf))| ≤ LF*|Γ-χ*(1-Tr/Tf)|)
    (slot : Ω → ℕ) (band : Set (Fin N)) (report_w : Fin N) (ell : Fin N → ℝ)
    (L U : Ω → ℝ) (times : ∀ ω ∈ stream, 0 ≤ L ω ∧ L ω ≤ U ω ∧ U ω ≤ H)
    (reportScore reportError : Ω → ℝ → Fin N → ℝ)
    (report_read : ∀ ω ∈ stream, ∀ t ∈ Icc (0:ℝ) H,
      ∀ s : PhysicalState N n T Λ, InCorridorBox (E.start.state ω).val X Xr rw rv s.val → ∀ j,
      |E.mind.reads.output (physicalReadState j s)-reportScore ω t j| ≤ reportError ω t j)
    (report_release : ∀ ω ∈ stream,
      ((E.supportHistory ω).native H false).release (slot ω) ∈ Icc (0:ℝ) (U ω))
    (before : ∀ ω ∈ stream, ∀ t ∈ Ico (0:ℝ) (L ω),
      ((E.supportHistory ω).native H false).release (slot ω) ≤ t → ∀ j,
      E.mind.reads.outputs j=true → reportScore ω t j+reportError ω t j < E.mind.reads.actionBar)
    (report_output : E.mind.reads.outputs report_w=true)
    (qualifies : ∀ ω ∈ stream, E.mind.reads.actionBar ≤ reportScore ω (U ω) report_w-reportError ω (U ω) report_w)
    (outside : ∀ ω ∈ stream, ∀ t ∈ Icc (L ω) (U ω), ∀ j, E.mind.reads.outputs j=true → j ∉ band →
      reportScore ω t j+reportError ω t j < E.mind.reads.actionBar ∨
      ∃ i ∈ band, E.mind.reads.outputs i=true ∧ reportScore ω t j+reportError ω t j < reportScore ω t i-reportError ω t i)
    (report_clock : ∀ ω ∈ stream, ∀ ta ∈ Icc
      (r ω+passageTime E.mind.activity.ν Tf 0 (χ-(dx+dχ)))
      (r ω+passageTime E.mind.activity.ν Tf 0 (χ+(dx+dχ))),
      ta ≤ L ω ∧ U ω ≤ ta+delay)
    (bridge : ∀ ω ∈ stream, ∀ ta tr j,
      E.supportRecord H false
        (firstNumberIndex ((E.supportHistory ω).native H false) {fav ω,riv ω} (r ω)) ω=(ta,Sum.inl (fav ω)) →
      tr ∈ Icc (L ω) (U ω) → j ∈ band →
      E.supportRecord H false (slot ω) ω=(tr,Sum.inl j) →
      |ell j-F ((E.supportHistory ω).x ta (fav ω)-(E.supportHistory ω).x ta (riv ω))| ≤ drep)
    (key : Ω → Fin N)
    (completed_measurable : MeasurableSet (feeCompleted E H fav riv r slot band delay))
    (rating_integrable : IntegrableOn (feeRating E H slot ell) (feeCompleted E H fav riv r slot band delay) E.ground.μ)
    (labels : ∀ j ∈ band, ell j ∈ Icc (1/2:ℝ) 1)
    (reference_range : F (χ*(1-Tr/Tf)) ∈ Icc (1/2:ℝ) 1)
    (small_failure : min 1 (failure+∑ c ∈ Finset.univ.filter (fun c ↦ loading c ≠ 0), 2*Real.exp (-(allowance c^2/(2*loading c^2*H)))) < 1)
    (rating_budget : 0 ≤ LF*((dx+dχ)*(1+Tr/Tf))+drep) :
    let D := feeCompleted E H fav riv r slot band delay
    let Q := feeRating E H slot ell
    let C := {ω | (feeAnswerRecord E H fav riv r ω).2=Sum.inl (key ω)}
    let p := E.ground.μ.real {ω | key ω=fav ω}
    let ε := min 1 (failure+∑ c ∈ Finset.univ.filter (fun c ↦ loading c ≠ 0), 2*Real.exp (-(allowance c^2/(2*loading c^2*H))))
    let dQ := LF*((dx+dχ)*(1+Tr/Tf))+drep
    0 < E.ground.μ.real D ∧
      |E.ground.μ.real (D ∩ C)/E.ground.μ.real D-p| ≤ 2*ε/(1-ε) ∧
      |(∫ ω in D,Q ω ∂E.ground.μ)/E.ground.μ.real D-F (χ*(1-Tr/Tf))| ≤ (dQ+ε/2)/(1-ε) ∧
      |((∫ ω in D,Q ω ∂E.ground.μ)/E.ground.μ.real D-E.ground.μ.real (D ∩ C)/E.ground.μ.real D)-
        (F (χ*(1-Tr/Tf))-p)| ≤ (dQ+(5/2)*ε)/(1-ε) :=
  Judgment.fee_native_calibration E H hH stream hstream failure hmass X Xr rw rv KW Kv bx bW bv lam allowance loading ha hax haW hav htrace htrace0 hrate hKW hKv relation value amplitude hcloseW hclosev hclosex fav riv r hr output Tf Tr χ dx dχ hTr hTf he hχ hreach margin deadline answer_release start startError initial Z d hZ reference_integrable error_integrable support held activity_budget need read_shape requirement_budget F LF drep delay hLF scale slot band report_w ell L U times reportScore reportError report_read report_release before report_output qualifies outside report_clock bridge key completed_measurable rating_integrable labels reference_range small_failure rating_budget

/-- 15.15; ORDER L59. The conditional common-fee reversal on the same question keys, cue-preferred
answers and confidence scale. common_ground couples the received-stream
law without independence; common_cost is the stated learned common-cost
route. γpos and dose_order order that cost. separated is the source's strict
reference confidence/accuracy margin with the derived VN9.8 error bill.
The full original own-noise histories yield underconfidence at the low fee,
overconfidence at the high fee, completion positivity, an explicit bound
on the change in conditional accuracy and a joint same-answer event.
No fixed actual accuracy or native record is assumed. Each arm has the
inherited complete VN9.6--VN9.8 conditions explained by the preceding tags.
P: Ω, its measurable instance, N, n, T, Λ, J and their finite instances;
fav, riv, key, F, E, H, stream, failure, X, Xr, rw, rv, KW, Kv, bx, bW, bv, lam, allowance,
loading, r, Tf, Tr, χ, dx, dχ, start, startError, Z, d, need, LF, drep, delay, slot, band,
report_w, ell, L, U, reportScore, reportError, χ0, γ, dose.
E: hH, hstream, hmass, ha, hax, haW, hav, htrace, htrace0, hrate, hKW, hKv, relation, value,
amplitude, hcloseW, hclosev, hclosex, hr, output, hTr, hTf, he, hχ, hreach, margin, deadline,
answer_release, initial, hZ, reference_integrable, error_integrable, support, held,
activity_budget, read_shape, requirement_budget, hLF, scale, times, report_read,
report_release, before, report_output, qualifies, outside, report_clock, bridge,
completed_measurable, rating_integrable, labels, reference_range, small_failure, rating_budget,
common_ground, γpos, dose_order, common_cost, separated.
U: none. Each hypothesis is retained; detailed source mapping is in L59.md. -/
theorem result_15_15_common_fee_reversal_L59
    (fav riv key : Ω → Fin N) (F : ℝ → ℝ)
    (E : (arm : Bool) → StateExperiment Ω N n T Λ J)
    (H : (arm : Bool) → ℝ≥0)
    (hH : (arm : Bool) → (H arm) ≤ (E arm).horizon)
    (stream : (arm : Bool) → Set Ω)
    (hstream : (arm : Bool) → MeasurableSet (stream arm))
    (failure : (arm : Bool) → ℝ)
    (hmass : (arm : Bool) → 1-(failure arm) ≤ (E arm).ground.μ.real (stream arm))
    (X Xr rw rv KW Kv bx bW bv lam : (arm : Bool) → ℝ)
    (allowance loading : (arm : Bool) → CoordinateIndex (Fin N) n T Λ → ℝ)
    (ha : (arm : Bool) → ∀ c, 0 < (allowance arm) c)
    (hax : (arm : Bool) → ∀ i, (allowance arm) (.inr (.inl i)) ≤ (bx arm))
    (haW : (arm : Bool) → ∀ i j, (allowance arm) (.inl (i,j)) ≤ (bW arm))
    (hav : (arm : Bool) → ∀ i b a, (allowance arm) (.inr (.inr (.inl (i,b,a)))) ≤ (bv arm))
    (htrace : (arm : Bool) → (X arm) ≤ (Xr arm))
    (htrace0 : (arm : Bool) → ∀ ω ∈ (stream arm), ∀ i l, mindTrace ((E arm).start.state ω).val i l ≤ (Xr arm))
    (hrate : (arm : Bool) → ∀ l, (E arm).mind.drift.rate l ≤ (lam arm))
    (hKW : (arm : Bool) → 0 ≤ (KW arm))
    (hKv : (arm : Bool) → 0 ≤ (Kv arm))
    (relation : (arm : Bool) → ∀ ω ∈ (stream arm), ∀ t ∈ Icc (0 : ℝ) (H arm), ∀ s,
      InCorridorBox ((E arm).start.state ω).val (X arm) (Xr arm) (rw arm) (rv arm) s → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i j,
      |assembledDrift (E arm).mind.drift (((E arm).supportHistory ω).input t) q s (.inl (i,j))| ≤ (KW arm))
    (value : (arm : Bool) → ∀ ω ∈ (stream arm), ∀ t ∈ Icc (0 : ℝ) (H arm), ∀ s,
      InCorridorBox ((E arm).start.state ω).val (X arm) (Xr arm) (rw arm) (rv arm) s → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i b a,
      |assembledDrift (E arm).mind.drift (((E arm).supportHistory ω).input t) q s
        (.inr (.inr (.inl (i,b,a))))| ≤ (Kv arm))
    (amplitude : (arm : Bool) → ∀ ω ∈ (stream arm), ∀ t ∈ Icc (0 : ℝ) (H arm), ∀ s,
      PhysicalMindState s → InCorridorBox ((E arm).start.state ω).val (X arm) (Xr arm) (rw arm) (rv arm) s →
      ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ c,
      ∑ j, ((E arm).mind.amplitude (s,((E arm).supportHistory ω).input t,q) c j)^2 ≤ (loading arm) c^2)
    (hcloseW : (arm : Bool) → (KW arm)*(H arm)+(bW arm) < (rw arm))
    (hclosev : (arm : Bool) → (Kv arm)*(H arm)+(bv arm) < (rv arm))
    (hclosex : (arm : Bool) → ∀ ω ∈ (stream arm), ∀ i,
      max (mindActivity ((E arm).start.state ω).val i) (1-(E arm).mind.drift.activity.g)+2*(bx arm) ≤ (X arm))
    (r : (arm : Bool) → Ω → ℝ)
    (hr : (arm : Bool) → ∀ ω ∈ (stream arm), 0 ≤ (r arm) ω)
    (output : (arm : Bool) → ∀ ω ∈ (stream arm), (E arm).mind.reads.outputs (fav ω)=true ∧ (E arm).mind.reads.outputs (riv ω)=true)
    (Tf Tr χ dx dχ : (arm : Bool) → ℝ)
    (hTr : (arm : Bool) → 0 < (Tr arm))
    (hTf : (arm : Bool) → (Tr arm) < (Tf arm))
    (he : (arm : Bool) → 0 < (dx arm)+(dχ arm))
    (hχ : (arm : Bool) → (dx arm)+(dχ arm) < (χ arm))
    (hreach : (arm : Bool) → (χ arm)+((dx arm)+(dχ arm)) < (Tf arm))
    (margin : (arm : Bool) → ((dx arm)+(dχ arm))*(1+(Tr arm)/(Tf arm)) < (χ arm)*(1-(Tr arm)/(Tf arm)))
    (deadline : (arm : Bool) → ∀ ω ∈ (stream arm), (r arm) ω+passageTime (E arm).mind.activity.ν (Tf arm) 0 ((χ arm)+((dx arm)+(dχ arm))) ≤ (H arm))
    (answer_release : (arm : Bool) → ∀ ω ∈ (stream arm), (((E arm).supportHistory ω).native (H arm) false).release
      (firstNumberIndex (((E arm).supportHistory ω).native (H arm) false) {fav ω,riv ω} ((r arm) ω)) ≤ (r arm) ω)
    (start startError : (arm : Bool) → Ω → Fin N → ℝ)
    (initial : (arm : Bool) → ∀ ω ∈ (stream arm), ∀ i, |mindActivity ((E arm).start.state ω).val i-(start arm) ω i| ≤ (startError arm) ω i)
    (Z d : (arm : Bool) → Ω → ℝ → Fin N → ℝ)
    (hZ : (arm : Bool) → ∀ ω ∈ (stream arm), ∀ t ∈ Icc (0:ℝ) (H arm), ∀ i, 0 ≤ (Z arm) ω t i)
    (reference_integrable : (arm : Bool) → ∀ ω ∈ (stream arm), ∀ i, IntervalIntegrable
      (fun t ↦ normalizedTarget (E arm).mind.activity.σ (E arm).mind.activity.g ((Z arm) ω t) i) volume 0 (H arm))
    (error_integrable : (arm : Bool) → ∀ ω ∈ (stream arm), ∀ i, IntervalIntegrable
      (fun t ↦ comparisonTargetError (E arm).mind.activity.σ ((Z arm) ω t) ((d arm) ω t) i) volume 0 (H arm))
    (support : (arm : Bool) → ∀ ω ∈ (stream arm), ∀ t ∈ Icc (0:ℝ) (feeCut (E arm) (H arm) fav riv (r arm) ω),
      ∀ s, InCorridorBox ((E arm).start.state ω).val (X arm) (Xr arm) (rw arm) (rv arm) s →
      ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0,1}:Set ℝ)) → ∀ i,
        |assembledInputs (E arm).mind.drift (((E arm).supportHistory ω).input t) q s i-(Z arm) ω t i| ≤ (d arm) ω t i)
    (held : (arm : Bool) → ∀ ω ∈ (stream arm), ∀ t ∈ Icc ((r arm) ω) (H arm),
      pendingReference (E arm) ((start arm) ω) ((Z arm) ω) (fav ω) t=referenceActivity (E arm).mind.activity.ν (Tf arm) 0 (t-(r arm) ω) ∧
      pendingReference (E arm) ((start arm) ω) ((Z arm) ω) (riv ω) t=referenceActivity (E arm).mind.activity.ν (Tr arm) 0 (t-(r arm) ω))
    (activity_budget : (arm : Bool) → ∀ ω ∈ (stream arm), ∀ t ∈ Icc ((r arm) ω) (H arm),
      pendingActivityBill (E arm) ((startError arm) ω) ((Z arm) ω) ((d arm) ω) (allowance arm) (fav ω) t ≤ (dx arm) ∧
      pendingActivityBill (E arm) ((startError arm) ω) ((Z arm) ω) ((d arm) ω) (allowance arm) (riv ω) t ≤ (dx arm))
    (need : (arm : Bool) → ℝ → PhysicalState N n T Λ → Fin N → ℝ)
    (read_shape : (arm : Bool) → ∀ ω ∈ (stream arm), ∀ t ∈ Icc ((r arm) ω) (feeCut (E arm) (H arm) fav riv (r arm) ω),
      ∀ s : PhysicalState N n T Λ, InCorridorBox ((E arm).start.state ω).val (X arm) (Xr arm) (rw arm) (rv arm) s.val →
      ∀ i ∈ ({fav ω,riv ω}:Set (Fin N)),
      (E arm).mind.reads.output (physicalReadState i s)=mindActivity s.val i+(E arm).mind.reads.actionBar-(need arm) t s i)
    (requirement_budget : (arm : Bool) → ∀ ω ∈ (stream arm), ∀ t ∈ Icc ((r arm) ω) (feeCut (E arm) (H arm) fav riv (r arm) ω),
      ∀ s : PhysicalState N n T Λ, InCorridorBox ((E arm).start.state ω).val (X arm) (Xr arm) (rw arm) (rv arm) s.val →
      ∀ i ∈ ({fav ω,riv ω}:Set (Fin N)), |(need arm) t s i-(χ arm)| ≤ (dχ arm))
    (LF drep delay : (arm : Bool) → ℝ)
    (hLF : (arm : Bool) → 0 ≤ (LF arm))
    (scale : (arm : Bool) → ∀ Γ, |Γ-(χ arm)*(1-(Tr arm)/(Tf arm))| ≤ ((dx arm)+(dχ arm))*(1+(Tr arm)/(Tf arm)) →
      |F Γ-F ((χ arm)*(1-(Tr arm)/(Tf arm)))| ≤ (LF arm)*|Γ-(χ arm)*(1-(Tr arm)/(Tf arm))|)
    (slot : (arm : Bool) → Ω → ℕ)
    (band : (arm : Bool) → Set (Fin N))
    (report_w : (arm : Bool) → Fin N)
    (ell : (arm : Bool) → Fin N → ℝ)
    (L U : (arm : Bool) → Ω → ℝ)
    (times : (arm : Bool) → ∀ ω ∈ (stream arm), 0 ≤ (L arm) ω ∧ (L arm) ω ≤ (U arm) ω ∧ (U arm) ω ≤ (H arm))
    (reportScore reportError : (arm : Bool) → Ω → ℝ → Fin N → ℝ)
    (report_read : (arm : Bool) → ∀ ω ∈ (stream arm), ∀ t ∈ Icc (0:ℝ) (H arm),
      ∀ s : PhysicalState N n T Λ, InCorridorBox ((E arm).start.state ω).val (X arm) (Xr arm) (rw arm) (rv arm) s.val → ∀ j,
      |(E arm).mind.reads.output (physicalReadState j s)-(reportScore arm) ω t j| ≤ (reportError arm) ω t j)
    (report_release : (arm : Bool) → ∀ ω ∈ (stream arm),
      (((E arm).supportHistory ω).native (H arm) false).release ((slot arm) ω) ∈ Icc (0:ℝ) ((U arm) ω))
    (before : (arm : Bool) → ∀ ω ∈ (stream arm), ∀ t ∈ Ico (0:ℝ) ((L arm) ω),
      (((E arm).supportHistory ω).native (H arm) false).release ((slot arm) ω) ≤ t → ∀ j,
      (E arm).mind.reads.outputs j=true → (reportScore arm) ω t j+(reportError arm) ω t j < (E arm).mind.reads.actionBar)
    (report_output : (arm : Bool) → (E arm).mind.reads.outputs (report_w arm)=true)
    (qualifies : (arm : Bool) → ∀ ω ∈ (stream arm), (E arm).mind.reads.actionBar ≤ (reportScore arm) ω ((U arm) ω) (report_w arm)-(reportError arm) ω ((U arm) ω) (report_w arm))
    (outside : (arm : Bool) → ∀ ω ∈ (stream arm), ∀ t ∈ Icc ((L arm) ω) ((U arm) ω), ∀ j, (E arm).mind.reads.outputs j=true → j ∉ (band arm) →
      (reportScore arm) ω t j+(reportError arm) ω t j < (E arm).mind.reads.actionBar ∨
      ∃ i ∈ (band arm), (E arm).mind.reads.outputs i=true ∧ (reportScore arm) ω t j+(reportError arm) ω t j < (reportScore arm) ω t i-(reportError arm) ω t i)
    (report_clock : (arm : Bool) → ∀ ω ∈ (stream arm), ∀ ta ∈ Icc
      ((r arm) ω+passageTime (E arm).mind.activity.ν (Tf arm) 0 ((χ arm)-((dx arm)+(dχ arm))))
      ((r arm) ω+passageTime (E arm).mind.activity.ν (Tf arm) 0 ((χ arm)+((dx arm)+(dχ arm)))),
      ta ≤ (L arm) ω ∧ (U arm) ω ≤ ta+(delay arm))
    (bridge : (arm : Bool) → ∀ ω ∈ (stream arm), ∀ ta tr j,
      (E arm).supportRecord (H arm) false
        (firstNumberIndex (((E arm).supportHistory ω).native (H arm) false) {fav ω,riv ω} ((r arm) ω)) ω=(ta,Sum.inl (fav ω)) →
      tr ∈ Icc ((L arm) ω) ((U arm) ω) → j ∈ (band arm) →
      (E arm).supportRecord (H arm) false ((slot arm) ω) ω=(tr,Sum.inl j) →
      |(ell arm) j-F (((E arm).supportHistory ω).x ta (fav ω)-((E arm).supportHistory ω).x ta (riv ω))| ≤ (drep arm))
    (completed_measurable : (arm : Bool) → MeasurableSet (feeCompleted (E arm) (H arm) fav riv (r arm) (slot arm) (band arm) (delay arm)))
    (rating_integrable : (arm : Bool) → IntegrableOn (feeRating (E arm) (H arm) (slot arm) (ell arm)) (feeCompleted (E arm) (H arm) fav riv (r arm) (slot arm) (band arm) (delay arm)) (E arm).ground.μ)
    (labels : (arm : Bool) → ∀ j ∈ (band arm), (ell arm) j ∈ Icc (1/2:ℝ) 1)
    (reference_range : (arm : Bool) → F ((χ arm)*(1-(Tr arm)/(Tf arm))) ∈ Icc (1/2:ℝ) 1)
    (small_failure : (arm : Bool) → min 1 ((failure arm)+∑ c ∈ Finset.univ.filter (fun c ↦ (loading arm) c ≠ 0), 2*Real.exp (-((allowance arm) c^2/(2*(loading arm) c^2*(H arm))))) < 1)
    (rating_budget : (arm : Bool) → 0 ≤ (LF arm)*(((dx arm)+(dχ arm))*(1+(Tr arm)/(Tf arm)))+(drep arm))
    (common_ground : ∀ arm, (E arm).ground.μ=(E false).ground.μ)
    (χ0 γ : ℝ) (dose : Bool → ℝ) (γpos : 0 < γ) (dose_order : dose false < dose true)
    (common_cost : ∀ arm, χ arm=χ0+γ*dose arm)
    (separated :
      let p := (E false).ground.μ.real {ω | key ω=fav ω}
      let ε := fun arm ↦ min 1 (failure arm+∑ c ∈ Finset.univ.filter (fun c ↦ loading arm c ≠ 0), 2*Real.exp (-(allowance arm c^2/(2*loading arm c^2*H arm))))
      let dQ := fun arm ↦ LF arm*((dx arm+dχ arm)*(1+Tr arm/Tf arm))+drep arm
      F (χ false*(1-Tr false/Tf false))+(dQ false+(5/2)*ε false)/(1-ε false) < p ∧
      p < F (χ true*(1-Tr true/Tf true))-(dQ true+(5/2)*ε true)/(1-ε true)) :
    let D := fun arm ↦ feeCompleted (E arm) (H arm) fav riv (r arm) (slot arm) (band arm) (delay arm)
    let Q := fun arm ↦ feeRating (E arm) (H arm) (slot arm) (ell arm)
    let C := fun arm ↦ {ω | (feeAnswerRecord (E arm) (H arm) fav riv (r arm) ω).2=Sum.inl (key ω)}
    let gap := fun arm ↦ (∫ ω in D arm,Q arm ω ∂(E arm).ground.μ)/(E arm).ground.μ.real (D arm)-
      (E arm).ground.μ.real (D arm ∩ C arm)/(E arm).ground.μ.real (D arm)
    let ε := fun arm ↦ min 1 (failure arm+∑ c ∈ Finset.univ.filter (fun c ↦ loading arm c ≠ 0), 2*Real.exp (-(allowance arm c^2/(2*loading arm c^2*H arm))))
    χ false < χ true ∧
    0 < (E false).ground.μ.real (D false) ∧ 0 < (E true).ground.μ.real (D true) ∧
    gap false < 0 ∧ 0 < gap true ∧
    |(E false).ground.μ.real (D false ∩ C false)/(E false).ground.μ.real (D false)-
      (E true).ground.μ.real (D true ∩ C true)/(E true).ground.μ.real (D true)| ≤
      2*ε false/(1-ε false)+2*ε true/(1-ε true) ∧
    1-ε false-ε true ≤ (E false).ground.μ.real {ω | ∀ arm, ∃ ta tr j,
      feeAnswerRecord (E arm) (H arm) fav riv (r arm) ω=(ta,Sum.inl (fav ω)) ∧
      (E arm).supportRecord (H arm) false (slot arm ω) ω=(tr,Sum.inl j) ∧
      ta ≤ tr ∧ tr ≤ H arm ∧ tr ≤ ta+delay arm} :=
  Judgment.fee_calibration_reversal fav riv key F E H hH stream hstream failure hmass X Xr rw rv KW Kv bx bW bv lam allowance loading ha hax haW hav htrace htrace0 hrate hKW hKv relation value amplitude hcloseW hclosev hclosex r hr output Tf Tr χ dx dχ hTr hTf he hχ hreach margin deadline answer_release start startError initial Z d hZ reference_integrable error_integrable support held activity_budget need read_shape requirement_budget LF drep delay hLF scale slot band report_w ell L U times reportScore reportError report_read report_release before report_output qualifies outside report_clock bridge completed_measurable rating_integrable labels reference_range small_failure rating_budget common_ground χ0 γ dose γpos dose_order common_cost separated

end
end MindFormal

/-! ORDER L72: full source signatures, with the per-binder P/E/U inventory in L72.md.
`type_of%` preserves all implicit and explicit binders of each proved conjunct. -/
namespace MindFormal
noncomputable section

/-- 15.13.1; ORDER L72. OC1.13–17: an admitted moving family has a positive completed-report excess with the declared rating bridge. The full own-loading coefficient certificate also implies positive excess whenever its computed lower margin is positive. The rational neighborhood, positive auxiliary coefficients, unequal value-kind rates, two varying primary ports, native focus and answer returns are proved, not postulated. The supplied report bridge is the source instrument, not an accuracy assumption.
P: primitive original experiments, grounds, finite indices, parameters and registered instruments.
E: exactly the source holds/certificates in the preserved signatures; each named binder, field and
implicit instance is classified with its source passage in `MindFormal/Chapters/L72.md`. U: none
at this public boundary; internal derived-step inputs are discharged by the composed proofs. -/
theorem result_15_13_overconfidence :
    (type_of% (@MindFormal.LeadConfidence.nonempty_moving_control)) ∧
    (type_of% (@MindFormal.LeadConfidence.own_positive_gap)) ∧
    (type_of% (@MindFormal.LeadConfidence.family_live_parameters)) ∧
    (type_of% (@MindFormal.LeadConfidence.family_primary_vary)) ∧
    (type_of% (@MindFormal.LeadConfidence.family_focus_at_release)) ∧
    (type_of% (@MindFormal.LeadConfidence.returned_answer)) :=
  ⟨@MindFormal.LeadConfidence.nonempty_moving_control,
   @MindFormal.LeadConfidence.own_positive_gap,
   @MindFormal.LeadConfidence.family_live_parameters,
   @MindFormal.LeadConfidence.family_primary_vary,
   @MindFormal.LeadConfidence.family_focus_at_release,
   @MindFormal.LeadConfidence.returned_answer⟩

/-- 15.13.2; ORDER L72. OC1.1–3 and the cue/key counterexample: actual native lead is rival separation at the first answer. Accuracy uses the externally correct native answer. The admitted moving control has identical histories and reports for the two external keys but different accuracies; the rest held comparison derives its finite native event and exact separation. No correct key enters the world or mind.
P: primitive original experiments, grounds, finite indices, parameters and registered instruments.
E: exactly the source holds/certificates in the preserved signatures; each named binder, field and
implicit instance is classified with its source passage in `MindFormal/Chapters/L72.md`. U: none
at this public boundary; internal derived-step inputs are discharged by the composed proofs. -/
theorem result_15_13_lead_vs_accuracy :
    (type_of% (@MindFormal.LeadConfidence.actual_lead_identity)) ∧
    (type_of% (@MindFormal.LeadConfidence.held_native_probability)) ∧
    (type_of% (@MindFormal.LeadConfidence.moving_control_noncalibration)) ∧
    (type_of% (@MindFormal.LeadConfidence.rest_native_lead)) :=
  ⟨@MindFormal.LeadConfidence.actual_lead_identity,
   @MindFormal.LeadConfidence.held_native_probability,
   @MindFormal.LeadConfidence.moving_control_noncalibration,
   @MindFormal.LeadConfidence.rest_native_lead⟩

/-- 15.13.3; ORDER L72. OC1.8–9 and OC1.16–17: at fixed total, threshold, positive contrast noise and lead scale, reducing correct target advantage increases the held native gap. Two original moving experiments inherit a strict hard/easy gap from their full coefficient certificates and the stated source error margin. The printed moving control proves a nonempty compatible pair and its strict numerical margin.
P: primitive original experiments, grounds, finite indices, parameters and registered instruments.
E: exactly the source holds/certificates in the preserved signatures; each named binder, field and
implicit instance is classified with its source passage in `MindFormal/Chapters/L72.md`. U: none
at this public boundary; internal derived-step inputs are discharged by the composed proofs. -/
theorem result_15_13_matched_advantage :
    (type_of% (@MindFormal.LeadConfidence.held_native_directions)) ∧
    (type_of% (@MindFormal.LeadConfidence.paired_own_gap)) ∧
    (type_of% (@MindFormal.LeadConfidence.nonempty_moving_control)) :=
  ⟨@MindFormal.LeadConfidence.held_native_directions,
   @MindFormal.LeadConfidence.paired_own_gap,
   @MindFormal.LeadConfidence.nonempty_moving_control⟩

/-- 15.13.4; ORDER L72. OC1.9 and OC1.16: for every retained scale with F(L)>1/2 there is a positive small-advantage neighborhood with a positive held native gap. A full moving own-loading certificate transfers positivity when its explicitly computed finite error bill is smaller than the reference margin. The admitted moving family realizes the source positive-gap control.
P: primitive original experiments, grounds, finite indices, parameters and registered instruments.
E: exactly the source holds/certificates in the preserved signatures; each named binder, field and
implicit instance is classified with its source passage in `MindFormal/Chapters/L72.md`. U: none
at this public boundary; internal derived-step inputs are discharged by the composed proofs. -/
theorem result_15_13_small_advantage :
    (type_of% (@MindFormal.LeadConfidence.small_native_advantage)) ∧
    (type_of% (@MindFormal.LeadConfidence.own_positive_gap)) ∧
    (type_of% (@MindFormal.LeadConfidence.nonempty_moving_control)) :=
  ⟨@MindFormal.LeadConfidence.small_native_advantage,
   @MindFormal.LeadConfidence.own_positive_gap,
   @MindFormal.LeadConfidence.nonempty_moving_control⟩

/-- 15.13.5; ORDER L72. OC1.6–8: the permitted held comparison gives the actual finite native first-answer law, its constant lead, and the integral/erfi gap. Complete targets, equal opposite positive Brownian activity loading, matched-total starts, open release and exclusion of other outputs are the source holds. Deterministic Gaussian blocks prove finite exit; stopped Ito and the scale boundary-value equation prove the probability, without a supplied exit law.
P: primitive original experiments, grounds, finite indices, parameters and registered instruments.
E: exactly the source holds/certificates in the preserved signatures; each named binder, field and
implicit instance is classified with its source passage in `MindFormal/Chapters/L72.md`. U: none
at this public boundary; internal derived-step inputs are discharged by the composed proofs. -/
theorem result_15_13_held_gap :
    (type_of% (@MindFormal.LeadConfidence.held_native_gap)) ∧
    (type_of% (@MindFormal.LeadConfidence.held_native_probability)) ∧
    (type_of% (@MindFormal.ScalarExit.probability_erfi)) ∧
    (type_of% (@MindFormal.ScalarExit.probability_generator)) :=
  ⟨@MindFormal.LeadConfidence.held_native_gap,
   @MindFormal.LeadConfidence.held_native_probability,
   @MindFormal.ScalarExit.probability_erfi,
   @MindFormal.ScalarExit.probability_generator⟩

/-- 15.13.6; ORDER L72. OC1.9: at positive correct advantage, increasing contrast noise strictly increases the actual held native confidence-accuracy gap. The scale derivative has its strict sign from exponential tilting; the pair theorem transfers it to the original native comparison. Its full hold and instrument binders are retained, and no probability or gap inequality is assumed.
P: primitive original experiments, grounds, finite indices, parameters and registered instruments.
E: exactly the source holds/certificates in the preserved signatures; each named binder, field and
implicit instance is classified with its source passage in `MindFormal/Chapters/L72.md`. U: none
at this public boundary; internal derived-step inputs are discharged by the composed proofs. -/
theorem result_15_13_noise :
    (type_of% (@MindFormal.LeadConfidence.held_native_directions)) ∧
    (type_of% (@MindFormal.ScalarExit.gap_derivative_noise)) ∧
    (type_of% (@MindFormal.ScalarExit.log_ratio_derivative_K)) :=
  ⟨@MindFormal.LeadConfidence.held_native_directions,
   @MindFormal.ScalarExit.gap_derivative_noise,
   @MindFormal.ScalarExit.log_ratio_derivative_K⟩

/-- 15.13.7; ORDER L72. OC1.10: the actual held native gap has derivative twice the difference of the confidence-scale and exit-accuracy derivatives. Complete target derivatives and the finite difference identity are also proved. Two scales satisfying the registered range, zero-lead anchor and monotonicity produce opposite native threshold derivatives, proving the absence of a universal sign.
P: primitive original experiments, grounds, finite indices, parameters and registered instruments.
E: exactly the source holds/certificates in the preserved signatures; each named binder, field and
implicit instance is classified with its source passage in `MindFormal/Chapters/L72.md`. U: none
at this public boundary; internal derived-step inputs are discharged by the composed proofs. -/
theorem result_15_13_threshold :
    (type_of% (@MindFormal.LeadConfidence.held_native_threshold)) ∧
    (type_of% (@MindFormal.ScalarExit.gap_target_derivatives)) ∧
    (type_of% (@MindFormal.ScalarExit.gap_difference)) ∧
    (type_of% (@MindFormal.ScalarExit.endpoint_derivative_normalized)) :=
  ⟨@MindFormal.LeadConfidence.held_native_threshold,
   @MindFormal.ScalarExit.gap_target_derivatives,
   @MindFormal.ScalarExit.gap_difference,
   @MindFormal.ScalarExit.endpoint_derivative_normalized⟩

/-- 15.13.8; ORDER L72. Paragraph 5: the same unsigned native experiment, paired with the stated external cue/key distribution, has gap F(L)-[1-pi+w(2*pi-1)]. Increasing misleading mass strictly increases the gap at positive unsigned advantage. The feasible calibration weight and chance corner are explicit; the source rest comparison has a proved finite native answer. This changes only the key distribution, not an answer process or instrument.
P: primitive original experiments, grounds, finite indices, parameters and registered instruments.
E: exactly the source holds/certificates in the preserved signatures; each named binder, field and
implicit instance is classified with its source passage in `MindFormal/Chapters/L72.md`. U: none
at this public boundary; internal derived-step inputs are discharged by the composed proofs. -/
theorem result_15_13_selection :
    (type_of% (@MindFormal.LeadConfidence.held_native_mixture)) ∧
    (type_of% (@MindFormal.LeadConfidence.mixture_calibration)) ∧
    (type_of% (@MindFormal.LeadConfidence.selection_gap)) ∧
    (type_of% (@MindFormal.LeadConfidence.misleading_selection)) ∧
    (type_of% (@MindFormal.LeadConfidence.chance_mixture)) ∧
    (type_of% (@MindFormal.LeadConfidence.rest_native_lead)) :=
  ⟨@MindFormal.LeadConfidence.held_native_mixture,
   @MindFormal.LeadConfidence.mixture_calibration,
   @MindFormal.LeadConfidence.selection_gap,
   @MindFormal.LeadConfidence.misleading_selection,
   @MindFormal.LeadConfidence.chance_mixture,
   @MindFormal.LeadConfidence.rest_native_lead⟩

/-- 15.13.9; ORDER L72. OC1.11: completed native reports are calibrated exactly when every positive measurable confidence bin has zero conditional residual, equivalently the environment supplies the conditional-expectation calibration condition. Native measurability and integrability are derived. The admitted moving control violates this condition even when the completed population itself is sampled, so representativeness alone does not supply it.
P: primitive original experiments, grounds, finite indices, parameters and registered instruments.
E: exactly the source holds/certificates in the preserved signatures; each named binder, field and
implicit instance is classified with its source passage in `MindFormal/Chapters/L72.md`. U: none
at this public boundary; internal derived-step inputs are discharged by the composed proofs. -/
theorem result_15_13_calibration_condition :
    (type_of% (@MindFormal.LeadConfidence.native_completed_statistics)) ∧
    (type_of% (@MindFormal.LeadConfidence.moving_control_noncalibration)) ∧
    (type_of% (@MindFormal.LeadConfidence.nonempty_moving_control)) :=
  ⟨@MindFormal.LeadConfidence.native_completed_statistics,
   @MindFormal.LeadConfidence.moving_control_noncalibration,
   @MindFormal.LeadConfidence.nonempty_moving_control⟩

/-- 15.13.10; ORDER L72. OC1.4: all four full moving-system stationary mean balances follow from the actual moment increment identities, existing equal stationary moments, and zero-mean integrable innovations. The activity floor term, the complete relation writer and every value kind with its own rate remain. The theorem does not assert that a stationary regime exists or replace products by products of means.
P: primitive original experiments, grounds, finite indices, parameters and registered instruments.
E: exactly the source holds/certificates in the preserved signatures; each named binder, field and
implicit instance is classified with its source passage in `MindFormal/Chapters/L72.md`. U: none
at this public boundary; internal derived-step inputs are discharged by the composed proofs. -/
theorem result_15_13_moving_balances :
    (type_of% (@MindFormal.Judgment.LeadConfidence.moving_writer_balances)) :=
  @MindFormal.Judgment.LeadConfidence.moving_writer_balances

/-- 15.13.11; ORDER L72. OC1.13–18: full own state-dependent coefficient bounds close the moving box and price residual brackets; asymmetric scalar exits give actual native completion, confidence, accuracy and gap intervals. Strict paired and positive margins and the source rational control are derived. A uniform conditional full certificate and the registered completed-record selection law imply the finite-battery conditional Hoeffding bound; no iid reset or conditional-mean lower bound is supplied.
P: primitive original experiments, grounds, finite indices, parameters and registered instruments.
E: exactly the source holds/certificates in the preserved signatures; each named binder, field and
implicit instance is classified with its source passage in `MindFormal/Chapters/L72.md`. U: none
at this public boundary; internal derived-step inputs are discharged by the composed proofs. -/
theorem result_15_13_finite_transfer :
    (type_of% (@MindFormal.LeadConfidence.own_finite_intervals)) ∧
    (type_of% (@MindFormal.LeadConfidence.paired_own_gap)) ∧
    (type_of% (@MindFormal.LeadConfidence.own_positive_gap)) ∧
    (type_of% (@MindFormal.LeadConfidence.uniform_completed_battery)) ∧
    (type_of% (@MindFormal.LeadConfidence.nonempty_moving_control)) ∧
    (type_of% (@MindFormal.LeadConfidence.moving_control_intervals)) ∧
    (type_of% (@MindFormal.LeadConfidence.family_live_parameters)) ∧
    (type_of% (@MindFormal.LeadConfidence.family_primary_vary)) ∧
    (type_of% (@MindFormal.LeadConfidence.family_focus_at_release)) ∧
    (type_of% (@MindFormal.LeadConfidence.returned_answer)) :=
  ⟨@MindFormal.LeadConfidence.own_finite_intervals,
   @MindFormal.LeadConfidence.paired_own_gap,
   @MindFormal.LeadConfidence.own_positive_gap,
   @MindFormal.LeadConfidence.uniform_completed_battery,
   @MindFormal.LeadConfidence.nonempty_moving_control,
   @MindFormal.LeadConfidence.moving_control_intervals,
   @MindFormal.LeadConfidence.family_live_parameters,
   @MindFormal.LeadConfidence.family_primary_vary,
   @MindFormal.LeadConfidence.family_focus_at_release,
   @MindFormal.LeadConfidence.returned_answer⟩

/-- 15.13.12; ORDER L72. OC1.2 and the registered binary instrument: on the original completed native population, item-confidence excess and excess chosen-answer concentration are the same statistic, with the identical completion denominator. Actual answer/report measurability and rating integrability follow from the native records; the theorem also retains the conditional calibration equivalence for every positive confidence bin.
P: primitive original experiments, grounds, finite indices, parameters and registered instruments.
E: exactly the source holds/certificates in the preserved signatures; each named binder, field and
implicit instance is classified with its source passage in `MindFormal/Chapters/L72.md`. U: none
at this public boundary; internal derived-step inputs are discharged by the composed proofs. -/
theorem result_15_13_binary_readings :
    (type_of% (@MindFormal.LeadConfidence.native_completed_statistics)) :=
  @MindFormal.LeadConfidence.native_completed_statistics

end
end MindFormal
