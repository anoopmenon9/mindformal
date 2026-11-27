import MindFormal.Chapters.Ch13.ChoicePreparations.Pool
import MindFormal.Chapters.Ch13.ChoicePreparations.Cycle
import MindFormal.Chapters.Ch13.ChoicePreparations.Awareness
import MindFormal.Chapters.Ch13.FiniteRepresentation.Cases
import MindFormal.Chapters.Ch13.ProspectAssembly
import MindFormal.Chapters.Ch13.DescribedCashMargins
import MindFormal.Chapters.Ch13.DescribedUrn
import MindFormal.Chapters.Ch13.DescribedMonetary
import MindFormal.Chapters.Ch13.DescribedCashAgreement
import MindFormal.Chapters.Ch13.DescribedObligations
import MindFormal.Chapters.Ch13.DescribedComposition
import MindFormal.Chapters.Ch13.DescribedFramingTests
import MindFormal.Chapters.Ch13.HeldRace
import MindFormal.Chapters.Ch13.Requirement
import MindFormal.Chapters.Ch13.Snapshot
import MindFormal.Chapters.Ch13.Transfer
import MindFormal.Chapters.Ch13.Utility
import MindFormal.Chapters.Ch13.CashDirect.Clause
import MindFormal.Chapters.Ch13.ChanceControls.Controls
import MindFormal.Example.ChanceControls.Numerals
import MindTag
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Chapter 13: L31 statements and readings. Existing proofs are applied unchanged.
New clause tags await an independent reader; entry-only tags state their narrower scope. -/
namespace MindFormal
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal BigOperators
universe u_1 u_2 u_3 u_4 u_5 u_6 u_7 u_8

/-- 16.12; ORDER L31. E is any admitted own-noise experiment, omega the draw, H the record horizon,
k any native search and t,i its candidate time/label. The exact iff retains first eligibility,
current full vector-value requirement, maximum current qualified score and fixed priority,
including an already qualified release. Native searches, guards, records and physical
nonnegative activities are constructed, not supplied as winners. Named parameters and
hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`,
`H`, `k`, `t`, `i`. Existing proof: Choice.first_requirement_own. -/
@[clause "16.12" 1 2]
theorem result_16_12_first_requirement
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (H : NNReal) (k : ℕ) (t : ℝ) (i : Fin N) :
    have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
      have S :
        MindFormal.NativeSearch (fun (t : ℝ) => DFunLike.coe (G.reads.guards Bool.false) (DFunLike.coe G.realPath t))
          (fun (t : ℝ) => DFunLike.coe (G.reads.scores Bool.false) (DFunLike.coe G.realPath t))
          ((G.native H.toReal Bool.false).release k) H.toReal :=
        (G.native H.toReal Bool.false).search k;
      S.event = Option.some (t, i) ↔
        (G.native H.toReal Bool.false).release k ≤ t ∧
          t ≤ H.toReal ∧
            (E.mind.reads.outputs i = Bool.true ∧ MindFormal.Choice.requirement E (G.v t i) ≤ WithTop.some (G.x t i)) ∧
              (∀ (s : ℝ),
                  (G.native H.toReal Bool.false).release k ≤ s →
                    s < t →
                      ∀ (j : Fin N),
                        E.mind.reads.outputs j = Bool.true →
                          WithTop.some (G.x s j) < MindFormal.Choice.requirement E (G.v s j)) ∧
                (∀ (j : Fin N),
                    E.mind.reads.outputs j = Bool.true →
                      MindFormal.Choice.requirement E (G.v t j) ≤ WithTop.some (G.x t j) →
                        DFunLike.coe (G.reads.scores Bool.false) (DFunLike.coe G.realPath t) j ≤
                          DFunLike.coe (G.reads.scores Bool.false) (DFunLike.coe G.realPath t) i) ∧
                  ∀ (j : Fin N),
                    E.mind.reads.outputs j = Bool.true →
                      MindFormal.Choice.requirement E (G.v t j) ≤ WithTop.some (G.x t j) →
                        DFunLike.coe (G.reads.scores Bool.false) (DFunLike.coe G.realPath t) j =
                            DFunLike.coe (G.reads.scores Bool.false) (DFunLike.coe G.realPath t) i →
                          i ≤ j :=
  @MindFormal.Choice.first_requirement_own Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω H k t i

/-- 16.12; ORDER L31. E,omega,H,k select any actual native search of an admitted own run. Deferral
is equivalent to every enabled activity lying strictly below its full current-vector requirement
throughout the eligible interval, including an empty output set and infinite unreachable
requirements. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`,
`_inst_2`, `_inst_3`, `E`, `ω`, `H`, `k`. Existing proof: Choice.no_requirement_own. -/
@[clause "16.12" 3]
theorem result_16_12_deferral_requirement
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (H : NNReal) (k : ℕ) :
    (((E.supportHistory ω).native H.toReal Bool.false).search k).event = Option.none ↔
        ∀ t ∈ Set.Icc (((E.supportHistory ω).native H.toReal Bool.false).release k) H.toReal,
          ∀ (i : Fin N),
            E.mind.reads.outputs i = Bool.true →
              WithTop.some ((E.supportHistory ω).x t i) < MindFormal.Choice.requirement E ((E.supportHistory ω).v t i) :=
  @MindFormal.Choice.no_requirement_own Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω H k

/-- 16.12; ORDER L31. target,need are finite held comparison arrays; hNu gives positive rate, hH
nonnegative horizon and hn positive requirements. i is the reported option. A first hit by the
deadline is equivalent in both directions to its reachability/deadline and all
cross-product/priority inequalities, retaining zero or unreachable targets. These are the
entry's held reference, not frozen noisy coefficients. Named parameters and hypotheses: `N`,
`target`, `need`, `ν`, `H`, `hν`, `hH`, `hn`, `i`. Existing proof: Choice.held_first_iff. -/
@[clause "16.12" 5]
theorem result_16_12_held_winner
    {N : ℕ} (target need : Fin N → ℝ) {ν H : ℝ} (hν : OfNat.ofNat 0 < ν)
      (hH : OfNat.ofNat 0 ≤ H) (hn : ∀ (j : Fin N), OfNat.ofNat 0 < need j) (i : Fin N) :
    (∃ t ≤ H,
          MindFormal.FirstAt (fun (j : Fin N) => MindFormal.referenceActivity ν (target j) (OfNat.ofNat 0)) need t i) ↔
        need i ≤ MindFormal.referenceActivity ν (target i) (OfNat.ofNat 0) H ∧
          ∀ (j : Fin N),
            OfNat.ofNat 0 < target j →
              need i * target j ≤ need j * target i ∧ (need i * target j = need j * target i → i ≤ j) :=
  @MindFormal.Choice.held_first_iff N target need ν H hν hH hn i

/-- 16.12; ORDER L31. target,need are the held comparison arrays, hNu the positive rate, hH a
nonnegative deadline and htarget nonnegative targets. The exact deferral iff retains every
finite option. This is the declared deterministic comparison; it does not give a stochastic
passage law. Named parameters and hypotheses: `N`, `target`, `need`, `ν`, `H`, `hν`, `hH`, `hT`.
Existing proof: Choice.held_deferral_iff. -/
@[clause "16.12" 6]
theorem result_16_12_held_deferral
    {N : ℕ} (target need : Fin N → ℝ) {ν H : ℝ} (hν : OfNat.ofNat 0 < ν)
      (hH : OfNat.ofNat 0 ≤ H) (hT : ∀ (j : Fin N), OfNat.ofNat 0 ≤ target j) :
    (∀ t ∈ Set.Icc (OfNat.ofNat 0) H,
          ∀ (j : Fin N), MindFormal.referenceActivity ν (target j) (OfNat.ofNat 0) t < need j) ↔
        ∀ (j : Fin N), MindFormal.referenceActivity ν (target j) (OfNat.ofNat 0) H < need j :=
  @MindFormal.Choice.held_deferral_iff N target need ν H hν hH hT

/-- 16.12; ORDER L31. sigma,g,menu,background,deadline,choice and hNu,hH declare the finite held
comparison and deadlines. One shared nonnegative support and positive requirement pair exists
for the whole choice/deferral table iff the displayed common-pair inequalities hold. Targets are
computed from the common pair in each menu; no independent row-wise refitting or acquired native
profile is assumed. Named parameters and hypotheses: `N`, `M`, `σ`, `g`, `ν`, `menu`,
`background`, `deadline`, `choice`, `hν`, `hH`. Existing proof: Choice.common_held_profile_iff. -/
@[clause "16.12" 7]
theorem result_16_12_common_profile
    {N M : ℕ} (σ g ν : ℝ) (menu : Fin M → Finset (Fin N))
      (background deadline : Fin M → ℝ) (choice : Fin M → Option (Fin N)) (hν : OfNat.ofNat 0 < ν)
      (hH : ∀ (m : Fin M), OfNat.ofNat 0 ≤ deadline m) :
    (∃ (z : Fin N → ℝ) (need : Fin N → ℝ),
          (∀ (i : Fin N), OfNat.ofNat 0 ≤ z i) ∧
            (∀ (i : Fin N), OfNat.ofNat 0 < need i) ∧
              (∀ (m : Fin M),
                  choice m = Option.none →
                    ∀ t ∈ Set.Icc (OfNat.ofNat 0) (deadline m),
                      ∀ (j : Fin N),
                        MindFormal.referenceActivity ν (MindFormal.Choice.menu_target σ g menu background z m j)
                            (OfNat.ofNat 0) t <
                          need j) ∧
                ∀ (m : Fin M) (i : Fin N),
                  choice m = Option.some i →
                    ∃ t ≤ deadline m,
                      MindFormal.FirstAt
                        (fun (j : Fin N) =>
                          MindFormal.referenceActivity ν (MindFormal.Choice.menu_target σ g menu background z m j)
                            (OfNat.ofNat 0))
                        need t i) ↔
        ∃ (z : Fin N → ℝ) (need : Fin N → ℝ),
          (∀ (i : Fin N), OfNat.ofNat 0 ≤ z i) ∧
            (∀ (i : Fin N), OfNat.ofNat 0 < need i) ∧
              (∀ (m : Fin M),
                  choice m = Option.none →
                    ∀ (j : Fin N),
                      MindFormal.referenceActivity ν (MindFormal.Choice.menu_target σ g menu background z m j)
                          (OfNat.ofNat 0) (deadline m) <
                        need j) ∧
                ∀ (m : Fin M) (i : Fin N),
                  choice m = Option.some i →
                    need i ≤
                        MindFormal.referenceActivity ν (MindFormal.Choice.menu_target σ g menu background z m i)
                          (OfNat.ofNat 0) (deadline m) ∧
                      ∀ (j : Fin N),
                        OfNat.ofNat 0 < MindFormal.Choice.menu_target σ g menu background z m j →
                          need i * MindFormal.Choice.menu_target σ g menu background z m j ≤
                              need j * MindFormal.Choice.menu_target σ g menu background z m i ∧
                            (need i * MindFormal.Choice.menu_target σ g menu background z m j =
                                need j * MindFormal.Choice.menu_target σ g menu background z m i →
                              i ≤ j) :=
  @MindFormal.Choice.common_held_profile_iff N M σ g ν menu background deadline choice hν hH

/-- 16.12; ORDER L31. E,H,B,C,R are the original complete coefficient box, independently computed
load reference and local score-modulus certificate. hH contains the horizon; nu,e,target,need
and hNu,he,hn give positive rate, nonnegative error and requirements strictly above error. held
and error are this restricted certificate's identities/bounds on the computed reference and computed error. One
derived measurable event with the full box bill gives strict inner winner, weak outer necessity
and deferral together. They are conditional implications of the stated finite tests, not
supplied actual winners or a held noisy mind. Named parameters and hypotheses: `Ω`, `_inst`,
`N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `H`, `B`, `C`, `R`, `hH`, `ν`,
`e`, `target`, `need`, `hν`, `he`, `hn`, `held`, `error`. Existing proof:
Choice.finite_race_own. 
S286: narrower than the clause. NOT CONFIRMED, narrower. the deterministic inner native-winner test is derived for computed B/C/R certificates. RT1.7 accepts the stated finite score enclosure; the theorem additionally requires the stronger all-chronological-history OwnBox/LoadComparison certificate. Retain the valid restricted theorem with an entry-only tag. Missing is the conclusion under the book clause's own stated holds; this is proof work, not missing general noise. NOT CONFIRMED, narrower. weak outer necessity is derived on the restricted computed event; no theorem carries it from every entry-allowed score certificate. Retain the valid restricted theorem with an entry-only tag. Missing is the conclusion under the book clause's own stated holds; this is proof work, not missing general noise. NOT CONFIRMED, narrower. native deferral is derived on the restricted computed event; the entry's general score-certificate case is not stated. Retain the valid restricted theorem with an entry-only tag. Missing is the conclusion under the book clause's own stated holds; this is proof work, not missing general noise.
-/
@[clause "16.12"]
theorem result_16_12_finite_race
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2} {Λ : Type u_3}
      {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      {E : MindFormal.StateExperiment Ω N n T Λ J} {H : NNReal} {B : MindFormal.OwnBox E H}
      {C : MindFormal.LoadComparison B} (R : MindFormal.OutputComparison C) (hH : H ≤ E.horizon) (ν e : ℝ)
      (target need : Fin N → ℝ) (hν : OfNat.ofNat 0 < ν) (he : OfNat.ofNat 0 ≤ e) (hn : ∀ (j : Fin N), e < need j)
      (held :
        ∀ t ∈ Set.Icc (OfNat.ofNat 0) H.toReal,
          ∀ (j : Fin N),
            R.score t j = MindFormal.referenceActivity ν (target j) (OfNat.ofNat 0) t + E.mind.reads.actionBar - need j)
      (error : ∀ t ∈ Set.Icc (OfNat.ofNat 0) H.toReal, ∀ (j : Fin N), R.error t j ≤ e) :
    ∃ (good : Set Ω),
        MeasurableSet good ∧
          OfNat.ofNat 1 - B.errorProbability ≤ E.ground.μ.real good ∧
            ∀ ω ∈ good,
              (∀ (w : Fin N),
                  E.mind.reads.outputs w = Bool.true →
                    need w + e ≤ MindFormal.referenceActivity ν (target w) (OfNat.ofNat 0) H.toReal →
                      (∀ (j : Fin N),
                          j ≠ w →
                            E.mind.reads.outputs j = Bool.true →
                              OfNat.ofNat 0 < target j → (need w + e) * target j < (need j - e) * target w) →
                        ∃ t ∈ Set.Icc (OfNat.ofNat 0) H.toReal,
                          E.supportRecord H Bool.false (OfNat.ofNat 0) ω = (t, Sum.inl w)) ∧
                (∀ (t : ℝ) (w : Fin N),
                    (((E.supportHistory ω).native H.toReal Bool.false).search (OfNat.ofNat 0)).event = Option.some (t, w) →
                      need w - e ≤ MindFormal.referenceActivity ν (target w) (OfNat.ofNat 0) H.toReal ∧
                        ∀ (j : Fin N),
                          E.mind.reads.outputs j = Bool.true →
                            OfNat.ofNat 0 < target j → (need w - e) * target j ≤ (need j + e) * target w) ∧
                  ((∀ (j : Fin N),
                      E.mind.reads.outputs j = Bool.true →
                        MindFormal.referenceActivity ν (target j) (OfNat.ofNat 0) H.toReal + e < need j) →
                    E.supportRecord H Bool.false (OfNat.ofNat 0) ω = MindFormal.emptyActionSlot (Fin N)) :=
  @MindFormal.Choice.finite_race_own Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E H B C R hH ν e target need hν he hn held error

/-- 16.12; ORDER L31. prob,delivery,read,factor,weight,offset,scale and the finite consequence/kind
types are the comparison data. calibrated is precisely the separate-kind equality
read*factor=scale*weight; i,j select options. The complete signed read contrast is the common
scale times expected delivered utility difference. Calibration is the entry's hold, not inferred
from monetary labels. Named parameters and hypotheses: `A`, `K`, `D`, `_inst`, `_inst_1`,
`prob`, `delivery`, `read`, `factor`, `weight`, `offset`, `scale`, `calibrated`, `i`, `j`.
Existing proof: Choice.utility_calibration. -/
@[clause "16.12" 14]
theorem result_16_12_utility_calibration
    {A : Type u_1} {K : Type u_2} {D : Type u_3} [_inst : Fintype K]
      [_inst_1 : Fintype D] (prob : A → D → ℝ) (delivery : D → K → ℝ) (read factor weight offset : K → ℝ) (scale : ℝ)
      (calibrated : ∀ (b : K), read b * factor b = scale * weight b) (i j : A) :
    ∑ b : K, read b * (offset b + factor b * ∑ c : D, prob i c * delivery c b) -
          ∑ b : K, read b * (offset b + factor b * ∑ c : D, prob j c * delivery c b) =
        scale *
          (∑ c : D, prob i c * ∑ b : K, weight b * delivery c b - ∑ c : D, prob j c * ∑ b : K, weight b * delivery c b) :=
  @MindFormal.Choice.utility_calibration A K D _inst _inst_1 prob delivery read factor weight offset scale calibrated i j

/-- 16.12; ORDER L31. R with E,H,B,C is the complete computed own-noise score certificate;
hH,hL,hLU,hU,hw put the enabled winner in a valid window. utility,common,scale,hscale and
calibrated give this restricted certificate's positive local race calibration; gap exceeds both score bills for
every enabled rival. before excludes earlier acts and qualifies ensures the deadline. The native
utility-best first mark in that window has probability at least one minus the full box bill; no
money utility or acquisition is inferred. Named parameters and hypotheses: `Ω`, `_inst`, `N`,
`n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `H`, `B`, `C`, `R`, `hH`, `w`, `L`,
`U`, `scale`, `hL`, `hLU`, `hU`, `hw`, `hscale`, `utility`, `common`, `calibrated`, `gap`,
`before`, `qualifies`. Existing proof: Choice.utility_first_own. 
S286: narrower than the clause. NOT CONFIRMED, narrower. the native utility-best first mark is derived with valid calibration, rival gaps, earlier exclusion and deadline, but only for the stronger B/C/R certificate, rather than every complete finite certificate allowed by RT1.16. Retain the valid restricted theorem with an entry-only tag. Missing is the conclusion under the book clause's own stated holds; this is proof work, not missing general noise.
-/
@[clause "16.12"]
theorem result_16_12_utility_native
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

/-- 16.12; ORDER L31. E,omega,t give the actual full moving bank; label,p,mass,b,a give the common
state labels, weights, scale, kind and horizon. routing is the entry's zero full residual,
including repeated consequences and all other valued contents. The complete forecast equals mass
times the common weighted consequence value. The probability interpretation adds its declared
nonnegative normalized p and positive common mass; no omitted content is deleted. Named
parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`,
`_inst_3`, `S`, `_inst_4`, `E`, `ω`, `t`, `label`, `p`, `mass`, `b`, `a`, `routing`. Existing
proof: Choice.subjective_forecast_own. -/
@[clause "16.12" 16]
theorem result_16_12_subjective_forecast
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

/-- 16.12; ORDER L31. acts and chosen are a finite state/consequence choice table. The equivalence
quantifies one nonnegative normalized probability and common consequence utility on both sides;
the built qualified comparison searches satisfy the observations exactly at the maximum/priority
inequalities. It is the stated finite representation test, not an acquisition theorem or
identification of empirical frequencies with native weights. Named parameters and hypotheses:
`S`, `D`, `_inst`, `M`, `K`, `acts`, `chosen`. Existing proof: Choice.subjective_feasibility. -/
@[clause "16.12" 17]
theorem result_16_12_subjective_choice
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

/-- 16.12; ORDER L31. p,u,f,g,event are common state weights, consequence values, acts and event.
agree says both acts coincide outside the event. Their expected-value difference cancels exactly
there and is the event sum. This is the entry's common-weight condition; no native pool
invariance is inferred outside it. Named parameters and hypotheses: `S`, `D`, `_inst`, `p`, `u`,
`f`, `g`, `event`, `agree`. Existing proof: Choice.sure_thing. -/
@[clause "16.12" 18]
theorem result_16_12_sure_thing
    {S : Type u_1} {D : Type u_2} [_inst : Fintype S] (p : S → ℝ) (u : D → ℝ) (f g : S → D)
      (event : Finset S) (agree : ∀ s ∉ event, f s = g s) :
    ∑ s : S, p s * u (f s) - ∑ s : S, p s * u (g s) = ∑ s ∈ event, p s * (u (f s) - u (g s)) :=
  @MindFormal.Choice.sure_thing S D _inst p u f g event agree

/-- 16.12; ORDER L31. he gives positive loading e and G,hG a completed original Brownian ground. The
two constructed experiments have the same responsive world and almost surely equal full initial
support, activity, value, trace and requirement snapshots, with opposite actual canonical-field
accelerations ±7/180. This is narrower than clause 4's continuing-race distribution obstruction;
it asserts neither Brownian path second derivatives nor opposite native-winner probabilities.
Named parameters and hypotheses: `Ω`, `_inst`, `e`, `he`, `G`, `hG`. Existing proof:
Choice.own_noise_instantaneous_snapshot_separation. -/
@[clause "16.12"]
theorem result_16_12_instantaneous_snapshot
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {e : ℝ}
      (he : OfNat.ofNat 0 < e) (G : MindFormal.EquationGround Ω MindFormal.SnapshotMind.Coord)
      (hG : MindFormal.CompletedEquationGround G) :
    ∀ᵐ (ω : Ω) ∂G.μ,
        have R₁ : MindFormal.PhysicalGlobalData (OfNat.ofNat 4) (OfNat.ofNat 2) Unit Unit :=
          (MindFormal.SnapshotMind.experiment he (OfNat.ofNat 1) G hG).supportHistory ω;
        have R₂ : MindFormal.PhysicalGlobalData (OfNat.ofNat 4) (OfNat.ofNat 2) Unit Unit :=
          (MindFormal.SnapshotMind.experiment he (-OfNat.ofNat 1) G hG).supportHistory ω;
        R₁.J (OfNat.ofNat 0) = R₂.J (OfNat.ofNat 0) ∧
          R₁.x (OfNat.ofNat 0) = R₂.x (OfNat.ofNat 0) ∧
            R₁.v (OfNat.ofNat 0) = R₂.v (OfNat.ofNat 0) ∧
              R₁.r (OfNat.ofNat 0) = R₂.r (OfNat.ofNat 0) ∧
                (∀ (i : Fin (OfNat.ofNat 4)),
                    MindFormal.requirementTop
                        (fun (x : ℝ) =>
                          MindFormal.physicalReadReal (MindFormal.SnapshotMind.mind e).reads.output x
                            (R₁.v (OfNat.ofNat 0) i))
                        (MindFormal.SnapshotMind.mind e).reads.actionBar =
                      MindFormal.requirementTop
                        (fun (x : ℝ) =>
                          MindFormal.physicalReadReal (MindFormal.SnapshotMind.mind e).reads.output x
                            (R₂.v (OfNat.ofNat 0) i))
                        (MindFormal.SnapshotMind.mind e).reads.actionBar) ∧
                  MindFormal.SnapshotMind.runAcceleration R₁ = OfNat.ofNat 7 / OfNat.ofNat 180 ∧
                    MindFormal.SnapshotMind.runAcceleration R₂ = -(OfNat.ofNat 7 / OfNat.ofNat 180) ∧
                      OfNat.ofNat 0 < MindFormal.SnapshotMind.runAcceleration R₁ ∧
                        MindFormal.SnapshotMind.runAcceleration R₂ < OfNat.ofNat 0 :=
  @MindFormal.Choice.own_noise_instantaneous_snapshot_separation Ω _inst e he G hG

end
end MindFormal


/-! ORDER L47: described choices. New no-supplied-step readings await C8. -/
namespace MindFormal
noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal BigOperators
set_option linter.unusedVariables false
universe u_1 u_2 u_3 u_4 u_5 u_6 u_7 u_8

/-- 16.13; ORDER L47. PI4.1 gives the exact strict Allais iff: bonus > 9χ together with the two finite
qualification/deadline tests. Both targets use the full assembled pool; ties are explicitly excluded.
These are named reference holds, and no native learner is frozen. Named P binders: N, n, T, Λ, J, _inst,
I, port, bank, u, q, χ, bonus, offset, target, deadline. Named E binders: hχ, hT, hH, h_notie, h_reads,
h_targets, hneed. No U step is supplied. -/
@[clause "16.13" 2]
theorem result_16_13_reference_L47 :
    ∀ {N n : ℕ} {T : Type u_1} {Λ : Type u_2} {J : Type u_3}
      [_inst : Fintype Λ] (I : MindFormal.EquationInstance N n T Λ J) (port : Fin 2 ↪o Fin N)
      (bank : Bool → MindFormal.MindState (Fin N) n T Λ) (u q : Bool → Fin N → ℝ) (χ bonus offset target : ℝ)
      (deadline : Bool → ℝ) (hχ : 0 < χ) (hT : 0 < target) (hH : ∀ (f : Bool), 0 ≤ deadline f) (h_notie : bonus ≠ 9 * χ)
      (h_reads :
        ∀ (f : Bool) (i : Fin 2) (x : ℝ),
          0 ≤ x →
            MindFormal.physicalReadReal I.reads.output x (MindFormal.mindValue (bank f) (port i)) =
              x + offset + MindFormal.DescribedChoice.allaisValue χ bonus f i)
      (h_targets :
        ∀ (f : Bool) (i : Fin 2),
          MindFormal.normalizedTarget I.activity.σ I.activity.g (MindFormal.assembledInputs I.drift (u f) (q f) (bank f))
              (port i) =
            target)
      (hneed :
        ∀ (f : Bool) (i : Fin 2),
          0 < I.reads.actionBar - MindFormal.physicalReadReal I.reads.output 0 (MindFormal.mindValue (bank f) (port i))),
      (∀ (f : Bool),
          ∃ t ≤ deadline f,
            MindFormal.FirstAt
              (fun (i : Fin 2) =>
                MindFormal.referenceActivity I.activity.ν
                  (MindFormal.normalizedTarget I.activity.σ I.activity.g
                    (MindFormal.assembledInputs I.drift (u f) (q f) (bank f)) (port i))
                  0)
              (fun (i : Fin 2) =>
                I.reads.actionBar - MindFormal.physicalReadReal I.reads.output 0 (MindFormal.mindValue (bank f) (port i)))
              t 0) ↔
        9 * χ < bonus ∧
          ∀ (f : Bool),
            I.reads.actionBar - MindFormal.physicalReadReal I.reads.output 0 (MindFormal.mindValue (bank f) (port 0)) ≤
              MindFormal.referenceActivity I.activity.ν target 0 (deadline f) :=
  @MindFormal.DescribedChoice.allais_reference

/-- 16.16; ORDER L47. PI7.1 derives log 2 and log 3 from the complete pool and actual calibrated
requirements, and the separately affine money map gives the strictly positive reference gap 1/(10χp).
This reference map is not an emitted numerical act; the native report clause stays stopped. Named P
binders: N, n, T, Λ, J, _inst, I, port, bank, u, q, price, priceOffset, χp. Named E binders: hν, hg,
hpool, h_support, h_reads, hχp, h_price. No U step is supplied. -/
@[clause "16.16" 2 3]
theorem result_16_16_reference_L47 :
    ∀ {N n : ℕ} {T : Type u_1} {Λ : Type u_2} {J : Type u_3}
      [_inst : Fintype Λ] (I : MindFormal.EquationInstance N n T Λ J) (port : Fin 2 ↪o Fin N)
      (bank : MindFormal.MindState (Fin N) n T Λ) (u q : Fin N → ℝ) (price : ℝ → ℝ) (priceOffset χp : ℝ)
      (hν : I.activity.ν = 1) (hg : I.activity.g = 1 / 10)
      (hpool : MindFormal.pool I.activity.σ (MindFormal.assembledInputs I.drift u q bank) = 4)
      (h_support :
        MindFormal.assembledInputs I.drift u q bank (port 0) = 2 ∧ MindFormal.assembledInputs I.drift u q bank (port 1) = 1)
      (h_reads :
        I.reads.actionBar - MindFormal.physicalReadReal I.reads.output 0 (MindFormal.mindValue bank (port 0)) = 1 / 5 ∧
          I.reads.actionBar - MindFormal.physicalReadReal I.reads.output 0 (MindFormal.mindValue bank (port 1)) = 1 / 10)
      (hχp : 0 < χp) (h_price : ∀ (x : ℝ), price x = priceOffset + x / χp),
      MindFormal.passageTime I.activity.ν
            (MindFormal.normalizedTarget I.activity.σ I.activity.g (MindFormal.assembledInputs I.drift u q bank) (port 0)) 0
            (I.reads.actionBar - MindFormal.physicalReadReal I.reads.output 0 (MindFormal.mindValue bank (port 0))) =
          Real.log 2 ∧
        MindFormal.passageTime I.activity.ν
              (MindFormal.normalizedTarget I.activity.σ I.activity.g (MindFormal.assembledInputs I.drift u q bank) (port 1))
              0 (I.reads.actionBar - MindFormal.physicalReadReal I.reads.output 0 (MindFormal.mindValue bank (port 1))) =
            Real.log 3 ∧
          price (MindFormal.physicalReadReal I.reads.output 0 (MindFormal.mindValue bank (port 1))) -
                price (MindFormal.physicalReadReal I.reads.output 0 (MindFormal.mindValue bank (port 0))) =
              1 / (10 * χp) ∧
            0 <
              price (MindFormal.physicalReadReal I.reads.output 0 (MindFormal.mindValue bank (port 1))) -
                price (MindFormal.physicalReadReal I.reads.output 0 (MindFormal.mindValue bank (port 0))) :=
  @MindFormal.DescribedChoice.preference_reference

/-- 16.20; ORDER L47. PI5b.7 separates fragmentation and shortfall for every finite paired composition
family. Unequal positive/negative weights retain the opposite bias terms and the exact open interval for
both negative differences. Equal paired weights specialize to Δj = -Fj - shortfall, with the exact size
comparisons Fj > shortfall. Named P binders: K, _inst, gain, loss, positive, negative, F1, F2. Named E
binders: hpositive, hnegative, hdominance, hstrict, hF1, hF2. No U step is supplied. -/
@[clause "16.20" 3]
theorem result_16_20_composition_L47 :
    ∀ {K : Type u_1} [_inst : Fintype K]
      (gain loss positive negative : K → ℝ) (F1 F2 : ℝ) (hpositive : ∀ (k : K), 0 ≤ positive k)
      (hnegative : ∀ (k : K), 0 ≤ negative k) (hdominance : ∀ (k : K), gain k ≤ loss k)
      (hstrict : ∃ (k : K), 0 < positive k + negative k ∧ gain k < loss k) (hF1 : 0 ≤ F1) (hF2 : 0 ≤ F2),
      have shortfall := ∑ k : K, (positive k + negative k) / 2 * (loss k - gain k);
      have bias := ∑ k : K, (positive k - negative k) / 2 * (gain k + loss k);
      have delta1 := -F1 + ∑ k : K, (positive k * gain k - negative k * loss k);
      have delta2 := -F2 + ∑ k : K, (negative k * gain k - positive k * loss k);
      0 < shortfall ∧
        delta1 = -F1 - shortfall + bias ∧
          delta2 = -F2 - shortfall - bias ∧
            (delta1 < 0 ∧ delta2 < 0 ↔ -F2 - shortfall < bias ∧ bias < F1 + shortfall) ∧
              (|(-F1)| > |(-shortfall)| ↔ F1 > shortfall) ∧
                (|(-F2)| > |(-shortfall)| ↔ F2 > shortfall) ∧
                  ((∀ (k : K), positive k = negative k) →
                    bias = 0 ∧
                      shortfall = ∑ k : K, positive k * (loss k - gain k) ∧
                        delta1 = -F1 - shortfall ∧ delta2 = -F2 - shortfall) :=
  @MindFormal.DescribedChoice.composition_separation

/-- 16.18; ORDER L47. FR1.2 is the exact pair of physical local-read inequalities, with all four
independently calibrated description contributions retained. Multiplying L changes only its curve term;
at zero description contrast every positive common loss factor preserves the loss ordering. A loss
factor does not supply either complete contrast. The source’s fixed-description multiplier pair is
realized by an explicitly admitted rational mind and two physical reference preparations; both have
loss aversion, but only the second has both intended read orders. No experiment is constructed. Named P binders: N, n, T, Λ, J, I, port, bank, G, L,
wg, wl, population, offset, χ, description. Named E binders: hχ, h_reads. No U step is supplied. -/
@[clause "16.18" 2]
theorem result_16_18_reference_L47 :
    ∀ {N n : ℕ} {T : Type u_1} {Λ : Type u_2} {J : Type u_3}
      (I : MindFormal.EquationInstance N n T Λ J) (port : Fin 2 ↪o Fin N) (bank : Bool → MindFormal.MindState (Fin N) n T Λ)
      (G L : ℝ → ℝ) (wg wl population offset χ : ℝ) (description : Bool → Fin 2 → ℝ) (hχ : 0 < χ)
      (h_reads :
        ∀ (f : Bool) (i : Fin 2) (x : ℝ),
          0 ≤ x →
            MindFormal.physicalReadReal I.reads.output x (MindFormal.mindValue (bank f) (port i)) =
              x + offset + χ * MindFormal.DescribedChoice.framingScore G L wg wl population description f i),
      ((∀ (x : ℝ),
          0 ≤ x →
            (MindFormal.physicalReadReal I.reads.output x (MindFormal.mindValue (bank Bool.false) (port 1)) <
                  MindFormal.physicalReadReal I.reads.output x (MindFormal.mindValue (bank Bool.false) (port 0)) ↔
                0 < G (population / 3) - wg * G population + description Bool.false 0 - description Bool.false 1) ∧
              (MindFormal.physicalReadReal I.reads.output x (MindFormal.mindValue (bank Bool.true) (port 0)) <
                  MindFormal.physicalReadReal I.reads.output x (MindFormal.mindValue (bank Bool.true) (port 1)) ↔
                0 < L (2 * population / 3) - wl * L population + description Bool.true 1 - description Bool.true 0)) ∧
        (∀ (r : ℝ),
            MindFormal.DescribedChoice.framingGap G (fun (h : ℝ) => r * L h) wg wl population description Bool.true =
              r * (L (2 * population / 3) - wl * L population) + description Bool.true 1 - description Bool.true 0) ∧
          ∀ (r : ℝ),
            0 < r →
              description Bool.true 1 = description Bool.true 0 →
                (0 <
                    MindFormal.DescribedChoice.framingGap G (fun (h : ℝ) => r * L h) wg wl population description
                      Bool.true ↔
                  0 < MindFormal.DescribedChoice.framingGap G L wg wl population description Bool.true)) ∧
        MindFormal.DescribedChoice.FramingLossCounterexample := by
  intro N n T Λ J I port bank G L wg wl population offset χ description hχ h_reads
  exact ⟨MindFormal.DescribedChoice.framing_reference I port bank G L wg wl population offset χ
    description hχ h_reads, MindFormal.DescribedChoice.framing_loss_pair⟩

/-- 16.18; ORDER L47. FR1.2–FR1.4 derive the native sure choice under saved wording and risky choice under
deaths wording with probability at least 1-B.errorProbability on every original StateExperiment. B,C,R
are the existing primitive enclosure/load/read controls, not supplied score or native certificates.
hH,hcell,hstart hold only the reference; actual entering error, the full pool, separate value rates,
moving writers, native focus and returned inputs remain. h_race is either the exact equal-target 2E
score test plus deadline or the full unequal-target raised/lowered product test plus deadline. Off-menu
outputs are excluded by a primitive arbitrary-state box inequality. Named P binders: Ω, _inst, N, n, T,
Λ, J, _inst_1, _inst_2, _inst_3, E, H, port, ex0, dT, ev0, L, bridge, G, Lcurve, wg, wl, population,
description, frame, score, offset, χ. Named E binders: B, C, R, hH, hcell, hstart, hex, hdT, hev, hL,
hbridge, hbx, hbv, h_enter, h_errors, h_support, h_value, h_activity_read, h_value_read, h_scores,
h_encoding, h_outside, h_outputs, h_margin, h_race. No U step is supplied. -/
@[clause "16.18" 1 4]
theorem result_16_18_native_L47 :
    ∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      {E : MindFormal.StateExperiment Ω N n T Λ J} {H : NNReal} (B : MindFormal.OwnBox E H)
      (C : MindFormal.LoadComparison B) (R : MindFormal.OutputComparison C) (port : Fin 2 ↪o Fin N) (hH : H ≤ E.horizon)
      (hcell : C.cells = 1) (hstart : ∀ (i : Fin 2), C.start (port i) = 0) (ex0 dT ev0 L bridge : ℝ) (hex : 0 ≤ ex0)
      (hdT : 0 ≤ dT) (hev : 0 ≤ ev0) (hL : 0 ≤ L) (hbridge : 0 ≤ bridge) (hbx : 0 ≤ B.ϖx) (hbv : 0 ≤ B.ϖv)
      (h_enter : ∀ (i : Fin 2), C.startError (port i) ≤ ex0) (h_errors : ∀ (j : Fin N), 0 ≤ C.error 0 j)
      (h_support : ∀ (i : Fin 2), (C.error 0 (port i) + ∑ j : Fin N, C.error 0 j) / E.mind.activity.σ ≤ dT)
      (h_value : ∀ (i : Fin 2) (b : Fin n) (a : T), R.initialError (port i) b a ≤ ev0)
      (h_activity_read : ∀ (i : Fin 2), R.activityModulus (port i) ≤ 1)
      (h_value_read : ∀ (i : Fin 2), ∑ b : Fin n, ∑ a : T, R.valueModulus (port i) b a ≤ L) (G Lcurve : ℝ → ℝ)
      (wg wl population : ℝ) (description : Bool → Fin 2 → ℝ) (frame : Bool) (score : Fin 2 → ℝ)
      (h_scores : score = MindFormal.DescribedChoice.framingScore G Lcurve wg wl population description frame)
      (offset χ : ℝ)
      (h_encoding :
        ∀ (i : Fin 2),
          ∀ t ∈ Set.Icc 0 ↑H,
            |MindFormal.physicalReadReal E.mind.reads.output (C.reference (port i) t) (R.value (port i)) -
                  (C.reference (port i) t + offset + χ * score i)| ≤
              bridge)
      (h_outside :
        ∀ s0 ∈ B.starts,
          ∀ (s : MindFormal.PhysicalState N n T Λ),
            MindFormal.InCorridorBox s0.val B.X B.Xr B.ρW B.ρv s.val →
              ∀ (j : Fin N),
                E.mind.reads.outputs j = Bool.true →
                  j ≠ port 0 → j ≠ port 1 → (MindFormal.PhysicalNativeReads.scores E.mind.reads Bool.false) s j < E.mind.reads.actionBar)
      (h_outputs : ∀ (i : Fin 2), E.mind.reads.outputs (port i) = Bool.true)
      (h_margin :
        ∀ (i : Fin 2),
          ex0 + dT + 4 * B.ϖx + L * (ev0 + B.Kv * ↑H + B.ϖv) + bridge < E.mind.reads.actionBar - (offset + χ * score i))
      (h_race :
        (∃ (target : ℝ),
            0 < target ∧
              (∀ (i : Fin 2),
                  MindFormal.normalizedTarget E.mind.activity.σ E.mind.activity.g (C.load 0) (port i) = target) ∧
                2 * (ex0 + dT + 4 * B.ϖx + L * (ev0 + B.Kv * ↑H + B.ϖv) + bridge) <
                    χ * MindFormal.DescribedChoice.framingGap G Lcurve wg wl population description frame ∧
                  E.mind.reads.actionBar - (offset + χ * score (if frame = Bool.true then 1 else 0)) +
                      (ex0 + dT + 4 * B.ϖx + L * (ev0 + B.Kv * ↑H + B.ϖv) + bridge) ≤
                    MindFormal.referenceActivity E.mind.activity.ν target 0 ↑H) ∨
          (∀ (j : Fin 2),
              (j ≠ if frame = Bool.true then 1 else 0) →
                0 < MindFormal.normalizedTarget E.mind.activity.σ E.mind.activity.g (C.load 0) (port j) →
                  (E.mind.reads.actionBar - (offset + χ * score (if frame = Bool.true then 1 else 0)) +
                        (ex0 + dT + 4 * B.ϖx + L * (ev0 + B.Kv * ↑H + B.ϖv) + bridge)) *
                      MindFormal.normalizedTarget E.mind.activity.σ E.mind.activity.g (C.load 0) (port j) <
                    (E.mind.reads.actionBar - (offset + χ * score j) -
                        (ex0 + dT + 4 * B.ϖx + L * (ev0 + B.Kv * ↑H + B.ϖv) + bridge)) *
                      MindFormal.normalizedTarget E.mind.activity.σ E.mind.activity.g (C.load 0)
                        (port (if frame = Bool.true then 1 else 0))) ∧
            E.mind.reads.actionBar - (offset + χ * score (if frame = Bool.true then 1 else 0)) +
                (ex0 + dT + 4 * B.ϖx + L * (ev0 + B.Kv * ↑H + B.ϖv) + bridge) ≤
              MindFormal.referenceActivity E.mind.activity.ν
                (MindFormal.normalizedTarget E.mind.activity.σ E.mind.activity.g (C.load 0)
                  (port (if frame = Bool.true then 1 else 0)))
                0 ↑H),
      1 - B.errorProbability ≤
        E.ground.μ.real
          {ω : Ω |
            ∃ t ∈ Set.Icc 0 ↑H, E.supportRecord H Bool.false 0 ω = (t, Sum.inl (port (if frame = Bool.true then 1 else 0)))} :=
  @MindFormal.DescribedChoice.framing_native

/-- 16.18; ORDER L47. FR1.4 integrates the individually derived original native probabilities over any
declared common preparation distribution. Full coverage gives 1-integrated failures; partial coverage θ
gives 2θ-1-integrated certified failures, retaining a contribution as low as -1 from every uncertified
preparation. Positivity of this complete lower bound proves strict population increase. B,C,R and all h*
comparison checks are primitive E conditions for every certified preparation and assigned frame;
hprob,herror are integrability of the computed functions under the declared distribution, not
conditional chance bounds or supplied population inequalities. Named P binders: Ω, _inst, N, n, T, Λ, J,
_inst_1, _inst_2, _inst_3, P, _inst_4, μ, _inst_5, certified, E, H, port,
ex0, dT, ev0, L, bridge, G, Lcurve, wg, wl, population, description, score, offset, χ. Named E binders:
B, C, R, hcertified, hH, hcell, hstart, hex, hdT, hev, hL, hbridge, hbx, hbv, h_enter, h_errors,
h_support, h_value, h_activity_read, h_value_read, h_scores, h_encoding, h_outside, h_outputs, h_margin,
h_race, hprob, herror. No U step is supplied. -/
@[clause "16.18" 5]
theorem result_16_18_population_L47 :
    ∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] {P : Type u_5}
      [_inst_4 : MeasurableSpace P] (μ : MeasureTheory.Measure P) [_inst_5 : MeasureTheory.IsProbabilityMeasure μ] (certified : Set P)
      (hcertified : MeasurableSet certified) (E : P → Bool → MindFormal.StateExperiment Ω N n T Λ J) (H : P → Bool → NNReal)
      (B : (s : P) → (frame : Bool) → MindFormal.OwnBox (E s frame) (H s frame))
      (C : (s : P) → (frame : Bool) → MindFormal.LoadComparison (B s frame))
      (R : (s : P) → (frame : Bool) → MindFormal.OutputComparison (C s frame)) (port : P → Fin 2 ↪o Fin N)
      (ex0 dT ev0 L bridge : P → Bool → ℝ) (G Lcurve : P → ℝ → ℝ) (wg wl : P → ℝ) (population : ℝ)
      (description score : P → Bool → Fin 2 → ℝ) (offset χ : P → Bool → ℝ)
      (hH : ∀ s ∈ certified, ∀ (frame : Bool), H s frame ≤ (E s frame).horizon)
      (hcell : ∀ s ∈ certified, ∀ (frame : Bool), (C s frame).cells = 1)
      (hstart : ∀ s ∈ certified, ∀ (frame : Bool) (i : Fin 2), (C s frame).start ((port s) i) = 0)
      (hex : ∀ s ∈ certified, ∀ (frame : Bool), 0 ≤ ex0 s frame) (hdT : ∀ s ∈ certified, ∀ (frame : Bool), 0 ≤ dT s frame)
      (hev : ∀ s ∈ certified, ∀ (frame : Bool), 0 ≤ ev0 s frame) (hL : ∀ s ∈ certified, ∀ (frame : Bool), 0 ≤ L s frame)
      (hbridge : ∀ s ∈ certified, ∀ (frame : Bool), 0 ≤ bridge s frame)
      (hbx : ∀ s ∈ certified, ∀ (frame : Bool), 0 ≤ (B s frame).ϖx)
      (hbv : ∀ s ∈ certified, ∀ (frame : Bool), 0 ≤ (B s frame).ϖv)
      (h_enter : ∀ s ∈ certified, ∀ (frame : Bool) (i : Fin 2), (C s frame).startError ((port s) i) ≤ ex0 s frame)
      (h_errors : ∀ s ∈ certified, ∀ (frame : Bool) (j : Fin N), 0 ≤ (C s frame).error 0 j)
      (h_support :
        ∀ s ∈ certified,
          ∀ (frame : Bool) (i : Fin 2),
            ((C s frame).error 0 ((port s) i) + ∑ j : Fin N, (C s frame).error 0 j) / (E s frame).mind.activity.σ ≤
              dT s frame)
      (h_value :
        ∀ s ∈ certified,
          ∀ (frame : Bool) (i : Fin 2) (b : Fin n) (a : T), (R s frame).initialError ((port s) i) b a ≤ ev0 s frame)
      (h_activity_read : ∀ s ∈ certified, ∀ (frame : Bool) (i : Fin 2), (R s frame).activityModulus ((port s) i) ≤ 1)
      (h_value_read :
        ∀ s ∈ certified,
          ∀ (frame : Bool) (i : Fin 2), ∑ b : Fin n, ∑ a : T, (R s frame).valueModulus ((port s) i) b a ≤ L s frame)
      (h_scores :
        ∀ s ∈ certified,
          ∀ (frame : Bool),
            score s frame =
              MindFormal.DescribedChoice.framingScore (G s) (Lcurve s) (wg s) (wl s) population (description s) frame)
      (h_encoding :
        ∀ s ∈ certified,
          ∀ (frame : Bool) (i : Fin 2),
            ∀ t ∈ Set.Icc 0 ↑(H s frame),
              |MindFormal.physicalReadReal (E s frame).mind.reads.output ((C s frame).reference ((port s) i) t)
                      ((R s frame).value ((port s) i)) -
                    ((C s frame).reference ((port s) i) t + offset s frame + χ s frame * score s frame i)| ≤
                bridge s frame)
      (h_outside :
        ∀ s ∈ certified,
          ∀ (frame : Bool),
            ∀ s0 ∈ (B s frame).starts,
              ∀ (state : MindFormal.PhysicalState N n T Λ),
                MindFormal.InCorridorBox s0.val (B s frame).X (B s frame).Xr (B s frame).ρW (B s frame).ρv state.val →
                  ∀ (j : Fin N),
                    (E s frame).mind.reads.outputs j = Bool.true →
                      j ≠ (port s) 0 →
                        j ≠ (port s) 1 →
                          (MindFormal.PhysicalNativeReads.scores (E s frame).mind.reads Bool.false) state j < (E s frame).mind.reads.actionBar)
      (h_outputs : ∀ s ∈ certified, ∀ (frame : Bool) (i : Fin 2), (E s frame).mind.reads.outputs ((port s) i) = Bool.true)
      (h_margin :
        ∀ s ∈ certified,
          ∀ (frame : Bool) (i : Fin 2),
            ex0 s frame + dT s frame + 4 * (B s frame).ϖx +
                  L s frame * (ev0 s frame + (B s frame).Kv * ↑(H s frame) + (B s frame).ϖv) +
                bridge s frame <
              (E s frame).mind.reads.actionBar - (offset s frame + χ s frame * score s frame i))
      (h_race :
        ∀ s ∈ certified,
          ∀ (frame : Bool),
            (∃ (target : ℝ),
                0 < target ∧
                  (∀ (i : Fin 2),
                      MindFormal.normalizedTarget (E s frame).mind.activity.σ (E s frame).mind.activity.g
                          ((C s frame).load 0) ((port s) i) =
                        target) ∧
                    2 *
                          (ex0 s frame + dT s frame + 4 * (B s frame).ϖx +
                              L s frame * (ev0 s frame + (B s frame).Kv * ↑(H s frame) + (B s frame).ϖv) +
                            bridge s frame) <
                        χ s frame *
                          MindFormal.DescribedChoice.framingGap (G s) (Lcurve s) (wg s) (wl s) population (description s)
                            frame ∧
                      (E s frame).mind.reads.actionBar -
                            (offset s frame + χ s frame * score s frame (if frame = Bool.true then 1 else 0)) +
                          (ex0 s frame + dT s frame + 4 * (B s frame).ϖx +
                              L s frame * (ev0 s frame + (B s frame).Kv * ↑(H s frame) + (B s frame).ϖv) +
                            bridge s frame) ≤
                        MindFormal.referenceActivity (E s frame).mind.activity.ν target 0 ↑(H s frame)) ∨
              (∀ (j : Fin 2),
                  (j ≠ if frame = Bool.true then 1 else 0) →
                    0 <
                        MindFormal.normalizedTarget (E s frame).mind.activity.σ (E s frame).mind.activity.g
                          ((C s frame).load 0) ((port s) j) →
                      ((E s frame).mind.reads.actionBar -
                              (offset s frame + χ s frame * score s frame (if frame = Bool.true then 1 else 0)) +
                            (ex0 s frame + dT s frame + 4 * (B s frame).ϖx +
                                L s frame * (ev0 s frame + (B s frame).Kv * ↑(H s frame) + (B s frame).ϖv) +
                              bridge s frame)) *
                          MindFormal.normalizedTarget (E s frame).mind.activity.σ (E s frame).mind.activity.g
                            ((C s frame).load 0) ((port s) j) <
                        ((E s frame).mind.reads.actionBar - (offset s frame + χ s frame * score s frame j) -
                            (ex0 s frame + dT s frame + 4 * (B s frame).ϖx +
                                L s frame * (ev0 s frame + (B s frame).Kv * ↑(H s frame) + (B s frame).ϖv) +
                              bridge s frame)) *
                          MindFormal.normalizedTarget (E s frame).mind.activity.σ (E s frame).mind.activity.g
                            ((C s frame).load 0) ((port s) (if frame = Bool.true then 1 else 0))) ∧
                (E s frame).mind.reads.actionBar -
                      (offset s frame + χ s frame * score s frame (if frame = Bool.true then 1 else 0)) +
                    (ex0 s frame + dT s frame + 4 * (B s frame).ϖx +
                        L s frame * (ev0 s frame + (B s frame).Kv * ↑(H s frame) + (B s frame).ϖv) +
                      bridge s frame) ≤
                  MindFormal.referenceActivity (E s frame).mind.activity.ν
                    (MindFormal.normalizedTarget (E s frame).mind.activity.σ (E s frame).mind.activity.g
                      ((C s frame).load 0) ((port s) (if frame = Bool.true then 1 else 0)))
                    0 ↑(H s frame))
      (hprob :
        ∀ (frame : Bool),
          MeasureTheory.Integrable
            (fun (s : P) => MindFormal.DescribedChoice.nativeProbability (E s frame) (H s frame) ((port s) 1)) μ)
      (herror :
        MeasureTheory.IntegrableOn (fun (s : P) => (B s Bool.false).errorProbability + (B s Bool.true).errorProbability)
          certified μ),
      2 * μ.real certified - 1 -
            ∫ (s : P) in certified, (B s Bool.false).errorProbability + (B s Bool.true).errorProbability ∂μ ≤
          ∫ (s : P), MindFormal.DescribedChoice.nativeProbability (E s Bool.true) (H s Bool.true) ((port s) 1) ∂μ -
            ∫ (s : P), MindFormal.DescribedChoice.nativeProbability (E s Bool.false) (H s Bool.false) ((port s) 1) ∂μ ∧
        (0 <
            2 * μ.real certified - 1 -
              ∫ (s : P) in certified, (B s Bool.false).errorProbability + (B s Bool.true).errorProbability ∂μ →
          ∫ (s : P), MindFormal.DescribedChoice.nativeProbability (E s Bool.false) (H s Bool.false) ((port s) 1) ∂μ <
            ∫ (s : P), MindFormal.DescribedChoice.nativeProbability (E s Bool.true) (H s Bool.true) ((port s) 1) ∂μ) :=
  @MindFormal.DescribedChoice.framing_population

/-- 16.19; ORDER L47. FF1.2 derives the rational magnitude curve from actual full fields, settled presence
and held projected code/other reads, retaining the constant residual contrast. The shifted read must lie
in the represented range. The denominator is positive, the explicit amount is admitted and it is the
unique complete-comparator root. Signed conversion, nonzero lesser outcomes, the zero-residual bracket
and the zero-low-outcome formula are retained. This is a named complete-field reference inverse, not a
native observed price or an expectation of a noisy inverse. Named P binders: N, n, T, Λ, J, _inst,
_inst_1, I, projection, u, q, bank, code, amounts, P, D, d, γ, baseline, sign, d0, weight, high, low,
residual. Named E binders: hP, hD, hA, h_nonneg, h_active, h_fields, h_presence, h_reads, h_other,
h_residual, h_range. Represented endpoints, their order, zero contrast, weights in [0,1] and zero lesser
outcome are the displayed E conditions for the reductions. No U step is supplied. -/
@[clause "16.19" 2]
theorem result_16_19_reference_L47 :
    ∀ {N n : ℕ} {T : Type u_1} {Λ : Type u_2} {J : Type u_3} [_inst : Fintype T]
      [_inst_1 : Fintype Λ] (I : MindFormal.EquationInstance N n T Λ J) (projection : T → Fin n → ℝ) (u q : ℝ → Fin N → ℝ)
      (bank : ℝ → MindFormal.MindState (Fin N) n T Λ) (code : Fin N) (amounts : Set ℝ)
      (P D d γ baseline sign d0 weight high low : ℝ) (residual : ℝ → ℝ) (hP : 0 < P) (hD : 0 < D)
      (hA : 0 < γ * (d - I.activity.g * D)) (h_nonneg : ∀ m ∈ amounts, 0 ≤ m)
      (h_active : ∀ m ∈ amounts, 0 ≤ (d - I.activity.g * D) * m)
      (h_fields :
        ∀ m ∈ amounts,
          MindFormal.assembledInputs I.drift (u m) (q m) (bank m) code = I.activity.g * P + d * m ∧
            MindFormal.pool I.activity.σ (MindFormal.assembledInputs I.drift (u m) (q m) (bank m)) = P + D * m)
      (h_presence :
        ∀ m ∈ amounts,
          I.presence (MindFormal.mindTrace (bank m) code) =
            MindFormal.normalizedTarget I.activity.σ I.activity.g (MindFormal.assembledInputs I.drift (u m) (q m) (bank m))
              code)
      (h_reads : ∀ m ∈ amounts, ∑ a : T, ∑ b : Fin n, projection a b * MindFormal.mindValue (bank m) code b a = γ)
      (h_other :
        ∀ m ∈ amounts,
          ∑ j ∈ Finset.univ.erase code,
              I.presence (MindFormal.mindTrace (bank m) j) *
                ∑ a : T, ∑ b : Fin n, projection a b * MindFormal.mindValue (bank m) j b a =
            baseline)
      (h_residual : ∀ m ∈ amounts, residual m = d0)
      (h_range :
        MindFormal.DescribedChoice.prospectRead
              (fun (m : ℝ) => MindFormal.Prospect.projectedForecast I projection (bank m) - baseline) weight high low +
            sign * d0 ∈
          (fun (m : ℝ) => MindFormal.Prospect.projectedForecast I projection (bank m) - baseline) '' amounts),
      have F := fun (m : ℝ) => MindFormal.Prospect.projectedForecast I projection (bank m) - baseline;
      have Q := MindFormal.DescribedChoice.prospectRead F weight high low;
      have A := γ * (d - I.activity.g * D);
      have mstar := P * (Q + sign * d0) / (A - D * (Q + sign * d0));
      0 < A - D * (Q + sign * d0) ∧
        mstar ∈ amounts ∧
          (∀ m ∈ amounts, MindFormal.DescribedChoice.completeComparator F residual sign m = Q ↔ m = mstar) ∧
            sign * mstar = sign * (P * (Q + sign * d0) / (A - D * (Q + sign * d0))) ∧
              (low ∈ amounts →
                high ∈ amounts →
                  low ≤ high →
                    d0 = 0 →
                      weight ∈ Set.Icc 0 1 →
                        mstar ∈ Set.Icc low high ∧ (low = 0 → mstar = P * weight * high / (P + D * high * (1 - weight)))) :=
  @MindFormal.DescribedChoice.cash_reference

/-- 16.19; ORDER L47. For arbitrary amount-dependent residuals, FF1.3 inverts F-sign*residual on its
represented set. Strict increase plus range membership gives the unique root and both strict order
tests. The alternative verified outer interval bounds enclose the whole error band without monotonicity
inside it, permitting multiple roots. The monotonicity/range and interval inequalities are the entry’s
mathematical comparison conditions, not native answers; finite grid/read/probability margins remain
stopped at clause 4. Named P binders: F, residual, sign, Q, amounts. Named E binders: none. The
displayed monotonicity/range and outer interval tests are the E conditions of the alternatives. No U
step is supplied. -/
@[clause "16.19" 3]
theorem result_16_19_inverse_interval_L47 :
    ∀ (F residual : ℝ → ℝ) (sign Q : ℝ) (amounts : Set ℝ),
      (StrictMonoOn (MindFormal.DescribedChoice.completeComparator F residual sign) amounts →
          Q ∈ MindFormal.DescribedChoice.completeComparator F residual sign '' amounts →
            ∃ root ∈ amounts,
              MindFormal.DescribedChoice.completeComparator F residual sign root = Q ∧
                ∀ m ∈ amounts,
                  (MindFormal.DescribedChoice.completeComparator F residual sign m = Q ↔ m = root) ∧
                    (root < m ↔ Q < MindFormal.DescribedChoice.completeComparator F residual sign m) ∧
                      (m < root ↔ MindFormal.DescribedChoice.completeComparator F residual sign m < Q)) ∧
        ∀ (e lo hi : ℝ),
          0 ≤ e →
            (∀ m ∈ amounts, m < lo → MindFormal.DescribedChoice.completeComparator F residual sign m < Q - e) →
              (∀ m ∈ amounts, hi < m → Q + e < MindFormal.DescribedChoice.completeComparator F residual sign m) →
                ∀ m ∈ amounts, |MindFormal.DescribedChoice.completeComparator F residual sign m - Q| ≤ e → m ∈ Set.Icc lo hi :=
  @MindFormal.DescribedChoice.complete_inverse_interval

/-- 16.19; ORDER L47. For every finite grid, slot family and external switch/censor decoding rule into any
measurable result space Z, FF1’s inferred amount is a measurable function of the original native binary-
answer labels. It equals that rule applied to the existing native search events; no value bank is
observed. Measurability follows from the finite answer space (so point, interval and censored outputs
are all allowed) and original supportRecord, with no decoder success premise. This is the definitional
instrument statement; price accuracy and probability remain clause 4. Named P binders: Ω, _inst, N, n,
M, T, Λ, J, _inst_1, _inst_2, _inst_3, E, H, Z, _inst_4, slot, amount, decode. Named E binders: none. No
U step is supplied. -/
@[clause "16.19" 5]
theorem result_16_19_instrument_L47 :
    ∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n M : ℕ}
      {T : Type u_2} {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (H : NNReal) {Z : Type u_5} [_inst_4 : MeasurableSpace Z]
      (slot : Fin M → ℕ) (amount : Fin M → ℝ) (decode : (Fin M → ℝ) → (Fin M → Fin N ⊕ Unit) → Z),
      (Measurable fun (ω : Ω) => decode amount fun (j : Fin M) => (E.supportRecord H Bool.false (slot j) ω).2) ∧
        ∀ (ω : Ω),
          (decode amount fun (j : Fin M) => (E.supportRecord H Bool.false (slot j) ω).2) =
            decode amount fun (j : Fin M) =>
              (((E.supportHistory ω).native (↑H) Bool.false).search (slot j)).event.elim (Sum.inr ()) fun (p : ℝ × Fin N) =>
                Sum.inl p.2 :=
  @MindFormal.DescribedChoice.inferred_from_native

end
end MindFormal

/-! ORDER L47b: continuing native choices, reports and inferred cash equivalents. -/
namespace MindFormal
noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped NNReal ENNReal BigOperators
universe u_1 u_2 u_3 u_4 u_5 u_6 u_7 u_8

/-- 16.13; ORDER L47b. PI4.1–2 gives the native Allais pair and its two separate finite continuation and
qualification margins. The finite family keeps the same learned bonus and money scale within each
preparation; frame=false is sure versus full risky, frame=true is reduced risky versus reduced sure. Both
errors and deadlines are checked separately. M=2 with the two frames is the stated pair; arbitrary finite
families and preparations remain parameters. Every experiment is the original admitted StateExperiment on
its own state-dependent loading. The full assembled drift, vector banks, gain and D4 attention remain; no
actual enclosure, native act, report, conditional chance or derived score certificate is supplied. R is
verified reference data (E); all other named non-proof data and type/instance binders are P, and every
named h* condition below is E. The detail page L47.md gives the primitive conditions and derivation. No U
step is supplied. Named P binders: Ω,
inst, N, n, T, Λ, J,
inst_1,
inst_2,
inst_3, E, M, endTime, H, cap,
A, ε, d0, b, L, residual, inputBill, room, range, m, G, LO, port, frame, χ, bonus, offset, target. Named
E binders: R, hend, hcap0, hcap, hstep, hA, hε, hrange, hd0, hb, hL, hresidual, hinputBill, hinitial,
hcarry, hm, hbudget, hlocal, hgeometry, hV, hloading, hroom, hLO, hread, _hχ, hports, hscore, hmargin,
hdeadline, hoffmenu, heligible. -/
@[clause "16.13" 1 3]
theorem result_16_13_native_L47b
    {Ω : Type u_1} [inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
    {Λ : Type u_3} {J : Type u_4} [inst_1 : Fintype T] [inst_2 : Fintype Λ] [inst_3 : Fintype J]
    (E : MindFormal.StateExperiment Ω N n T Λ J) (M : ℕ) (endTime : NNReal) (hend : endTime ≤ E.horizon)
    (H : Fin M → NNReal) (cap : ℕ → NNReal) (hcap0 : cap 0 = 0) (hcap : ∀ (k : Fin M), cap (↑k : ℕ) + H k ≤ endTime)
    (hstep : ∀ (k : Fin M), cap (↑k : ℕ) + H k ≤ cap ((↑k : ℕ) + 1))
    (R : (k : Fin M) → Ω → MindFormal.FrozenReference E.mind.drift (H k)) (A : Fin M → Set Ω)
    (hA : ∀ (k : Fin M), MeasurableSet (A k)) (ε : Fin M → ℝ) (hε : ∀ (k : Fin M), 1 - ε k ≤ E.ground.μ.real (A k))
    (d0 b L residual inputBill room : Fin M → ℝ) (range : Fin M → NNReal) (hrange : ∀ (k : Fin M), 0 < range k)
    (hd0 : ∀ (k : Fin M), 0 ≤ d0 k) (hb : ∀ (k : Fin M), 0 < b k) (hL : ∀ (k : Fin M), 0 ≤ L k)
    (hresidual : ∀ (k : Fin M), 0 ≤ residual k) (hinputBill : ∀ (k : Fin M), 0 ≤ inputBill k)
    (hinitial :
      ∀ (h : 0 < M),
        ∀ ω ∈ A ⟨0, h⟩,
          ‖((E.supportHistory ω).state : (a : ℝ) → MindFormal.MindState (Fin N) n T Λ) 0 -
                (↑(R ⟨0, h⟩ ω).start : MindFormal.MindState (Fin N) n T Λ)‖ ≤
            d0 ⟨0, h⟩)
    (hcarry :
      ∀ (k : Fin M) (hk : (↑k : ℕ) + 1 < M),
        ∀ ω ∈ A ⟨(↑k : ℕ) + 1, hk⟩,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            (↑(MindFormal.DescribedChoice.queryCutValue E ((↑k : ℕ) + 1) ω) : ℝ) =
                (↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : ℝ) + (↑t : ℝ) →
              ∀ (x : MindFormal.PhysicalState N n T Λ),
                ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                        ((R k ω).path :
                            (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                          t‖ ≤
                    MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) →
                  ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                        (↑(R ⟨(↑k : ℕ) + 1, hk⟩ ω).start : MindFormal.MindState (Fin N) n T Λ)‖ ≤
                    d0 ⟨(↑k : ℕ) + 1, hk⟩)
    (m : Fin M → Ω → ℝ → ℝ)
    (hm : ∀ (k : Fin M), ∀ ω ∈ A k, IntervalIntegrable (m k ω) MeasureTheory.MeasureSpace.volume 0 (↑(H k) : ℝ))
    (hbudget :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            ∫ (s : ℝ) in 0..(↑t : ℝ), m k ω s ≤ residual k + inputBill k)
    (hlocal :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (hist : MindFormal.FiniteActionHistory (Fin N)),
            MindFormal.ChronologicalHistory hist →
              ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) (x : MindFormal.PhysicalState N n T Λ),
                ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                        ((R k ω).path :
                            (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                          t‖ ≤
                    room k →
                  ∀ (q : Fin N → ℝ),
                    (∀ (i : Fin N), q i ∈ ({0, 1} : Set ℝ)) →
                      ‖MindFormal.assembledDrift E.mind.drift
                              (MindFormal.strictPastInput E.world.world
                                ((↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : ℝ) + (↑t : ℝ)) hist ω)
                              q (↑x : MindFormal.MindState (Fin N) n T Λ) -
                            MindFormal.frozenForcing E.mind.drift (NNReal.coe_nonneg (H k)) (R k ω).input (R k ω).mode
                              (R k ω).path (↑t : ℝ)‖ ≤
                        L k *
                            ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                                ((R k ω).path :
                                    (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) →
                                      MindFormal.MindState (Fin N) n T Λ)
                                  t‖ +
                          m k ω (↑t : ℝ))
    (hgeometry :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            room k +
                  ‖((R k ω).path :
                          (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                        t -
                      (↑(R k ω).start : MindFormal.MindState (Fin N) n T Λ)‖ +
                d0 k <
              (↑(range k) : ℝ))
    (G : Fin M → MindFormal.DescribedChoice.innovationIndex N n T → ℝ)
    (hV : ∀ (k : Fin M) (i : MindFormal.DescribedChoice.innovationIndex N n T), 0 < G k i)
    (hloading :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (s0 : MindFormal.PhysicalState N n T Λ),
            ‖(↑s0 : MindFormal.MindState (Fin N) n T Λ) - (↑(R k ω).start : MindFormal.MindState (Fin N) n T Λ)‖ ≤ d0 k →
              ∀ (x : NNReal → MindFormal.PhysicalState N n T Λ) (hist : NNReal → MindFormal.FiniteActionHistory (Fin N)),
                (∀ (s : NNReal), MindFormal.ChronologicalHistory (hist s)) →
                  ∀ (q : NNReal → Fin N → ℝ),
                    (∀ (s : NNReal) (i : Fin N), q s i ∈ ({0, 1} : Set ℝ)) →
                      ∀ (i : MindFormal.DescribedChoice.innovationIndex N n T),
                        ∫⁻ (s : NNReal) in Set.Ioc 0 E.horizon,
                            if
                                (↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : WithTop NNReal) <
                                    (↑s : WithTop NNReal) ∧
                                  (↑s : WithTop NNReal) ≤
                                      (↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : WithTop NNReal) +
                                        (↑(H k) : WithTop NNReal) ∧
                                    ‖(↑(x s) : MindFormal.MindState (Fin N) n T Λ) -
                                          (↑s0 : MindFormal.MindState (Fin N) n T Λ)‖ ≤
                                      (↑(range k) : ℝ) then
                              ∑ j : J,
                                ‖E.mind.amplitude
                                      ((↑(x s) : MindFormal.MindState (Fin N) n T Λ),
                                        MindFormal.strictPastInput E.world.world (↑s : ℝ) (hist s) ω, q s)
                                      (MindFormal.DescribedChoice.innovationRow i) j‖ₑ ^
                                  2
                            else 0 ∂MathFin.ItoIntegralL2.timeMeasure ≤
                          ENNReal.ofReal (G k i))
    (hroom :
      ∀ (k : Fin M), MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) < room k)
    (LO : Fin M → ℝ) (hLO : ∀ (k : Fin M), 0 ≤ LO k)
    (hread :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) (x : MindFormal.PhysicalState N n T Λ),
            ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                    ((R k ω).path :
                        (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                      t‖ ≤
                room k →
              ∀ (i : Fin N),
                |(E.mind.reads.scores Bool.false : (a : MindFormal.PhysicalState N n T Λ) → Fin N → ℝ) x i -
                      MindFormal.DescribedChoice.referenceScore E (R k ω) t i| ≤
                  LO k *
                    ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                        ((R k ω).path :
                            (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                          t‖)
    (port : Fin M → Fin 2 ↪ Fin N) (frame : Fin M → Bool) (χ bonus : Ω → ℝ) (offset target : Fin M → Ω → ℝ)
    (_hχ : ∀ (ω : Ω), 0 < χ ω)
    (hports : ∀ (k : Fin M) (i : Fin 2), E.mind.reads.outputs ((port k : (a : Fin 2) → Fin N) i) = Bool.true)
    (hscore :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) (i : Fin 2),
            MindFormal.DescribedChoice.referenceScore E (R k ω) t ((port k : (a : Fin 2) → Fin N) i) =
              MindFormal.referenceActivity E.mind.activity.ν (target k ω) 0 (↑t : ℝ) + offset k ω +
                MindFormal.DescribedChoice.allaisValue (χ ω) (bonus ω) (frame k) i)
    (hmargin :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          2 * (LO k * MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k)) <
            if frame k = Bool.true then 9 * χ ω else bonus ω - 9 * χ ω)
    (hdeadline :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          E.mind.reads.actionBar - offset k ω - MindFormal.DescribedChoice.allaisValue (χ ω) (bonus ω) (frame k) 0 +
              LO k * MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) ≤
            MindFormal.referenceActivity E.mind.activity.ν (target k ω) 0 (↑(H k) : ℝ))
    (hoffmenu :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) (i : Fin N),
            i ≠ (port k : (a : Fin 2) → Fin N) 0 →
              i ≠ (port k : (a : Fin 2) → Fin N) 1 →
                E.mind.reads.outputs i = Bool.true →
                  MindFormal.DescribedChoice.referenceScore E (R k ω) t i +
                      LO k * MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) <
                    E.mind.reads.actionBar)
    (heligible : ∀ (k : Fin M), MindFormal.DescribedChoice.queryPause E (↑k : ℕ) ≤ (↑(H k) : ℝ)) :
    ∃ (good : Set Ω),
      MeasurableSet good ∧
        1 - Min.min 1 (∑ k : Fin M, Min.min 1 (ε k + MindFormal.DescribedChoice.excursionBill (b k) (G k) (H k))) ≤
            E.ground.μ.real good ∧
          ∀ ω ∈ good,
            ∀ (k : Fin M),
              (∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
                  ‖((E.supportHistory ω).state : (a : ℝ) → MindFormal.MindState (Fin N) n T Λ)
                            ((↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : ℝ) + (↑t : ℝ)) -
                          ((R k ω).path :
                              (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                            t‖ ≤
                      MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) ∧
                    ‖((E.supportHistory ω).state : (a : ℝ) → MindFormal.MindState (Fin N) n T Λ)
                            ((↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : ℝ) + (↑t : ℝ)) -
                          ((R k ω).path :
                              (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                            t‖ <
                      room k) ∧
                ∃
                  t ∈
                    Set.Icc (↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : ℝ)
                      ((↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : ℝ) + (↑(H k) : ℝ)),
                  E.supportRecord endTime Bool.false (↑k : ℕ) ω = (t, Sum.inl ((port k : (a : Fin 2) → Fin N) 0)) :=
  @MindFormal.DescribedChoice.allais_native Ω inst N n T Λ J inst_1 inst_2 inst_3 E M endTime hend H cap hcap0
    hcap hstep R A hA ε hε d0 b L residual inputBill room range hrange hd0 hb hL hresidual hinputBill hinitial
    hcarry m hm hbudget hlocal hgeometry G hV hloading hroom LO hLO hread port frame χ bonus offset target _hχ
    hports hscore hmargin hdeadline hoffmenu heligible

/-- 16.16; ORDER L47b. PI7 gives the high-probability first bet and the larger later selling-price report for
the large-prize bet on the same native continuation. The separately acquired numerical route is a finite
code word with primitive reference/read/quantization checks on hypothetical states. The contemporary
actual read, retained error, emitted reports, their quantitative gap and the joint probability are
derived. The later slots retain all writes and returned inputs. Every experiment is the original admitted
StateExperiment on its own state-dependent loading. The full assembled drift, vector banks, gain and D4
attention remain; no actual enclosure, native act, report, conditional chance or derived score
certificate is supplied. R is verified reference data (E); all other named non-proof data and
type/instance binders are P, and every named h* condition below is E. The detail page L47.md gives the
primitive conditions and derivation. No U step is supplied. Named P binders: Ω,
inst, N, n, T, Λ, J,
inst_1,
inst_2,
inst_3, E, M, endTime, H, cap, A,
ε, d0, b, L, residual, inputBill, room, range, m, G, LO, lower, upper, word, K, slot, read, price,
baseline, decode, εreport, referenceRetention, LR, LJ, separate, highProbability, reportP, reportDollar.
Named E binders: R, hend, hcap0, hcap, hstep, hA, hε, hrange, hd0, hb, hL, hresidual, hinputBill,
hinitial, hcarry, hm, hbudget, hlocal, hgeometry, hV, hloading, hroom, hLO, hread, hlower, hwindow,
hupper, hpause, houtput, hbefore, hqual, horder, hLR, hLJ, href, hreadLocal, hquantize, hmap, hgap, hM,
hfirst, _hlater, hseparate. -/
@[clause "16.16" 1]
theorem result_16_16_native_L47b
    {Ω : Type u_1} [inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
    {Λ : Type u_3} {J : Type u_4} [inst_1 : Fintype T] [inst_2 : Fintype Λ] [inst_3 : Fintype J]
    (E : MindFormal.StateExperiment Ω N n T Λ J) (M : ℕ) (endTime : NNReal) (hend : endTime ≤ E.horizon)
    (H : Fin M → NNReal) (cap : ℕ → NNReal) (hcap0 : cap 0 = 0) (hcap : ∀ (k : Fin M), cap (↑k : ℕ) + H k ≤ endTime)
    (hstep : ∀ (k : Fin M), cap (↑k : ℕ) + H k ≤ cap ((↑k : ℕ) + 1))
    (R : (k : Fin M) → Ω → MindFormal.FrozenReference E.mind.drift (H k)) (A : Fin M → Set Ω)
    (hA : ∀ (k : Fin M), MeasurableSet (A k)) (ε : Fin M → ℝ) (hε : ∀ (k : Fin M), 1 - ε k ≤ E.ground.μ.real (A k))
    (d0 b L residual inputBill room : Fin M → ℝ) (range : Fin M → NNReal) (hrange : ∀ (k : Fin M), 0 < range k)
    (hd0 : ∀ (k : Fin M), 0 ≤ d0 k) (hb : ∀ (k : Fin M), 0 < b k) (hL : ∀ (k : Fin M), 0 ≤ L k)
    (hresidual : ∀ (k : Fin M), 0 ≤ residual k) (hinputBill : ∀ (k : Fin M), 0 ≤ inputBill k)
    (hinitial :
      ∀ (h : 0 < M),
        ∀ ω ∈ A ⟨0, h⟩,
          ‖((E.supportHistory ω).state : (a : ℝ) → MindFormal.MindState (Fin N) n T Λ) 0 -
                (↑(R ⟨0, h⟩ ω).start : MindFormal.MindState (Fin N) n T Λ)‖ ≤
            d0 ⟨0, h⟩)
    (hcarry :
      ∀ (k : Fin M) (hk : (↑k : ℕ) + 1 < M),
        ∀ ω ∈ A ⟨(↑k : ℕ) + 1, hk⟩,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            (↑(MindFormal.DescribedChoice.queryCutValue E ((↑k : ℕ) + 1) ω) : ℝ) =
                (↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : ℝ) + (↑t : ℝ) →
              ∀ (x : MindFormal.PhysicalState N n T Λ),
                ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                        ((R k ω).path :
                            (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                          t‖ ≤
                    MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) →
                  ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                        (↑(R ⟨(↑k : ℕ) + 1, hk⟩ ω).start : MindFormal.MindState (Fin N) n T Λ)‖ ≤
                    d0 ⟨(↑k : ℕ) + 1, hk⟩)
    (m : Fin M → Ω → ℝ → ℝ)
    (hm : ∀ (k : Fin M), ∀ ω ∈ A k, IntervalIntegrable (m k ω) MeasureTheory.MeasureSpace.volume 0 (↑(H k) : ℝ))
    (hbudget :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            ∫ (s : ℝ) in 0..(↑t : ℝ), m k ω s ≤ residual k + inputBill k)
    (hlocal :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (hist : MindFormal.FiniteActionHistory (Fin N)),
            MindFormal.ChronologicalHistory hist →
              ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) (x : MindFormal.PhysicalState N n T Λ),
                ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                        ((R k ω).path :
                            (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                          t‖ ≤
                    room k →
                  ∀ (q : Fin N → ℝ),
                    (∀ (i : Fin N), q i ∈ ({0, 1} : Set ℝ)) →
                      ‖MindFormal.assembledDrift E.mind.drift
                              (MindFormal.strictPastInput E.world.world
                                ((↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : ℝ) + (↑t : ℝ)) hist ω)
                              q (↑x : MindFormal.MindState (Fin N) n T Λ) -
                            MindFormal.frozenForcing E.mind.drift (NNReal.coe_nonneg (H k)) (R k ω).input (R k ω).mode
                              (R k ω).path (↑t : ℝ)‖ ≤
                        L k *
                            ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                                ((R k ω).path :
                                    (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) →
                                      MindFormal.MindState (Fin N) n T Λ)
                                  t‖ +
                          m k ω (↑t : ℝ))
    (hgeometry :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            room k +
                  ‖((R k ω).path :
                          (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                        t -
                      (↑(R k ω).start : MindFormal.MindState (Fin N) n T Λ)‖ +
                d0 k <
              (↑(range k) : ℝ))
    (G : Fin M → MindFormal.DescribedChoice.innovationIndex N n T → ℝ)
    (hV : ∀ (k : Fin M) (i : MindFormal.DescribedChoice.innovationIndex N n T), 0 < G k i)
    (hloading :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (s0 : MindFormal.PhysicalState N n T Λ),
            ‖(↑s0 : MindFormal.MindState (Fin N) n T Λ) - (↑(R k ω).start : MindFormal.MindState (Fin N) n T Λ)‖ ≤ d0 k →
              ∀ (x : NNReal → MindFormal.PhysicalState N n T Λ) (hist : NNReal → MindFormal.FiniteActionHistory (Fin N)),
                (∀ (s : NNReal), MindFormal.ChronologicalHistory (hist s)) →
                  ∀ (q : NNReal → Fin N → ℝ),
                    (∀ (s : NNReal) (i : Fin N), q s i ∈ ({0, 1} : Set ℝ)) →
                      ∀ (i : MindFormal.DescribedChoice.innovationIndex N n T),
                        ∫⁻ (s : NNReal) in Set.Ioc 0 E.horizon,
                            if
                                (↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : WithTop NNReal) <
                                    (↑s : WithTop NNReal) ∧
                                  (↑s : WithTop NNReal) ≤
                                      (↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : WithTop NNReal) +
                                        (↑(H k) : WithTop NNReal) ∧
                                    ‖(↑(x s) : MindFormal.MindState (Fin N) n T Λ) -
                                          (↑s0 : MindFormal.MindState (Fin N) n T Λ)‖ ≤
                                      (↑(range k) : ℝ) then
                              ∑ j : J,
                                ‖E.mind.amplitude
                                      ((↑(x s) : MindFormal.MindState (Fin N) n T Λ),
                                        MindFormal.strictPastInput E.world.world (↑s : ℝ) (hist s) ω, q s)
                                      (MindFormal.DescribedChoice.innovationRow i) j‖ₑ ^
                                  2
                            else 0 ∂MathFin.ItoIntegralL2.timeMeasure ≤
                          ENNReal.ofReal (G k i))
    (hroom :
      ∀ (k : Fin M), MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) < room k)
    (LO : Fin M → ℝ) (hLO : ∀ (k : Fin M), 0 ≤ LO k)
    (hread :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) (x : MindFormal.PhysicalState N n T Λ),
            ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                    ((R k ω).path :
                        (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                      t‖ ≤
                room k →
              ∀ (i : Fin N),
                |(E.mind.reads.scores Bool.false : (a : MindFormal.PhysicalState N n T Λ) → Fin N → ℝ) x i -
                      MindFormal.DescribedChoice.referenceScore E (R k ω) t i| ≤
                  LO k *
                    ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                        ((R k ω).path :
                            (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                          t‖)
    (lower upper : Fin M → Ω → ℝ) (hlower : ∀ (k : Fin M) (ω : Ω), 0 ≤ lower k ω)
    (hwindow : ∀ (k : Fin M) (ω : Ω), lower k ω ≤ upper k ω) (hupper : ∀ (k : Fin M) (ω : Ω), upper k ω ≤ (↑(H k) : ℝ))
    (hpause : ∀ (k : Fin M) (ω : Ω), MindFormal.DescribedChoice.queryPause E (↑k : ℕ) ≤ upper k ω)
    (word : Ω → Fin M → Fin N) (houtput : ∀ (k : Fin M), ∀ ω ∈ A k, E.mind.reads.outputs (word ω k) = Bool.true)
    (hbefore :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            MindFormal.DescribedChoice.queryPause E (↑k : ℕ) ≤ (↑t : ℝ) →
              (↑t : ℝ) < lower k ω →
                ∀ (i : Fin N),
                  E.mind.reads.outputs i = Bool.true →
                    MindFormal.DescribedChoice.referenceScore E (R k ω) t i +
                        LO k * MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) <
                      E.mind.reads.actionBar)
    (hqual :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          E.mind.reads.actionBar ≤
            MindFormal.DescribedChoice.referenceScore E (R k ω)
                ⟨upper k ω, ⟨LE.le.trans (hlower k ω) (hwindow k ω), hupper k ω⟩⟩ (word ω k) -
              LO k * MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k))
    (horder :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            (↑t : ℝ) ∈ Set.Icc (lower k ω) (upper k ω) →
              ∀ (i : Fin N),
                i ≠ word ω k →
                  E.mind.reads.outputs i = Bool.true →
                    E.mind.reads.actionBar ≤
                        MindFormal.DescribedChoice.referenceScore E (R k ω) t i +
                          LO k *
                            MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) →
                      MindFormal.DescribedChoice.referenceScore E (R k ω) t i +
                          LO k *
                            MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) <
                        MindFormal.DescribedChoice.referenceScore E (R k ω) t (word ω k) -
                          LO k * MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k))
    {K : Type u_5} (slot : K → Fin M) (read : K → MindFormal.PhysicalState N n T Λ → ℝ) (price : K → ℝ → ℝ)
    (baseline : K → Ω → ℝ) (decode : K → Ω → (Fin M → Fin N ⊕ Unit) → ℝ) (εreport referenceRetention LR LJ : K → ℝ)
    (hLR : ∀ (c : K), 0 ≤ LR c) (hLJ : ∀ (c : K), 0 ≤ LJ c)
    (href :
      ∀ (c : K),
        ∀ ω ∈ A (slot c),
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H (slot c)) : ℝ)) : Type)),
            |read c
                    ⟨((R (slot c) ω).path :
                          (a : (↑(MindFormal.HorizonTime (↑(H (slot c)) : ℝ)) : Type)) →
                            MindFormal.MindState (Fin N) n T Λ)
                        t,
                      (R (slot c) ω).physical t⟩ -
                  baseline c ω| ≤
              referenceRetention c)
    (hreadLocal :
      ∀ (c : K),
        ∀ ω ∈ A (slot c),
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H (slot c)) : ℝ)) : Type)) (x : MindFormal.PhysicalState N n T Λ),
            ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                    ((R (slot c) ω).path :
                        (a : (↑(MindFormal.HorizonTime (↑(H (slot c)) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                      t‖ ≤
                room (slot c) →
              |read c x -
                    read c
                      ⟨((R (slot c) ω).path :
                            (a : (↑(MindFormal.HorizonTime (↑(H (slot c)) : ℝ)) : Type)) →
                              MindFormal.MindState (Fin N) n T Λ)
                          t,
                        (R (slot c) ω).physical t⟩| ≤
                LR c *
                  ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                      ((R (slot c) ω).path :
                          (a : (↑(MindFormal.HorizonTime (↑(H (slot c)) : ℝ)) : Type)) →
                            MindFormal.MindState (Fin N) n T Λ)
                        t‖)
    (hquantize :
      ∀ (c : K),
        ∀ ω ∈ A (slot c),
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H (slot c)) : ℝ)) : Type)) (x : MindFormal.PhysicalState N n T Λ),
            ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                    ((R (slot c) ω).path :
                        (a : (↑(MindFormal.HorizonTime (↑(H (slot c)) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                      t‖ ≤
                room (slot c) →
              |(decode c ω fun (k : Fin M) => Sum.inl (word ω k)) - price c (read c x)| ≤ εreport c)
    (hmap :
      ∀ (c : K) (ω : Ω) (y : ℝ),
        |y - baseline c ω| ≤
            referenceRetention c +
              LR c *
                MindFormal.DescribedChoice.errorSize (d0 (slot c)) (b (slot c)) (residual (slot c)) (inputBill (slot c))
                  (L (slot c)) (H (slot c)) →
          |price c y - price c (baseline c ω)| ≤ LJ c * |y - baseline c ω|)
    (separate : K → K → Prop)
    (hgap :
      ∀ (a b_1 : K),
        separate a b_1 →
          ∀ (ω : Ω),
            εreport a +
                  LJ a *
                    (referenceRetention a +
                      LR a *
                        MindFormal.DescribedChoice.errorSize (d0 (slot a)) (b (slot a)) (residual (slot a))
                          (inputBill (slot a)) (L (slot a)) (H (slot a))) +
                (εreport b_1 +
                  LJ b_1 *
                    (referenceRetention b_1 +
                      LR b_1 *
                        MindFormal.DescribedChoice.errorSize (d0 (slot b_1)) (b (slot b_1)) (residual (slot b_1))
                          (inputBill (slot b_1)) (L (slot b_1)) (H (slot b_1)))) <
              price b_1 (baseline b_1 ω) - price a (baseline a ω))
    (hM : 0 < M) (highProbability : Fin N) (hfirst : ∀ (ω : Ω), word ω ⟨0, hM⟩ = highProbability)
    (reportP reportDollar : K) (_hlater : 0 < (↑(slot reportP) : ℕ) ∧ 0 < (↑(slot reportDollar) : ℕ))
    (hseparate : separate reportP reportDollar) :
    ∃ (good : Set Ω),
      MeasurableSet good ∧
        1 - Min.min 1 (∑ k : Fin M, Min.min 1 (ε k + MindFormal.DescribedChoice.excursionBill (b k) (G k) (H k))) ≤
            E.ground.μ.real good ∧
          ∀ ω ∈ good,
            (∃
                t ∈
                  Set.Icc ((↑(MindFormal.DescribedChoice.queryCutValue E 0 ω) : ℝ) + lower ⟨0, hM⟩ ω)
                    ((↑(MindFormal.DescribedChoice.queryCutValue E 0 ω) : ℝ) + upper ⟨0, hM⟩ ω),
                E.supportRecord endTime Bool.false 0 ω = (t, Sum.inl highProbability)) ∧
              (∀ (c : K),
                  |(decode c ω fun (k : Fin M) => (E.supportRecord endTime Bool.false (↑k : ℕ) ω).2) -
                        price c (baseline c ω)| ≤
                    εreport c +
                      LJ c *
                        (referenceRetention c +
                          LR c *
                            MindFormal.DescribedChoice.errorSize (d0 (slot c)) (b (slot c)) (residual (slot c))
                              (inputBill (slot c)) (L (slot c)) (H (slot c)))) ∧
                (price reportDollar (baseline reportDollar ω) - price reportP (baseline reportP ω) -
                      (εreport reportP +
                          LJ reportP *
                            (referenceRetention reportP +
                              LR reportP *
                                MindFormal.DescribedChoice.errorSize (d0 (slot reportP)) (b (slot reportP))
                                  (residual (slot reportP)) (inputBill (slot reportP)) (L (slot reportP))
                                  (H (slot reportP))) +
                        (εreport reportDollar +
                          LJ reportDollar *
                            (referenceRetention reportDollar +
                              LR reportDollar *
                                MindFormal.DescribedChoice.errorSize (d0 (slot reportDollar)) (b (slot reportDollar))
                                  (residual (slot reportDollar)) (inputBill (slot reportDollar)) (L (slot reportDollar))
                                  (H (slot reportDollar))))) ≤
                    (decode reportDollar ω fun (k : Fin M) => (E.supportRecord endTime Bool.false (↑k : ℕ) ω).2) -
                      decode reportP ω fun (k : Fin M) => (E.supportRecord endTime Bool.false (↑k : ℕ) ω).2) ∧
                  (decode reportP ω fun (k : Fin M) => (E.supportRecord endTime Bool.false (↑k : ℕ) ω).2) <
                    decode reportDollar ω fun (k : Fin M) => (E.supportRecord endTime Bool.false (↑k : ℕ) ω).2 :=
  @MindFormal.DescribedChoice.reversal_native Ω inst N n T Λ J inst_1 inst_2 inst_3 E M endTime hend H cap
    hcap0 hcap hstep R A hA ε hε d0 b L residual inputBill room range hrange hd0 hb hL hresidual hinputBill
    hinitial hcarry m hm hbudget hlocal hgeometry G hV hloading hroom LO hLO hread lower upper hlower hwindow
    hupper hpause word houtput hbefore hqual horder K slot read price baseline decode εreport
    referenceRetention LR LJ hLR hLJ href hreadLocal hquantize hmap separate hgap hM highProbability hfirst
    reportP reportDollar _hlater hseparate

/-- 16.20; ORDER L47b. PI5b.4 derives the clipped fragmentation loss, its strict active-source criterion and
both known-bet native answers in an arbitrary finite family. Routing residuals, unequal entering states,
qualified release, every other output and the complete once-counted pool remain. The equal-field
comparison holds only in the verified reference; every native writer and its own state-dependent
innovation moves. Every experiment is the original admitted StateExperiment on its own state-dependent
loading. The full assembled drift, vector banks, gain and D4 attention remain; no actual enclosure,
native act, report, conditional chance or derived score certificate is supplied. R is verified reference
data (E); all other named non-proof data and type/instance binders are P, and every named h* condition
below is E. The detail page L47.md gives the primitive conditions and derivation. No U step is supplied.
Named P binders: Ω, inst, N, n, T, Λ,
J, inst_1,
inst_2,
inst_3, E, M, endTime, H, cap, A, ε,
d0, b, L, residual, inputBill, room, range, m, G, LO, port, lower, upper, χ, routeError, lead, scale, x,
g, W, unitScale, parts. Named E binders: R, hend, hcap0, hcap, hstep, hA, hε, hrange, hd0, hb, hL,
hresidual, hinputBill, hinitial, hcarry, hm, hbudget, hlocal, hgeometry, hV, hloading, hroom, hLO, hread,
hlower, hwindow, hupper, hpause, hports, hbefore, hqual, hoffmenu, hparts, hg, hW, hunit, hactive,
hroute, hmargin. -/
@[clause "16.20" 1]
theorem result_16_20_fragmentation_L47b
    {Ω : Type u_1} [inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
    {Λ : Type u_3} {J : Type u_4} [inst_1 : Fintype T] [inst_2 : Fintype Λ] [inst_3 : Fintype J]
    (E : MindFormal.StateExperiment Ω N n T Λ J) (M : ℕ) (endTime : NNReal) (hend : endTime ≤ E.horizon)
    (H : Fin M → NNReal) (cap : ℕ → NNReal) (hcap0 : cap 0 = 0) (hcap : ∀ (k : Fin M), cap (↑k : ℕ) + H k ≤ endTime)
    (hstep : ∀ (k : Fin M), cap (↑k : ℕ) + H k ≤ cap ((↑k : ℕ) + 1))
    (R : (k : Fin M) → Ω → MindFormal.FrozenReference E.mind.drift (H k)) (A : Fin M → Set Ω)
    (hA : ∀ (k : Fin M), MeasurableSet (A k)) (ε : Fin M → ℝ) (hε : ∀ (k : Fin M), 1 - ε k ≤ E.ground.μ.real (A k))
    (d0 b L residual inputBill room : Fin M → ℝ) (range : Fin M → NNReal) (hrange : ∀ (k : Fin M), 0 < range k)
    (hd0 : ∀ (k : Fin M), 0 ≤ d0 k) (hb : ∀ (k : Fin M), 0 < b k) (hL : ∀ (k : Fin M), 0 ≤ L k)
    (hresidual : ∀ (k : Fin M), 0 ≤ residual k) (hinputBill : ∀ (k : Fin M), 0 ≤ inputBill k)
    (hinitial :
      ∀ (h : 0 < M),
        ∀ ω ∈ A ⟨0, h⟩,
          ‖((E.supportHistory ω).state : (a : ℝ) → MindFormal.MindState (Fin N) n T Λ) 0 -
                (↑(R ⟨0, h⟩ ω).start : MindFormal.MindState (Fin N) n T Λ)‖ ≤
            d0 ⟨0, h⟩)
    (hcarry :
      ∀ (k : Fin M) (hk : (↑k : ℕ) + 1 < M),
        ∀ ω ∈ A ⟨(↑k : ℕ) + 1, hk⟩,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            (↑(MindFormal.DescribedChoice.queryCutValue E ((↑k : ℕ) + 1) ω) : ℝ) =
                (↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : ℝ) + (↑t : ℝ) →
              ∀ (x : MindFormal.PhysicalState N n T Λ),
                ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                        ((R k ω).path :
                            (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                          t‖ ≤
                    MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) →
                  ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                        (↑(R ⟨(↑k : ℕ) + 1, hk⟩ ω).start : MindFormal.MindState (Fin N) n T Λ)‖ ≤
                    d0 ⟨(↑k : ℕ) + 1, hk⟩)
    (m : Fin M → Ω → ℝ → ℝ)
    (hm : ∀ (k : Fin M), ∀ ω ∈ A k, IntervalIntegrable (m k ω) MeasureTheory.MeasureSpace.volume 0 (↑(H k) : ℝ))
    (hbudget :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            ∫ (s : ℝ) in 0..(↑t : ℝ), m k ω s ≤ residual k + inputBill k)
    (hlocal :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (hist : MindFormal.FiniteActionHistory (Fin N)),
            MindFormal.ChronologicalHistory hist →
              ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) (x : MindFormal.PhysicalState N n T Λ),
                ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                        ((R k ω).path :
                            (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                          t‖ ≤
                    room k →
                  ∀ (q : Fin N → ℝ),
                    (∀ (i : Fin N), q i ∈ ({0, 1} : Set ℝ)) →
                      ‖MindFormal.assembledDrift E.mind.drift
                              (MindFormal.strictPastInput E.world.world
                                ((↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : ℝ) + (↑t : ℝ)) hist ω)
                              q (↑x : MindFormal.MindState (Fin N) n T Λ) -
                            MindFormal.frozenForcing E.mind.drift (NNReal.coe_nonneg (H k)) (R k ω).input (R k ω).mode
                              (R k ω).path (↑t : ℝ)‖ ≤
                        L k *
                            ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                                ((R k ω).path :
                                    (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) →
                                      MindFormal.MindState (Fin N) n T Λ)
                                  t‖ +
                          m k ω (↑t : ℝ))
    (hgeometry :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            room k +
                  ‖((R k ω).path :
                          (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                        t -
                      (↑(R k ω).start : MindFormal.MindState (Fin N) n T Λ)‖ +
                d0 k <
              (↑(range k) : ℝ))
    (G : Fin M → MindFormal.DescribedChoice.innovationIndex N n T → ℝ)
    (hV : ∀ (k : Fin M) (i : MindFormal.DescribedChoice.innovationIndex N n T), 0 < G k i)
    (hloading :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (s0 : MindFormal.PhysicalState N n T Λ),
            ‖(↑s0 : MindFormal.MindState (Fin N) n T Λ) - (↑(R k ω).start : MindFormal.MindState (Fin N) n T Λ)‖ ≤ d0 k →
              ∀ (x : NNReal → MindFormal.PhysicalState N n T Λ) (hist : NNReal → MindFormal.FiniteActionHistory (Fin N)),
                (∀ (s : NNReal), MindFormal.ChronologicalHistory (hist s)) →
                  ∀ (q : NNReal → Fin N → ℝ),
                    (∀ (s : NNReal) (i : Fin N), q s i ∈ ({0, 1} : Set ℝ)) →
                      ∀ (i : MindFormal.DescribedChoice.innovationIndex N n T),
                        ∫⁻ (s : NNReal) in Set.Ioc 0 E.horizon,
                            if
                                (↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : WithTop NNReal) <
                                    (↑s : WithTop NNReal) ∧
                                  (↑s : WithTop NNReal) ≤
                                      (↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : WithTop NNReal) +
                                        (↑(H k) : WithTop NNReal) ∧
                                    ‖(↑(x s) : MindFormal.MindState (Fin N) n T Λ) -
                                          (↑s0 : MindFormal.MindState (Fin N) n T Λ)‖ ≤
                                      (↑(range k) : ℝ) then
                              ∑ j : J,
                                ‖E.mind.amplitude
                                      ((↑(x s) : MindFormal.MindState (Fin N) n T Λ),
                                        MindFormal.strictPastInput E.world.world (↑s : ℝ) (hist s) ω, q s)
                                      (MindFormal.DescribedChoice.innovationRow i) j‖ₑ ^
                                  2
                            else 0 ∂MathFin.ItoIntegralL2.timeMeasure ≤
                          ENNReal.ofReal (G k i))
    (hroom :
      ∀ (k : Fin M), MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) < room k)
    (LO : Fin M → ℝ) (hLO : ∀ (k : Fin M), 0 ≤ LO k)
    (hread :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) (x : MindFormal.PhysicalState N n T Λ),
            ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                    ((R k ω).path :
                        (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                      t‖ ≤
                room k →
              ∀ (i : Fin N),
                |(E.mind.reads.scores Bool.false : (a : MindFormal.PhysicalState N n T Λ) → Fin N → ℝ) x i -
                      MindFormal.DescribedChoice.referenceScore E (R k ω) t i| ≤
                  LO k *
                    ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                        ((R k ω).path :
                            (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                          t‖)
    (port : Fin M → Fin 2 ↪ Fin N) (lower upper : Fin M → Ω → ℝ) (hlower : ∀ (k : Fin M) (ω : Ω), 0 ≤ lower k ω)
    (hwindow : ∀ (k : Fin M) (ω : Ω), lower k ω ≤ upper k ω) (hupper : ∀ (k : Fin M) (ω : Ω), upper k ω ≤ (↑(H k) : ℝ))
    (hpause : ∀ (k : Fin M) (ω : Ω), MindFormal.DescribedChoice.queryPause E (↑k : ℕ) ≤ upper k ω)
    (hports : ∀ (k : Fin M) (i : Fin 2), E.mind.reads.outputs ((port k : (a : Fin 2) → Fin N) i) = Bool.true)
    (hbefore :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            MindFormal.DescribedChoice.queryPause E (↑k : ℕ) ≤ (↑t : ℝ) →
              (↑t : ℝ) < lower k ω →
                ∀ (i : Fin N),
                  E.mind.reads.outputs i = Bool.true →
                    MindFormal.DescribedChoice.referenceScore E (R k ω) t i +
                        LO k * MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) <
                      E.mind.reads.actionBar)
    (hqual :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          E.mind.reads.actionBar ≤
            MindFormal.DescribedChoice.referenceScore E (R k ω)
                ⟨upper k ω, ⟨LE.le.trans (hlower k ω) (hwindow k ω), hupper k ω⟩⟩ ((port k : (a : Fin 2) → Fin N) 0) -
              LO k * MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k))
    (hoffmenu :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) (i : Fin N),
            i ≠ (port k : (a : Fin 2) → Fin N) 0 →
              i ≠ (port k : (a : Fin 2) → Fin N) 1 →
                E.mind.reads.outputs i = Bool.true →
                  MindFormal.DescribedChoice.referenceScore E (R k ω) t i +
                      LO k * MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) <
                    E.mind.reads.actionBar)
    (χ : Fin M → Ω → ℝ) (routeError : Fin M → Ω → Fin 2 → ℝ)
    (lead scale : (k : Fin M) → Ω → (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type) → ℝ) (x g W unitScale : Fin M → Ω → ℝ)
    (parts : Fin M → ℕ) (hparts : ∀ (k : Fin M), 1 < parts k) (hg : ∀ (k : Fin M) (ω : Ω), 0 < g k ω)
    (hW : ∀ (k : Fin M) (ω : Ω), 0 < W k ω) (hunit : ∀ (k : Fin M) (ω : Ω), 0 < unitScale k ω)
    (hactive : ∀ (k : Fin M), ∀ ω ∈ A k, g k ω < x k ω)
    (hroute :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            MindFormal.DescribedChoice.referenceScore E (R k ω) t ((port k : (a : Fin 2) → Fin N) 0) -
                MindFormal.DescribedChoice.referenceScore E (R k ω) t ((port k : (a : Fin 2) → Fin N) 1) =
              lead k ω t +
                scale k ω t *
                    (χ k ω * MindFormal.DescribedChoice.splitCharge (x k ω) (g k ω) (W k ω) (unitScale k ω) (parts k) +
                        routeError k ω 0 -
                      routeError k ω 1) /
                  (E.mind.activity.σ +
                    ∑ c : Fin N,
                      MindFormal.assembledInputs E.mind.drift ((R k ω).input (↑t : ℝ)) ((R k ω).mode (↑t : ℝ))
                        (((R k ω).path :
                            (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                          t)
                        c))
    (hmargin :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            (↑t : ℝ) ∈ Set.Icc (lower k ω) (upper k ω) →
              E.mind.reads.actionBar ≤
                  MindFormal.DescribedChoice.referenceScore E (R k ω) t ((port k : (a : Fin 2) → Fin N) 1) +
                    LO k * MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) →
                2 * (LO k * MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k)) <
                  lead k ω t +
                    scale k ω t *
                        (χ k ω *
                              MindFormal.DescribedChoice.splitCharge (x k ω) (g k ω) (W k ω) (unitScale k ω) (parts k) +
                            routeError k ω 0 -
                          routeError k ω 1) /
                      (E.mind.activity.σ +
                        ∑ c : Fin N,
                          MindFormal.assembledInputs E.mind.drift ((R k ω).input (↑t : ℝ)) ((R k ω).mode (↑t : ℝ))
                            (((R k ω).path :
                                (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) →
                                  MindFormal.MindState (Fin N) n T Λ)
                              t)
                            c)) :
    (∀ (k : Fin M),
        ∀ ω ∈ A k, 0 < MindFormal.DescribedChoice.splitCharge (x k ω) (g k ω) (W k ω) (unitScale k ω) (parts k)) ∧
      ∃ (good : Set Ω),
        MeasurableSet good ∧
          1 - Min.min 1 (∑ k : Fin M, Min.min 1 (ε k + MindFormal.DescribedChoice.excursionBill (b k) (G k) (H k))) ≤
              E.ground.μ.real good ∧
            ∀ ω ∈ good,
              ∀ (k : Fin M),
                ω ∈ A k ∧
                  (∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
                      ‖((E.supportHistory ω).state : (a : ℝ) → MindFormal.MindState (Fin N) n T Λ)
                                ((↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : ℝ) + (↑t : ℝ)) -
                              ((R k ω).path :
                                  (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) →
                                    MindFormal.MindState (Fin N) n T Λ)
                                t‖ ≤
                          MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) ∧
                        ‖((E.supportHistory ω).state : (a : ℝ) → MindFormal.MindState (Fin N) n T Λ)
                                ((↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : ℝ) + (↑t : ℝ)) -
                              ((R k ω).path :
                                  (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) →
                                    MindFormal.MindState (Fin N) n T Λ)
                                t‖ <
                          room k) ∧
                    ∃
                      t ∈
                        Set.Icc ((↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : ℝ) + lower k ω)
                          ((↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : ℝ) + upper k ω),
                      E.supportRecord endTime Bool.false (↑k : ℕ) ω = (t, Sum.inl ((port k : (a : Fin 2) → Fin N) 0)) :=
  @MindFormal.DescribedChoice.fragmentation_native Ω inst N n T Λ J inst_1 inst_2 inst_3 E M endTime hend H
    cap hcap0 hcap hstep R A hA ε hε d0 b L residual inputBill room range hrange hd0 hb hL hresidual
    hinputBill hinitial hcarry m hm hbudget hlocal hgeometry G hV hloading hroom LO hLO hread port lower upper
    hlower hwindow hupper hpause hports hbefore hqual hoffmenu χ routeError lead scale x g W unitScale
    parts hparts hg hW hunit hactive hroute hmargin

/-- 16.20; ORDER L47b. PI5b.6 and its unsymmetrized finite-pair version derive the negative ambiguous-bet
contrast from the composition-weight interval, then both complementary native known-bet answers. The
interval is written with its positive denominator cleared; no negative derived contrast is assumed.
Gain/loss responses, unequal pair weights, fragmentation and both query orientations are retained, as are
the complete pool and routing residual. Every experiment is the original admitted StateExperiment on its
own state-dependent loading. The full assembled drift, vector banks, gain and D4 attention remain; no
actual enclosure, native act, report, conditional chance or derived score certificate is supplied. R is
verified reference data (E); all other named non-proof data and type/instance binders are P, and every
named h* condition below is E. The detail page L47.md gives the primitive conditions and derivation. No U
step is supplied. Named P binders: Ω,
inst, N, n, T, Λ, J,
inst_1,
inst_2,
inst_3, E, M, endTime, H, cap, A, ε, d0,
b, L, residual, inputBill, room, range, m, G, LO, port, lower, upper, χ, routeError, lead, scale, K,
inst_4, weight, rho, gain, loss,
complement, fragment. Named E binders: R, hend, hcap0, hcap, hstep, hA, hε, hrange, hd0, hb, hL,
hresidual, hinputBill, hinitial, hcarry, hm, hbudget, hlocal, hgeometry, hV, hloading, hroom, hLO, hread,
hlower, hwindow, hupper, hpause, hports, hbefore, hqual, hoffmenu, _hw, _hweight, _hrho, _hgain,
_hloss, _hfragment, hinterval, hroute, hmargin. -/
@[clause "16.20" 2]
theorem result_16_20_shortfall_L47b
    {Ω : Type u_1} [inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
    {Λ : Type u_3} {J : Type u_4} [inst_1 : Fintype T] [inst_2 : Fintype Λ] [inst_3 : Fintype J]
    (E : MindFormal.StateExperiment Ω N n T Λ J) (M : ℕ) (endTime : NNReal) (hend : endTime ≤ E.horizon)
    (H : Fin M → NNReal) (cap : ℕ → NNReal) (hcap0 : cap 0 = 0) (hcap : ∀ (k : Fin M), cap (↑k : ℕ) + H k ≤ endTime)
    (hstep : ∀ (k : Fin M), cap (↑k : ℕ) + H k ≤ cap ((↑k : ℕ) + 1))
    (R : (k : Fin M) → Ω → MindFormal.FrozenReference E.mind.drift (H k)) (A : Fin M → Set Ω)
    (hA : ∀ (k : Fin M), MeasurableSet (A k)) (ε : Fin M → ℝ) (hε : ∀ (k : Fin M), 1 - ε k ≤ E.ground.μ.real (A k))
    (d0 b L residual inputBill room : Fin M → ℝ) (range : Fin M → NNReal) (hrange : ∀ (k : Fin M), 0 < range k)
    (hd0 : ∀ (k : Fin M), 0 ≤ d0 k) (hb : ∀ (k : Fin M), 0 < b k) (hL : ∀ (k : Fin M), 0 ≤ L k)
    (hresidual : ∀ (k : Fin M), 0 ≤ residual k) (hinputBill : ∀ (k : Fin M), 0 ≤ inputBill k)
    (hinitial :
      ∀ (h : 0 < M),
        ∀ ω ∈ A ⟨0, h⟩,
          ‖((E.supportHistory ω).state : (a : ℝ) → MindFormal.MindState (Fin N) n T Λ) 0 -
                (↑(R ⟨0, h⟩ ω).start : MindFormal.MindState (Fin N) n T Λ)‖ ≤
            d0 ⟨0, h⟩)
    (hcarry :
      ∀ (k : Fin M) (hk : (↑k : ℕ) + 1 < M),
        ∀ ω ∈ A ⟨(↑k : ℕ) + 1, hk⟩,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            (↑(MindFormal.DescribedChoice.queryCutValue E ((↑k : ℕ) + 1) ω) : ℝ) =
                (↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : ℝ) + (↑t : ℝ) →
              ∀ (x : MindFormal.PhysicalState N n T Λ),
                ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                        ((R k ω).path :
                            (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                          t‖ ≤
                    MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) →
                  ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                        (↑(R ⟨(↑k : ℕ) + 1, hk⟩ ω).start : MindFormal.MindState (Fin N) n T Λ)‖ ≤
                    d0 ⟨(↑k : ℕ) + 1, hk⟩)
    (m : Fin M → Ω → ℝ → ℝ)
    (hm : ∀ (k : Fin M), ∀ ω ∈ A k, IntervalIntegrable (m k ω) MeasureTheory.MeasureSpace.volume 0 (↑(H k) : ℝ))
    (hbudget :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            ∫ (s : ℝ) in 0..(↑t : ℝ), m k ω s ≤ residual k + inputBill k)
    (hlocal :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (hist : MindFormal.FiniteActionHistory (Fin N)),
            MindFormal.ChronologicalHistory hist →
              ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) (x : MindFormal.PhysicalState N n T Λ),
                ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                        ((R k ω).path :
                            (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                          t‖ ≤
                    room k →
                  ∀ (q : Fin N → ℝ),
                    (∀ (i : Fin N), q i ∈ ({0, 1} : Set ℝ)) →
                      ‖MindFormal.assembledDrift E.mind.drift
                              (MindFormal.strictPastInput E.world.world
                                ((↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : ℝ) + (↑t : ℝ)) hist ω)
                              q (↑x : MindFormal.MindState (Fin N) n T Λ) -
                            MindFormal.frozenForcing E.mind.drift (NNReal.coe_nonneg (H k)) (R k ω).input (R k ω).mode
                              (R k ω).path (↑t : ℝ)‖ ≤
                        L k *
                            ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                                ((R k ω).path :
                                    (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) →
                                      MindFormal.MindState (Fin N) n T Λ)
                                  t‖ +
                          m k ω (↑t : ℝ))
    (hgeometry :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            room k +
                  ‖((R k ω).path :
                          (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                        t -
                      (↑(R k ω).start : MindFormal.MindState (Fin N) n T Λ)‖ +
                d0 k <
              (↑(range k) : ℝ))
    (G : Fin M → MindFormal.DescribedChoice.innovationIndex N n T → ℝ)
    (hV : ∀ (k : Fin M) (i : MindFormal.DescribedChoice.innovationIndex N n T), 0 < G k i)
    (hloading :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (s0 : MindFormal.PhysicalState N n T Λ),
            ‖(↑s0 : MindFormal.MindState (Fin N) n T Λ) - (↑(R k ω).start : MindFormal.MindState (Fin N) n T Λ)‖ ≤ d0 k →
              ∀ (x : NNReal → MindFormal.PhysicalState N n T Λ) (hist : NNReal → MindFormal.FiniteActionHistory (Fin N)),
                (∀ (s : NNReal), MindFormal.ChronologicalHistory (hist s)) →
                  ∀ (q : NNReal → Fin N → ℝ),
                    (∀ (s : NNReal) (i : Fin N), q s i ∈ ({0, 1} : Set ℝ)) →
                      ∀ (i : MindFormal.DescribedChoice.innovationIndex N n T),
                        ∫⁻ (s : NNReal) in Set.Ioc 0 E.horizon,
                            if
                                (↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : WithTop NNReal) <
                                    (↑s : WithTop NNReal) ∧
                                  (↑s : WithTop NNReal) ≤
                                      (↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : WithTop NNReal) +
                                        (↑(H k) : WithTop NNReal) ∧
                                    ‖(↑(x s) : MindFormal.MindState (Fin N) n T Λ) -
                                          (↑s0 : MindFormal.MindState (Fin N) n T Λ)‖ ≤
                                      (↑(range k) : ℝ) then
                              ∑ j : J,
                                ‖E.mind.amplitude
                                      ((↑(x s) : MindFormal.MindState (Fin N) n T Λ),
                                        MindFormal.strictPastInput E.world.world (↑s : ℝ) (hist s) ω, q s)
                                      (MindFormal.DescribedChoice.innovationRow i) j‖ₑ ^
                                  2
                            else 0 ∂MathFin.ItoIntegralL2.timeMeasure ≤
                          ENNReal.ofReal (G k i))
    (hroom :
      ∀ (k : Fin M), MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) < room k)
    (LO : Fin M → ℝ) (hLO : ∀ (k : Fin M), 0 ≤ LO k)
    (hread :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) (x : MindFormal.PhysicalState N n T Λ),
            ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                    ((R k ω).path :
                        (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                      t‖ ≤
                room k →
              ∀ (i : Fin N),
                |(E.mind.reads.scores Bool.false : (a : MindFormal.PhysicalState N n T Λ) → Fin N → ℝ) x i -
                      MindFormal.DescribedChoice.referenceScore E (R k ω) t i| ≤
                  LO k *
                    ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                        ((R k ω).path :
                            (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                          t‖)
    (port : Fin M → Fin 2 ↪ Fin N) (lower upper : Fin M → Ω → ℝ) (hlower : ∀ (k : Fin M) (ω : Ω), 0 ≤ lower k ω)
    (hwindow : ∀ (k : Fin M) (ω : Ω), lower k ω ≤ upper k ω) (hupper : ∀ (k : Fin M) (ω : Ω), upper k ω ≤ (↑(H k) : ℝ))
    (hpause : ∀ (k : Fin M) (ω : Ω), MindFormal.DescribedChoice.queryPause E (↑k : ℕ) ≤ upper k ω)
    (hports : ∀ (k : Fin M) (i : Fin 2), E.mind.reads.outputs ((port k : (a : Fin 2) → Fin N) i) = Bool.true)
    (hbefore :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            MindFormal.DescribedChoice.queryPause E (↑k : ℕ) ≤ (↑t : ℝ) →
              (↑t : ℝ) < lower k ω →
                ∀ (i : Fin N),
                  E.mind.reads.outputs i = Bool.true →
                    MindFormal.DescribedChoice.referenceScore E (R k ω) t i +
                        LO k * MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) <
                      E.mind.reads.actionBar)
    (hqual :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          E.mind.reads.actionBar ≤
            MindFormal.DescribedChoice.referenceScore E (R k ω)
                ⟨upper k ω, ⟨LE.le.trans (hlower k ω) (hwindow k ω), hupper k ω⟩⟩ ((port k : (a : Fin 2) → Fin N) 0) -
              LO k * MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k))
    (hoffmenu :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) (i : Fin N),
            i ≠ (port k : (a : Fin 2) → Fin N) 0 →
              i ≠ (port k : (a : Fin 2) → Fin N) 1 →
                E.mind.reads.outputs i = Bool.true →
                  MindFormal.DescribedChoice.referenceScore E (R k ω) t i +
                      LO k * MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) <
                    E.mind.reads.actionBar)
    (χ : Fin M → Ω → ℝ) (routeError : Fin M → Ω → Fin 2 → ℝ)
    (lead scale : (k : Fin M) → Ω → (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type) → ℝ) {K : Type u_5}
    [inst_4 : Fintype K] (weight rho gain loss : Fin M → Ω → K → ℝ) (complement : Fin M → Bool) (fragment : Fin M → Ω → ℝ)
    (_hw : ∀ (k : Fin M) (ω : Ω) (j : K), 0 ≤ weight k ω j) (_hweight : ∀ (k : Fin M) (ω : Ω), ∑ j : K, weight k ω j = 1)
    (_hrho : ∀ (k : Fin M) (ω : Ω) (j : K), rho k ω j ∈ Set.Icc 0 1)
    (_hgain : ∀ (k : Fin M) (ω : Ω) (j : K), 0 < gain k ω j) (_hloss : ∀ (k : Fin M) (ω : Ω) (j : K), 0 < loss k ω j)
    (_hfragment : ∀ (k : Fin M) (ω : Ω), 0 ≤ fragment k ω)
    (hinterval :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          if complement k = Bool.true then
            ∑ j : K, weight k ω j * gain k ω j - fragment k ω <
              ∑ j : K, weight k ω j * rho k ω j * (gain k ω j + loss k ω j)
          else
            ∑ j : K, weight k ω j * rho k ω j * (gain k ω j + loss k ω j) <
              ∑ j : K, weight k ω j * loss k ω j + fragment k ω)
    (hroute :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            MindFormal.DescribedChoice.referenceScore E (R k ω) t ((port k : (a : Fin 2) → Fin N) 0) -
                MindFormal.DescribedChoice.referenceScore E (R k ω) t ((port k : (a : Fin 2) → Fin N) 1) =
              lead k ω t +
                scale k ω t *
                    (χ k ω *
                          (fragment k ω -
                            ∑ j : K,
                              weight k ω j *
                                if complement k = Bool.true then (1 - rho k ω j) * gain k ω j - rho k ω j * loss k ω j
                                else rho k ω j * gain k ω j - (1 - rho k ω j) * loss k ω j) +
                        routeError k ω 0 -
                      routeError k ω 1) /
                  (E.mind.activity.σ +
                    ∑ c : Fin N,
                      MindFormal.assembledInputs E.mind.drift ((R k ω).input (↑t : ℝ)) ((R k ω).mode (↑t : ℝ))
                        (((R k ω).path :
                            (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                          t)
                        c))
    (hmargin :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            (↑t : ℝ) ∈ Set.Icc (lower k ω) (upper k ω) →
              E.mind.reads.actionBar ≤
                  MindFormal.DescribedChoice.referenceScore E (R k ω) t ((port k : (a : Fin 2) → Fin N) 1) +
                    LO k * MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) →
                2 * (LO k * MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k)) <
                  lead k ω t +
                    scale k ω t *
                        (χ k ω *
                              (fragment k ω -
                                ∑ j : K,
                                  weight k ω j *
                                    if complement k = Bool.true then (1 - rho k ω j) * gain k ω j - rho k ω j * loss k ω j
                                    else rho k ω j * gain k ω j - (1 - rho k ω j) * loss k ω j) +
                            routeError k ω 0 -
                          routeError k ω 1) /
                      (E.mind.activity.σ +
                        ∑ c : Fin N,
                          MindFormal.assembledInputs E.mind.drift ((R k ω).input (↑t : ℝ)) ((R k ω).mode (↑t : ℝ))
                            (((R k ω).path :
                                (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) →
                                  MindFormal.MindState (Fin N) n T Λ)
                              t)
                            c)) :
    (∀ (k : Fin M),
        ∀ ω ∈ A k,
          0 <
            fragment k ω -
              ∑ j : K,
                weight k ω j *
                  if complement k = Bool.true then (1 - rho k ω j) * gain k ω j - rho k ω j * loss k ω j
                  else rho k ω j * gain k ω j - (1 - rho k ω j) * loss k ω j) ∧
      ∃ (good : Set Ω),
        MeasurableSet good ∧
          1 - Min.min 1 (∑ k : Fin M, Min.min 1 (ε k + MindFormal.DescribedChoice.excursionBill (b k) (G k) (H k))) ≤
              E.ground.μ.real good ∧
            ∀ ω ∈ good,
              ∀ (k : Fin M),
                ω ∈ A k ∧
                  (∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
                      ‖((E.supportHistory ω).state : (a : ℝ) → MindFormal.MindState (Fin N) n T Λ)
                                ((↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : ℝ) + (↑t : ℝ)) -
                              ((R k ω).path :
                                  (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) →
                                    MindFormal.MindState (Fin N) n T Λ)
                                t‖ ≤
                          MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) ∧
                        ‖((E.supportHistory ω).state : (a : ℝ) → MindFormal.MindState (Fin N) n T Λ)
                                ((↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : ℝ) + (↑t : ℝ)) -
                              ((R k ω).path :
                                  (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) →
                                    MindFormal.MindState (Fin N) n T Λ)
                                t‖ <
                          room k) ∧
                    ∃
                      t ∈
                        Set.Icc ((↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : ℝ) + lower k ω)
                          ((↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : ℝ) + upper k ω),
                      E.supportRecord endTime Bool.false (↑k : ℕ) ω = (t, Sum.inl ((port k : (a : Fin 2) → Fin N) 0)) :=
  @MindFormal.DescribedChoice.shortfall_native Ω inst N n T Λ J inst_1 inst_2 inst_3 E M endTime hend H cap
    hcap0 hcap hstep R A hA ε hε d0 b L residual inputBill room range hrange hd0 hb hL hresidual hinputBill
    hinitial hcarry m hm hbudget hlocal hgeometry G hV hloading hroom LO hLO hread port lower upper hlower
    hwindow hupper hpause hports hbefore hqual hoffmenu χ routeError lead scale K inst_4 weight rho gain
    loss complement fragment _hw _hweight _hrho _hgain _hloss _hfragment hinterval hroute hmargin

/-- 16.20; ORDER L47b. PI5b.10 transfers the owned-balance flattening comparison to both reversed native
bets. One loss function is shared across the finite family; the deduction weights and represented mean
are retained. The entry’s flattening-benefit-over-fragmentation-and-persistent-comparative-cost condition
is E. The positive owned comparison is derived, then its qualified-release and full finite continuation
margins give the actual ambiguous-bet answers. Every experiment is the original admitted StateExperiment
on its own state-dependent loading. The full assembled drift, vector banks, gain and D4 attention remain;
no actual enclosure, native act, report, conditional chance or derived score certificate is supplied. R
is verified reference data (E); all other named non-proof data and type/instance binders are P, and every
named h* condition below is E. The detail page L47.md gives the primitive conditions and derivation. No U
step is supplied. Named P binders: Ω,
inst, N, n, T, Λ, J,
inst_1,
inst_2,
inst_3, E, M, endTime, H, cap, A, ε, d0,
b, L, residual, inputBill, room, range, m, G, LO, port, lower, upper, χ, routeError, lead, scale, K,
inst_4, loss, weight, deduction, mean,
fragment, comparative. Named E binders: R, hend, hcap0, hcap, hstep, hA, hε, hrange, hd0, hb, hL,
hresidual, hinputBill, hinitial, hcarry, hm, hbudget, hlocal, hgeometry, hV, hloading, hroom, hLO, hread,
hlower, hwindow, hupper, hpause, hports, hbefore, hqual, hoffmenu, _hw, _hweight, _hdeduction,
_hmean, hcost, hroute, hmargin. -/
@[clause "16.20" 4]
theorem result_16_20_owned_L47b
    {Ω : Type u_1} [inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
    {Λ : Type u_3} {J : Type u_4} [inst_1 : Fintype T] [inst_2 : Fintype Λ] [inst_3 : Fintype J]
    (E : MindFormal.StateExperiment Ω N n T Λ J) (M : ℕ) (endTime : NNReal) (hend : endTime ≤ E.horizon)
    (H : Fin M → NNReal) (cap : ℕ → NNReal) (hcap0 : cap 0 = 0) (hcap : ∀ (k : Fin M), cap (↑k : ℕ) + H k ≤ endTime)
    (hstep : ∀ (k : Fin M), cap (↑k : ℕ) + H k ≤ cap ((↑k : ℕ) + 1))
    (R : (k : Fin M) → Ω → MindFormal.FrozenReference E.mind.drift (H k)) (A : Fin M → Set Ω)
    (hA : ∀ (k : Fin M), MeasurableSet (A k)) (ε : Fin M → ℝ) (hε : ∀ (k : Fin M), 1 - ε k ≤ E.ground.μ.real (A k))
    (d0 b L residual inputBill room : Fin M → ℝ) (range : Fin M → NNReal) (hrange : ∀ (k : Fin M), 0 < range k)
    (hd0 : ∀ (k : Fin M), 0 ≤ d0 k) (hb : ∀ (k : Fin M), 0 < b k) (hL : ∀ (k : Fin M), 0 ≤ L k)
    (hresidual : ∀ (k : Fin M), 0 ≤ residual k) (hinputBill : ∀ (k : Fin M), 0 ≤ inputBill k)
    (hinitial :
      ∀ (h : 0 < M),
        ∀ ω ∈ A ⟨0, h⟩,
          ‖((E.supportHistory ω).state : (a : ℝ) → MindFormal.MindState (Fin N) n T Λ) 0 -
                (↑(R ⟨0, h⟩ ω).start : MindFormal.MindState (Fin N) n T Λ)‖ ≤
            d0 ⟨0, h⟩)
    (hcarry :
      ∀ (k : Fin M) (hk : (↑k : ℕ) + 1 < M),
        ∀ ω ∈ A ⟨(↑k : ℕ) + 1, hk⟩,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            (↑(MindFormal.DescribedChoice.queryCutValue E ((↑k : ℕ) + 1) ω) : ℝ) =
                (↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : ℝ) + (↑t : ℝ) →
              ∀ (x : MindFormal.PhysicalState N n T Λ),
                ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                        ((R k ω).path :
                            (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                          t‖ ≤
                    MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) →
                  ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                        (↑(R ⟨(↑k : ℕ) + 1, hk⟩ ω).start : MindFormal.MindState (Fin N) n T Λ)‖ ≤
                    d0 ⟨(↑k : ℕ) + 1, hk⟩)
    (m : Fin M → Ω → ℝ → ℝ)
    (hm : ∀ (k : Fin M), ∀ ω ∈ A k, IntervalIntegrable (m k ω) MeasureTheory.MeasureSpace.volume 0 (↑(H k) : ℝ))
    (hbudget :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            ∫ (s : ℝ) in 0..(↑t : ℝ), m k ω s ≤ residual k + inputBill k)
    (hlocal :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (hist : MindFormal.FiniteActionHistory (Fin N)),
            MindFormal.ChronologicalHistory hist →
              ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) (x : MindFormal.PhysicalState N n T Λ),
                ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                        ((R k ω).path :
                            (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                          t‖ ≤
                    room k →
                  ∀ (q : Fin N → ℝ),
                    (∀ (i : Fin N), q i ∈ ({0, 1} : Set ℝ)) →
                      ‖MindFormal.assembledDrift E.mind.drift
                              (MindFormal.strictPastInput E.world.world
                                ((↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : ℝ) + (↑t : ℝ)) hist ω)
                              q (↑x : MindFormal.MindState (Fin N) n T Λ) -
                            MindFormal.frozenForcing E.mind.drift (NNReal.coe_nonneg (H k)) (R k ω).input (R k ω).mode
                              (R k ω).path (↑t : ℝ)‖ ≤
                        L k *
                            ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                                ((R k ω).path :
                                    (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) →
                                      MindFormal.MindState (Fin N) n T Λ)
                                  t‖ +
                          m k ω (↑t : ℝ))
    (hgeometry :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            room k +
                  ‖((R k ω).path :
                          (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                        t -
                      (↑(R k ω).start : MindFormal.MindState (Fin N) n T Λ)‖ +
                d0 k <
              (↑(range k) : ℝ))
    (G : Fin M → MindFormal.DescribedChoice.innovationIndex N n T → ℝ)
    (hV : ∀ (k : Fin M) (i : MindFormal.DescribedChoice.innovationIndex N n T), 0 < G k i)
    (hloading :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (s0 : MindFormal.PhysicalState N n T Λ),
            ‖(↑s0 : MindFormal.MindState (Fin N) n T Λ) - (↑(R k ω).start : MindFormal.MindState (Fin N) n T Λ)‖ ≤ d0 k →
              ∀ (x : NNReal → MindFormal.PhysicalState N n T Λ) (hist : NNReal → MindFormal.FiniteActionHistory (Fin N)),
                (∀ (s : NNReal), MindFormal.ChronologicalHistory (hist s)) →
                  ∀ (q : NNReal → Fin N → ℝ),
                    (∀ (s : NNReal) (i : Fin N), q s i ∈ ({0, 1} : Set ℝ)) →
                      ∀ (i : MindFormal.DescribedChoice.innovationIndex N n T),
                        ∫⁻ (s : NNReal) in Set.Ioc 0 E.horizon,
                            if
                                (↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : WithTop NNReal) <
                                    (↑s : WithTop NNReal) ∧
                                  (↑s : WithTop NNReal) ≤
                                      (↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : WithTop NNReal) +
                                        (↑(H k) : WithTop NNReal) ∧
                                    ‖(↑(x s) : MindFormal.MindState (Fin N) n T Λ) -
                                          (↑s0 : MindFormal.MindState (Fin N) n T Λ)‖ ≤
                                      (↑(range k) : ℝ) then
                              ∑ j : J,
                                ‖E.mind.amplitude
                                      ((↑(x s) : MindFormal.MindState (Fin N) n T Λ),
                                        MindFormal.strictPastInput E.world.world (↑s : ℝ) (hist s) ω, q s)
                                      (MindFormal.DescribedChoice.innovationRow i) j‖ₑ ^
                                  2
                            else 0 ∂MathFin.ItoIntegralL2.timeMeasure ≤
                          ENNReal.ofReal (G k i))
    (hroom :
      ∀ (k : Fin M), MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) < room k)
    (LO : Fin M → ℝ) (hLO : ∀ (k : Fin M), 0 ≤ LO k)
    (hread :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) (x : MindFormal.PhysicalState N n T Λ),
            ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                    ((R k ω).path :
                        (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                      t‖ ≤
                room k →
              ∀ (i : Fin N),
                |(E.mind.reads.scores Bool.false : (a : MindFormal.PhysicalState N n T Λ) → Fin N → ℝ) x i -
                      MindFormal.DescribedChoice.referenceScore E (R k ω) t i| ≤
                  LO k *
                    ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                        ((R k ω).path :
                            (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                          t‖)
    (port : Fin M → Fin 2 ↪ Fin N) (lower upper : Fin M → Ω → ℝ) (hlower : ∀ (k : Fin M) (ω : Ω), 0 ≤ lower k ω)
    (hwindow : ∀ (k : Fin M) (ω : Ω), lower k ω ≤ upper k ω) (hupper : ∀ (k : Fin M) (ω : Ω), upper k ω ≤ (↑(H k) : ℝ))
    (hpause : ∀ (k : Fin M) (ω : Ω), MindFormal.DescribedChoice.queryPause E (↑k : ℕ) ≤ upper k ω)
    (hports : ∀ (k : Fin M) (i : Fin 2), E.mind.reads.outputs ((port k : (a : Fin 2) → Fin N) i) = Bool.true)
    (hbefore :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            MindFormal.DescribedChoice.queryPause E (↑k : ℕ) ≤ (↑t : ℝ) →
              (↑t : ℝ) < lower k ω →
                ∀ (i : Fin N),
                  E.mind.reads.outputs i = Bool.true →
                    MindFormal.DescribedChoice.referenceScore E (R k ω) t i +
                        LO k * MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) <
                      E.mind.reads.actionBar)
    (hqual :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          E.mind.reads.actionBar ≤
            MindFormal.DescribedChoice.referenceScore E (R k ω)
                ⟨upper k ω, ⟨LE.le.trans (hlower k ω) (hwindow k ω), hupper k ω⟩⟩ ((port k : (a : Fin 2) → Fin N) 0) -
              LO k * MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k))
    (hoffmenu :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) (i : Fin N),
            i ≠ (port k : (a : Fin 2) → Fin N) 0 →
              i ≠ (port k : (a : Fin 2) → Fin N) 1 →
                E.mind.reads.outputs i = Bool.true →
                  MindFormal.DescribedChoice.referenceScore E (R k ω) t i +
                      LO k * MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) <
                    E.mind.reads.actionBar)
    (χ : Fin M → Ω → ℝ) (routeError : Fin M → Ω → Fin 2 → ℝ)
    (lead scale : (k : Fin M) → Ω → (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type) → ℝ) {K : Type u_5}
    [inst_4 : Fintype K] (loss : ℝ → ℝ) (weight deduction : Fin M → Ω → K → ℝ) (mean fragment comparative : Fin M → Ω → ℝ)
    (_hw : ∀ (k : Fin M) (ω : Ω) (j : K), 0 ≤ weight k ω j) (_hweight : ∀ (k : Fin M) (ω : Ω), ∑ j : K, weight k ω j = 1)
    (_hdeduction : ∀ (k : Fin M) (ω : Ω) (j : K), 0 ≤ deduction k ω j)
    (_hmean : ∀ (k : Fin M) (ω : Ω), ∑ j : K, weight k ω j * deduction k ω j = mean k ω)
    (hcost :
      ∀ (k : Fin M),
        ∀ ω ∈ A k, fragment k ω + comparative k ω < loss (mean k ω) - ∑ j : K, weight k ω j * loss (deduction k ω j))
    (hroute :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            MindFormal.DescribedChoice.referenceScore E (R k ω) t ((port k : (a : Fin 2) → Fin N) 0) -
                MindFormal.DescribedChoice.referenceScore E (R k ω) t ((port k : (a : Fin 2) → Fin N) 1) =
              lead k ω t +
                scale k ω t *
                    (χ k ω *
                          (loss (mean k ω) - ∑ j : K, weight k ω j * loss (deduction k ω j) - fragment k ω -
                            comparative k ω) +
                        routeError k ω 0 -
                      routeError k ω 1) /
                  (E.mind.activity.σ +
                    ∑ c : Fin N,
                      MindFormal.assembledInputs E.mind.drift ((R k ω).input (↑t : ℝ)) ((R k ω).mode (↑t : ℝ))
                        (((R k ω).path :
                            (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                          t)
                        c))
    (hmargin :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            (↑t : ℝ) ∈ Set.Icc (lower k ω) (upper k ω) →
              E.mind.reads.actionBar ≤
                  MindFormal.DescribedChoice.referenceScore E (R k ω) t ((port k : (a : Fin 2) → Fin N) 1) +
                    LO k * MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) →
                2 * (LO k * MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k)) <
                  lead k ω t +
                    scale k ω t *
                        (χ k ω *
                              (loss (mean k ω) - ∑ j : K, weight k ω j * loss (deduction k ω j) - fragment k ω -
                                comparative k ω) +
                            routeError k ω 0 -
                          routeError k ω 1) /
                      (E.mind.activity.σ +
                        ∑ c : Fin N,
                          MindFormal.assembledInputs E.mind.drift ((R k ω).input (↑t : ℝ)) ((R k ω).mode (↑t : ℝ))
                            (((R k ω).path :
                                (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) →
                                  MindFormal.MindState (Fin N) n T Λ)
                              t)
                            c)) :
    (∀ (k : Fin M),
        ∀ ω ∈ A k,
          0 < loss (mean k ω) - ∑ j : K, weight k ω j * loss (deduction k ω j) - fragment k ω - comparative k ω) ∧
      ∃ (good : Set Ω),
        MeasurableSet good ∧
          1 - Min.min 1 (∑ k : Fin M, Min.min 1 (ε k + MindFormal.DescribedChoice.excursionBill (b k) (G k) (H k))) ≤
              E.ground.μ.real good ∧
            ∀ ω ∈ good,
              ∀ (k : Fin M),
                ω ∈ A k ∧
                  (∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
                      ‖((E.supportHistory ω).state : (a : ℝ) → MindFormal.MindState (Fin N) n T Λ)
                                ((↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : ℝ) + (↑t : ℝ)) -
                              ((R k ω).path :
                                  (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) →
                                    MindFormal.MindState (Fin N) n T Λ)
                                t‖ ≤
                          MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) ∧
                        ‖((E.supportHistory ω).state : (a : ℝ) → MindFormal.MindState (Fin N) n T Λ)
                                ((↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : ℝ) + (↑t : ℝ)) -
                              ((R k ω).path :
                                  (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) →
                                    MindFormal.MindState (Fin N) n T Λ)
                                t‖ <
                          room k) ∧
                    ∃
                      t ∈
                        Set.Icc ((↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : ℝ) + lower k ω)
                          ((↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : ℝ) + upper k ω),
                      E.supportRecord endTime Bool.false (↑k : ℕ) ω = (t, Sum.inl ((port k : (a : Fin 2) → Fin N) 0)) :=
  @MindFormal.DescribedChoice.owned_native Ω inst N n T Λ J inst_1 inst_2 inst_3 E M endTime hend H cap hcap0
    hcap hstep R A hA ε hε d0 b L residual inputBill room range hrange hd0 hb hL hresidual hinputBill hinitial
    hcarry m hm hbudget hlocal hgeometry G hV hloading hroom LO hLO hread port lower upper hlower hwindow
    hupper hpause hports hbefore hqual hoffmenu χ routeError lead scale K inst_4 loss weight deduction
    mean fragment comparative _hw _hweight _hdeduction _hmean hcost hroute hmargin

/-- 16.20; ORDER L47b. The complete finite continuation and own-noise certificate transfers every applicable
urn comparison. The statement permits any verified continuing reference, arbitrary entering states and
finite family, full gain/value/attention/act dynamics, all native pulses and returned inputs. Reference
before/qualification/qualified-rival conditions are primitive application E controls. The stopping cuts,
actual enclosure, score certificate, native word and failure bill are proved. Every experiment is the
original admitted StateExperiment on its own state-dependent loading. The full assembled drift, vector
banks, gain and D4 attention remain; no actual enclosure, native act, report, conditional chance or
derived score certificate is supplied. R is verified reference data (E); all other named non-proof data
and type/instance binders are P, and every named h* condition below is E. The detail page L47.md gives
the primitive conditions and derivation. No U step is supplied. Named P binders: Ω,
inst, N, n, T, Λ, J,
inst_1,
inst_2,
inst_3, E, M, endTime, H, cap,
A, ε, d0, b, L, residual, inputBill, room, range, m, G, LO, lower, upper, word. Named E binders: R, hend,
hcap0, hcap, hstep, hA, hε, hrange, hd0, hb, hL, hresidual, hinputBill, hinitial, hcarry, hm, hbudget,
hlocal, hgeometry, hV, hloading, hroom, hLO, hread, hlower, hwindow, hupper, hpause, houtput, hbefore,
hqual, horder. -/
@[clause "16.20" 6]
theorem result_16_20_continuation_L47b
    {Ω : Type u_1} [inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
    {Λ : Type u_3} {J : Type u_4} [inst_1 : Fintype T] [inst_2 : Fintype Λ] [inst_3 : Fintype J]
    (E : MindFormal.StateExperiment Ω N n T Λ J) (M : ℕ) (endTime : NNReal) (hend : endTime ≤ E.horizon)
    (H : Fin M → NNReal) (cap : ℕ → NNReal) (hcap0 : cap 0 = 0) (hcap : ∀ (k : Fin M), cap (↑k : ℕ) + H k ≤ endTime)
    (hstep : ∀ (k : Fin M), cap (↑k : ℕ) + H k ≤ cap ((↑k : ℕ) + 1))
    (R : (k : Fin M) → Ω → MindFormal.FrozenReference E.mind.drift (H k)) (A : Fin M → Set Ω)
    (hA : ∀ (k : Fin M), MeasurableSet (A k)) (ε : Fin M → ℝ) (hε : ∀ (k : Fin M), 1 - ε k ≤ E.ground.μ.real (A k))
    (d0 b L residual inputBill room : Fin M → ℝ) (range : Fin M → NNReal) (hrange : ∀ (k : Fin M), 0 < range k)
    (hd0 : ∀ (k : Fin M), 0 ≤ d0 k) (hb : ∀ (k : Fin M), 0 < b k) (hL : ∀ (k : Fin M), 0 ≤ L k)
    (hresidual : ∀ (k : Fin M), 0 ≤ residual k) (hinputBill : ∀ (k : Fin M), 0 ≤ inputBill k)
    (hinitial :
      ∀ (h : 0 < M),
        ∀ ω ∈ A ⟨0, h⟩,
          ‖((E.supportHistory ω).state : (a : ℝ) → MindFormal.MindState (Fin N) n T Λ) 0 -
                (↑(R ⟨0, h⟩ ω).start : MindFormal.MindState (Fin N) n T Λ)‖ ≤
            d0 ⟨0, h⟩)
    (hcarry :
      ∀ (k : Fin M) (hk : (↑k : ℕ) + 1 < M),
        ∀ ω ∈ A ⟨(↑k : ℕ) + 1, hk⟩,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            (↑(MindFormal.DescribedChoice.queryCutValue E ((↑k : ℕ) + 1) ω) : ℝ) =
                (↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : ℝ) + (↑t : ℝ) →
              ∀ (x : MindFormal.PhysicalState N n T Λ),
                ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                        ((R k ω).path :
                            (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                          t‖ ≤
                    MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) →
                  ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                        (↑(R ⟨(↑k : ℕ) + 1, hk⟩ ω).start : MindFormal.MindState (Fin N) n T Λ)‖ ≤
                    d0 ⟨(↑k : ℕ) + 1, hk⟩)
    (m : Fin M → Ω → ℝ → ℝ)
    (hm : ∀ (k : Fin M), ∀ ω ∈ A k, IntervalIntegrable (m k ω) MeasureTheory.MeasureSpace.volume 0 (↑(H k) : ℝ))
    (hbudget :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            ∫ (s : ℝ) in 0..(↑t : ℝ), m k ω s ≤ residual k + inputBill k)
    (hlocal :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (hist : MindFormal.FiniteActionHistory (Fin N)),
            MindFormal.ChronologicalHistory hist →
              ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) (x : MindFormal.PhysicalState N n T Λ),
                ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                        ((R k ω).path :
                            (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                          t‖ ≤
                    room k →
                  ∀ (q : Fin N → ℝ),
                    (∀ (i : Fin N), q i ∈ ({0, 1} : Set ℝ)) →
                      ‖MindFormal.assembledDrift E.mind.drift
                              (MindFormal.strictPastInput E.world.world
                                ((↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : ℝ) + (↑t : ℝ)) hist ω)
                              q (↑x : MindFormal.MindState (Fin N) n T Λ) -
                            MindFormal.frozenForcing E.mind.drift (NNReal.coe_nonneg (H k)) (R k ω).input (R k ω).mode
                              (R k ω).path (↑t : ℝ)‖ ≤
                        L k *
                            ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                                ((R k ω).path :
                                    (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) →
                                      MindFormal.MindState (Fin N) n T Λ)
                                  t‖ +
                          m k ω (↑t : ℝ))
    (hgeometry :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            room k +
                  ‖((R k ω).path :
                          (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                        t -
                      (↑(R k ω).start : MindFormal.MindState (Fin N) n T Λ)‖ +
                d0 k <
              (↑(range k) : ℝ))
    (G : Fin M → MindFormal.DescribedChoice.innovationIndex N n T → ℝ)
    (hV : ∀ (k : Fin M) (i : MindFormal.DescribedChoice.innovationIndex N n T), 0 < G k i)
    (hloading :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (s0 : MindFormal.PhysicalState N n T Λ),
            ‖(↑s0 : MindFormal.MindState (Fin N) n T Λ) - (↑(R k ω).start : MindFormal.MindState (Fin N) n T Λ)‖ ≤ d0 k →
              ∀ (x : NNReal → MindFormal.PhysicalState N n T Λ) (hist : NNReal → MindFormal.FiniteActionHistory (Fin N)),
                (∀ (s : NNReal), MindFormal.ChronologicalHistory (hist s)) →
                  ∀ (q : NNReal → Fin N → ℝ),
                    (∀ (s : NNReal) (i : Fin N), q s i ∈ ({0, 1} : Set ℝ)) →
                      ∀ (i : MindFormal.DescribedChoice.innovationIndex N n T),
                        ∫⁻ (s : NNReal) in Set.Ioc 0 E.horizon,
                            if
                                (↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : WithTop NNReal) <
                                    (↑s : WithTop NNReal) ∧
                                  (↑s : WithTop NNReal) ≤
                                      (↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : WithTop NNReal) +
                                        (↑(H k) : WithTop NNReal) ∧
                                    ‖(↑(x s) : MindFormal.MindState (Fin N) n T Λ) -
                                          (↑s0 : MindFormal.MindState (Fin N) n T Λ)‖ ≤
                                      (↑(range k) : ℝ) then
                              ∑ j : J,
                                ‖E.mind.amplitude
                                      ((↑(x s) : MindFormal.MindState (Fin N) n T Λ),
                                        MindFormal.strictPastInput E.world.world (↑s : ℝ) (hist s) ω, q s)
                                      (MindFormal.DescribedChoice.innovationRow i) j‖ₑ ^
                                  2
                            else 0 ∂MathFin.ItoIntegralL2.timeMeasure ≤
                          ENNReal.ofReal (G k i))
    (hroom :
      ∀ (k : Fin M), MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) < room k)
    (LO : Fin M → ℝ) (hLO : ∀ (k : Fin M), 0 ≤ LO k)
    (hread :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) (x : MindFormal.PhysicalState N n T Λ),
            ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                    ((R k ω).path :
                        (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                      t‖ ≤
                room k →
              ∀ (i : Fin N),
                |(E.mind.reads.scores Bool.false : (a : MindFormal.PhysicalState N n T Λ) → Fin N → ℝ) x i -
                      MindFormal.DescribedChoice.referenceScore E (R k ω) t i| ≤
                  LO k *
                    ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                        ((R k ω).path :
                            (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                          t‖)
    (lower upper : Fin M → Ω → ℝ) (hlower : ∀ (k : Fin M) (ω : Ω), 0 ≤ lower k ω)
    (hwindow : ∀ (k : Fin M) (ω : Ω), lower k ω ≤ upper k ω) (hupper : ∀ (k : Fin M) (ω : Ω), upper k ω ≤ (↑(H k) : ℝ))
    (hpause : ∀ (k : Fin M) (ω : Ω), MindFormal.DescribedChoice.queryPause E (↑k : ℕ) ≤ upper k ω)
    (word : Ω → Fin M → Fin N) (houtput : ∀ (k : Fin M), ∀ ω ∈ A k, E.mind.reads.outputs (word ω k) = Bool.true)
    (hbefore :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            MindFormal.DescribedChoice.queryPause E (↑k : ℕ) ≤ (↑t : ℝ) →
              (↑t : ℝ) < lower k ω →
                ∀ (i : Fin N),
                  E.mind.reads.outputs i = Bool.true →
                    MindFormal.DescribedChoice.referenceScore E (R k ω) t i +
                        LO k * MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) <
                      E.mind.reads.actionBar)
    (hqual :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          E.mind.reads.actionBar ≤
            MindFormal.DescribedChoice.referenceScore E (R k ω)
                ⟨upper k ω, ⟨LE.le.trans (hlower k ω) (hwindow k ω), hupper k ω⟩⟩ (word ω k) -
              LO k * MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k))
    (horder :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            (↑t : ℝ) ∈ Set.Icc (lower k ω) (upper k ω) →
              ∀ (i : Fin N),
                i ≠ word ω k →
                  E.mind.reads.outputs i = Bool.true →
                    E.mind.reads.actionBar ≤
                        MindFormal.DescribedChoice.referenceScore E (R k ω) t i +
                          LO k *
                            MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) →
                      MindFormal.DescribedChoice.referenceScore E (R k ω) t i +
                          LO k *
                            MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) <
                        MindFormal.DescribedChoice.referenceScore E (R k ω) t (word ω k) -
                          LO k *
                            MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k)) :
    ∃ (good : Set Ω),
      MeasurableSet good ∧
        1 - Min.min 1 (∑ k : Fin M, Min.min 1 (ε k + MindFormal.DescribedChoice.excursionBill (b k) (G k) (H k))) ≤
            E.ground.μ.real good ∧
          ∀ ω ∈ good,
            ∀ (k : Fin M),
              ω ∈ A k ∧
                (∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
                    ‖((E.supportHistory ω).state : (a : ℝ) → MindFormal.MindState (Fin N) n T Λ)
                              ((↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : ℝ) + (↑t : ℝ)) -
                            ((R k ω).path :
                                (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) →
                                  MindFormal.MindState (Fin N) n T Λ)
                              t‖ ≤
                        MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) ∧
                      ‖((E.supportHistory ω).state : (a : ℝ) → MindFormal.MindState (Fin N) n T Λ)
                              ((↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : ℝ) + (↑t : ℝ)) -
                            ((R k ω).path :
                                (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) →
                                  MindFormal.MindState (Fin N) n T Λ)
                              t‖ <
                        room k) ∧
                  ∃
                    t ∈
                      Set.Icc ((↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : ℝ) + lower k ω)
                        ((↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : ℝ) + upper k ω),
                    E.supportRecord endTime Bool.false (↑k : ℕ) ω = (t, Sum.inl (word ω k)) :=
  @MindFormal.DescribedChoice.policy_native Ω inst N n T Λ J inst_1 inst_2 inst_3 E M endTime hend H cap hcap0
    hcap hstep R A hA ε hε d0 b L residual inputBill room range hrange hd0 hb hL hresidual hinputBill hinitial
    hcarry m hm hbudget hlocal hgeometry G hV hloading hroom LO hLO hread lower upper hlower hwindow hupper
    hpause word houtput hbefore hqual horder

/-- 16.19; ORDER L47b. FF1.3–4 infers all four gain/loss and rare/likely directions from the actual finite
native binary catalogue. The entire certified interval, including grid tolerance and represented-domain
intersection, must lie on the indicated signed side of the mean. Endpoint coverage is checked only on the
instrument’s certified preparations. Point and interval cells may coexist; multiple roots need no
monotonicity inside an enclosure. Loss cash equivalents use negative signed magnitudes. Every experiment
is the original admitted StateExperiment on its own state-dependent loading. The full assembled drift,
vector banks, gain and D4 attention remain; no actual enclosure, native act, report, conditional chance
or derived score certificate is supplied. R is verified reference data (E); all other named non-proof
data and type/instance binders are P, and every named h* condition below is E. The detail page L47.md
gives the primitive conditions and derivation. No U step is supplied. Named P binders: Ω,
inst, N, n, T, Λ, J,
inst_1,
inst_2,
inst_3, E, M, endTime, H, cap,
A, ε, d0, b, L, residual, inputBill, room, range, m, G, LO, C, port, cell, amount, F, Q, e, χ, B,
εinstrument, decode, lo, hi, grid, tolerance, represented, point, sign, root, slope, mean, seeking, Ilo,
Ihi, fourCell. Named E binders: R, hend, hcap0, hcap, hstep, hA, hε, hrange, hd0, hb, hL, hresidual,
hinputBill, hinitial, hcarry, hm, hbudget, hlocal, hgeometry, hV, hloading, hroom, hLO, hread, hχ,
hports, hcontrast, hband, hdeadline, hoffmenu, heligible, hB, hBprob, hleft, hright, hsound, htotal,
hsign, hdirection, hpoint, hpointData, hamount, hfourSign, hfourSeeking, hbracket. -/
@[clause "16.19" 1]
theorem result_16_19_fourfold_L47b
    {Ω : Type u_1} [inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
    {Λ : Type u_3} {J : Type u_4} [inst_1 : Fintype T] [inst_2 : Fintype Λ] [inst_3 : Fintype J]
    (E : MindFormal.StateExperiment Ω N n T Λ J) (M : ℕ) (endTime : NNReal) (hend : endTime ≤ E.horizon)
    (H : Fin M → NNReal) (cap : ℕ → NNReal) (hcap0 : cap 0 = 0) (hcap : ∀ (k : Fin M), cap (↑k : ℕ) + H k ≤ endTime)
    (hstep : ∀ (k : Fin M), cap (↑k : ℕ) + H k ≤ cap ((↑k : ℕ) + 1))
    (R : (k : Fin M) → Ω → MindFormal.FrozenReference E.mind.drift (H k)) (A : Fin M → Set Ω)
    (hA : ∀ (k : Fin M), MeasurableSet (A k)) (ε : Fin M → ℝ) (hε : ∀ (k : Fin M), 1 - ε k ≤ E.ground.μ.real (A k))
    (d0 b L residual inputBill room : Fin M → ℝ) (range : Fin M → NNReal) (hrange : ∀ (k : Fin M), 0 < range k)
    (hd0 : ∀ (k : Fin M), 0 ≤ d0 k) (hb : ∀ (k : Fin M), 0 < b k) (hL : ∀ (k : Fin M), 0 ≤ L k)
    (hresidual : ∀ (k : Fin M), 0 ≤ residual k) (hinputBill : ∀ (k : Fin M), 0 ≤ inputBill k)
    (hinitial :
      ∀ (h : 0 < M),
        ∀ ω ∈ A ⟨0, h⟩,
          ‖((E.supportHistory ω).state : (a : ℝ) → MindFormal.MindState (Fin N) n T Λ) 0 -
                (↑(R ⟨0, h⟩ ω).start : MindFormal.MindState (Fin N) n T Λ)‖ ≤
            d0 ⟨0, h⟩)
    (hcarry :
      ∀ (k : Fin M) (hk : (↑k : ℕ) + 1 < M),
        ∀ ω ∈ A ⟨(↑k : ℕ) + 1, hk⟩,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            (↑(MindFormal.DescribedChoice.queryCutValue E ((↑k : ℕ) + 1) ω) : ℝ) =
                (↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : ℝ) + (↑t : ℝ) →
              ∀ (x : MindFormal.PhysicalState N n T Λ),
                ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                        ((R k ω).path :
                            (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                          t‖ ≤
                    MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) →
                  ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                        (↑(R ⟨(↑k : ℕ) + 1, hk⟩ ω).start : MindFormal.MindState (Fin N) n T Λ)‖ ≤
                    d0 ⟨(↑k : ℕ) + 1, hk⟩)
    (m : Fin M → Ω → ℝ → ℝ)
    (hm : ∀ (k : Fin M), ∀ ω ∈ A k, IntervalIntegrable (m k ω) MeasureTheory.MeasureSpace.volume 0 (↑(H k) : ℝ))
    (hbudget :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            ∫ (s : ℝ) in 0..(↑t : ℝ), m k ω s ≤ residual k + inputBill k)
    (hlocal :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (hist : MindFormal.FiniteActionHistory (Fin N)),
            MindFormal.ChronologicalHistory hist →
              ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) (x : MindFormal.PhysicalState N n T Λ),
                ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                        ((R k ω).path :
                            (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                          t‖ ≤
                    room k →
                  ∀ (q : Fin N → ℝ),
                    (∀ (i : Fin N), q i ∈ ({0, 1} : Set ℝ)) →
                      ‖MindFormal.assembledDrift E.mind.drift
                              (MindFormal.strictPastInput E.world.world
                                ((↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : ℝ) + (↑t : ℝ)) hist ω)
                              q (↑x : MindFormal.MindState (Fin N) n T Λ) -
                            MindFormal.frozenForcing E.mind.drift (NNReal.coe_nonneg (H k)) (R k ω).input (R k ω).mode
                              (R k ω).path (↑t : ℝ)‖ ≤
                        L k *
                            ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                                ((R k ω).path :
                                    (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) →
                                      MindFormal.MindState (Fin N) n T Λ)
                                  t‖ +
                          m k ω (↑t : ℝ))
    (hgeometry :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            room k +
                  ‖((R k ω).path :
                          (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                        t -
                      (↑(R k ω).start : MindFormal.MindState (Fin N) n T Λ)‖ +
                d0 k <
              (↑(range k) : ℝ))
    (G : Fin M → MindFormal.DescribedChoice.innovationIndex N n T → ℝ)
    (hV : ∀ (k : Fin M) (i : MindFormal.DescribedChoice.innovationIndex N n T), 0 < G k i)
    (hloading :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (s0 : MindFormal.PhysicalState N n T Λ),
            ‖(↑s0 : MindFormal.MindState (Fin N) n T Λ) - (↑(R k ω).start : MindFormal.MindState (Fin N) n T Λ)‖ ≤ d0 k →
              ∀ (x : NNReal → MindFormal.PhysicalState N n T Λ) (hist : NNReal → MindFormal.FiniteActionHistory (Fin N)),
                (∀ (s : NNReal), MindFormal.ChronologicalHistory (hist s)) →
                  ∀ (q : NNReal → Fin N → ℝ),
                    (∀ (s : NNReal) (i : Fin N), q s i ∈ ({0, 1} : Set ℝ)) →
                      ∀ (i : MindFormal.DescribedChoice.innovationIndex N n T),
                        ∫⁻ (s : NNReal) in Set.Ioc 0 E.horizon,
                            if
                                (↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : WithTop NNReal) <
                                    (↑s : WithTop NNReal) ∧
                                  (↑s : WithTop NNReal) ≤
                                      (↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : WithTop NNReal) +
                                        (↑(H k) : WithTop NNReal) ∧
                                    ‖(↑(x s) : MindFormal.MindState (Fin N) n T Λ) -
                                          (↑s0 : MindFormal.MindState (Fin N) n T Λ)‖ ≤
                                      (↑(range k) : ℝ) then
                              ∑ j : J,
                                ‖E.mind.amplitude
                                      ((↑(x s) : MindFormal.MindState (Fin N) n T Λ),
                                        MindFormal.strictPastInput E.world.world (↑s : ℝ) (hist s) ω, q s)
                                      (MindFormal.DescribedChoice.innovationRow i) j‖ₑ ^
                                  2
                            else 0 ∂MathFin.ItoIntegralL2.timeMeasure ≤
                          ENNReal.ofReal (G k i))
    (hroom :
      ∀ (k : Fin M), MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) < room k)
    (LO : Fin M → ℝ) (hLO : ∀ (k : Fin M), 0 ≤ LO k)
    (hread :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) (x : MindFormal.PhysicalState N n T Λ),
            ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                    ((R k ω).path :
                        (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                      t‖ ≤
                room k →
              ∀ (i : Fin N),
                |(E.mind.reads.scores Bool.false : (a : MindFormal.PhysicalState N n T Λ) → Fin N → ℝ) x i -
                      MindFormal.DescribedChoice.referenceScore E (R k ω) t i| ≤
                  LO k *
                    ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                        ((R k ω).path :
                            (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                          t‖)
    {C : Type u_5} (port : Fin M → Fin 2 ↪ Fin N) (cell : Fin M → C) (amount : Fin M → Ω → ℝ) (F : C → Ω → ℝ → ℝ)
    (Q : C → Ω → ℝ) (e : C → ℝ) (χ : Fin M → Ω → ℝ) (hχ : ∀ (k : Fin M) (ω : Ω), 0 < χ k ω)
    (hports : ∀ (k : Fin M) (i : Fin 2), E.mind.reads.outputs ((port k : (a : Fin 2) → Fin N) i) = Bool.true)
    (hcontrast :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            MindFormal.DescribedChoice.referenceScore E (R k ω) t ((port k : (a : Fin 2) → Fin N) 0) -
                MindFormal.DescribedChoice.referenceScore E (R k ω) t ((port k : (a : Fin 2) → Fin N) 1) =
              χ k ω * (Q (cell k) ω - F (cell k) ω (amount k ω)))
    (hband :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          2 * (LO k * MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k)) ≤
            χ k ω * e (cell k))
    (hdeadline :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          E.mind.reads.actionBar ≤
            Max.max
                (MindFormal.DescribedChoice.referenceScore E (R k ω) ⟨(↑(H k) : ℝ), ⟨NNReal.coe_nonneg (H k), le_rfl⟩⟩
                  ((port k : (a : Fin 2) → Fin N) 0))
                (MindFormal.DescribedChoice.referenceScore E (R k ω) ⟨(↑(H k) : ℝ), ⟨NNReal.coe_nonneg (H k), le_rfl⟩⟩
                  ((port k : (a : Fin 2) → Fin N) 1)) -
              LO k * MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k))
    (hoffmenu :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) (i : Fin N),
            i ≠ (port k : (a : Fin 2) → Fin N) 0 →
              i ≠ (port k : (a : Fin 2) → Fin N) 1 →
                E.mind.reads.outputs i = Bool.true →
                  MindFormal.DescribedChoice.referenceScore E (R k ω) t i +
                      LO k * MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) <
                    E.mind.reads.actionBar)
    (heligible : ∀ (k : Fin M), MindFormal.DescribedChoice.queryPause E (↑k : ℕ) ≤ (↑(H k) : ℝ)) (B : Set Ω)
    (hB : MeasurableSet B) (εinstrument : ℝ) (hBprob : 1 - εinstrument ≤ E.ground.μ.real B)
    (decode : C → Ω → (Fin M → Fin N ⊕ Unit) → Option ℝ) (lo hi : C → Ω → ℝ) (grid tolerance : C → ℝ)
    (represented : C → Ω → Set ℝ) (point : C → Bool)
    (hleft :
      ∀ (k : Fin M) (ω : Ω),
        point (cell k) = Bool.false → amount k ω < lo (cell k) ω → F (cell k) ω (amount k ω) < Q (cell k) ω - e (cell k))
    (hright :
      ∀ (k : Fin M) (ω : Ω),
        point (cell k) = Bool.false → hi (cell k) ω < amount k ω → Q (cell k) ω + e (cell k) < F (cell k) ω (amount k ω))
    (hsound :
      ∀ ω ∈ B,
        ∀ (word : Fin M → Fin N ⊕ Unit) (c : C) (r : ℝ),
          decode c ω word = Option.some r →
            ∃ (a : Fin M) (b : Fin M),
              cell a = c ∧
                cell b = c ∧
                  amount a ω ≤ amount b ω ∧
                    (word a = Sum.inl ((port a : (a : Fin 2) → Fin N) 0)) ≠
                        (word b = Sum.inl ((port b : (a : Fin 2) → Fin N) 0)) ∧
                      amount b ω - amount a ω + tolerance c ≤ grid c ∧
                        r ∈ Set.Icc (amount a ω - tolerance c) (amount b ω + tolerance c) ∧ r ∈ represented c ω)
    (htotal :
      ∀ ω ∈ B,
        ∀ (word : Fin M → Fin N ⊕ Unit) (c : C),
          (∃ (a : Fin M) (b : Fin M),
              cell a = c ∧
                cell b = c ∧
                  amount a ω ≤ amount b ω ∧
                    word a = Sum.inl ((port a : (a : Fin 2) → Fin N) 0) ∧
                      word b = Sum.inl ((port b : (a : Fin 2) → Fin N) 1)) →
            ∃ (r : ℝ), decode c ω word = Option.some r)
    (sign : C → ℝ) (hsign : ∀ (c : C), |sign c| = 1) (root slope mean : C → Ω → ℝ) (seeking : C → Bool)
    (hdirection :
      ∀ (c : C) (ω : Ω),
        ∀ r ∈ Set.Icc (lo c ω - grid c) (hi c ω + grid c) ∩ represented c ω,
          (seeking c = Bool.true → mean c ω < sign c * r) ∧ (seeking c = Bool.false → sign c * r < mean c ω))
    (Ilo Ihi : C → Ω → ℝ)
    (hpoint :
      ∀ (c : C) (ω : Ω), point c = Bool.true → lo c ω = root c ω - e c / slope c ω ∧ hi c ω = root c ω + e c / slope c ω)
    (hpointData :
      ∀ (c : C) (ω : Ω),
        point c = Bool.true →
          root c ω ∈ Set.Icc (Ilo c ω) (Ihi c ω) ∧
            F c ω (root c ω) = Q c ω ∧
              0 < slope c ω ∧
                0 ≤ e c ∧
                  ContinuousOn (F c ω) (Set.Icc (Ilo c ω) (Ihi c ω)) ∧
                    DifferentiableOn ℝ (F c ω) (Set.Ioo (Ilo c ω) (Ihi c ω)) ∧
                      ∀ x ∈ Set.Ioo (Ilo c ω) (Ihi c ω), slope c ω ≤ deriv (F c ω) x)
    (hamount : ∀ (k : Fin M) (ω : Ω), point (cell k) = Bool.true → amount k ω ∈ Set.Icc (Ilo (cell k) ω) (Ihi (cell k) ω))
    (fourCell : Bool → Bool → C)
    (hfourSign : ∀ (loss rare : Bool), sign (fourCell loss rare) = if loss = Bool.true then -1 else 1)
    (hfourSeeking : ∀ (loss rare : Bool), seeking (fourCell loss rare) = (loss ^^ rare))
    (hbracket :
      ∀ (loss rare : Bool),
        ∀ ω ∈ B,
          ∃ (a : Fin M) (b : Fin M),
            cell a = fourCell loss rare ∧
              cell b = fourCell loss rare ∧
                amount a ω ≤ amount b ω ∧
                  F (fourCell loss rare) ω (amount a ω) < Q (fourCell loss rare) ω - e (fourCell loss rare) ∧
                    Q (fourCell loss rare) ω + e (fourCell loss rare) < F (fourCell loss rare) ω (amount b ω)) :
    ∃ (good : Set Ω),
      MeasurableSet good ∧
        1 - Min.min 1 (∑ k : Fin M, Min.min 1 (ε k + MindFormal.DescribedChoice.excursionBill (b k) (G k) (H k))) -
              εinstrument ≤
            E.ground.μ.real good ∧
          ∀ ω ∈ good,
            ∀ (loss rare : Bool),
              ∃ (r : ℝ),
                (decode (fourCell loss rare) ω fun (k : Fin M) => (E.supportRecord endTime Bool.false (↑k : ℕ) ω).2) =
                    Option.some r ∧
                  r ∈
                      Set.Icc (lo (fourCell loss rare) ω - grid (fourCell loss rare))
                          (hi (fourCell loss rare) ω + grid (fourCell loss rare)) ∩
                        represented (fourCell loss rare) ω ∧
                    (if loss = Bool.true then if rare = Bool.true then -1 else 1
                        else if rare = Bool.true then 1 else -1) *
                        ((if loss = Bool.true then -r else r) - mean (fourCell loss rare) ω) >
                      0 :=
  @MindFormal.DescribedChoice.cash_fourfold_native Ω inst N n T Λ J inst_1 inst_2 inst_3 E M endTime hend H
    cap hcap0 hcap hstep R A hA ε hε d0 b L residual inputBill room range hrange hd0 hb hL hresidual
    hinputBill hinitial hcarry m hm hbudget hlocal hgeometry G hV hloading hroom LO hLO hread C port cell
    amount F Q e χ hχ hports hcontrast hband hdeadline hoffmenu heligible B hB εinstrument hBprob decode lo hi
    grid tolerance represented point hleft hright hsound htotal sign hsign root slope mean seeking hdirection
    Ilo Ihi hpoint hpointData hamount fourCell hfourSign hfourSeeking hbracket

/-- 16.19; ORDER L47b. FF1.4 derives the complete-comparator error e/slope+grid and the full sequential
probability bill, retaining arbitrary finite or adaptive amounts. The mean-value theorem proves the
point-band outer tests from the complete slope; interval cells retain their certified outer tests without
internal monotonicity. Every native answer is binary even in the thin band. Every returned switch is
localized; verified outer endpoints give a return, and an unbracketed cell remains censored. Every
experiment is the original admitted StateExperiment on its own state-dependent loading. The full
assembled drift, vector banks, gain and D4 attention remain; no actual enclosure, native act, report,
conditional chance or derived score certificate is supplied. R is verified reference data (E); all other
named non-proof data and type/instance binders are P, and every named h* condition below is E. The detail
page L47.md gives the primitive conditions and derivation. No U step is supplied. Named P binders: Ω,
inst, N, n, T, Λ, J,
inst_1,
inst_2,
inst_3, E, M, endTime, H, cap,
A, ε, d0, b, L, residual, inputBill, room, range, m, G, LO, C, port, cell, amount, F, Q, e, χ, B,
εinstrument, decode, lo, hi, grid, tolerance, represented, point, sign, root, slope, mean, seeking, Ilo,
Ihi. Named E binders: R, hend, hcap0, hcap, hstep, hA, hε, hrange, hd0, hb, hL, hresidual, hinputBill,
hinitial, hcarry, hm, hbudget, hlocal, hgeometry, hV, hloading, hroom, hLO, hread, hχ, hports, hcontrast,
hband, hdeadline, hoffmenu, heligible, hB, hBprob, hleft, hright, hsound, htotal, hsign, hdirection,
hpoint, hpointData, hamount. The global seeking/aversion direction premise makes this an entry-only sufficient corner; L55 supplies localization and local agreement without it. -/
@[clause "16.19"]
theorem result_16_19_margins_L47b
    {Ω : Type u_1} [inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
    {Λ : Type u_3} {J : Type u_4} [inst_1 : Fintype T] [inst_2 : Fintype Λ] [inst_3 : Fintype J]
    (E : MindFormal.StateExperiment Ω N n T Λ J) (M : ℕ) (endTime : NNReal) (hend : endTime ≤ E.horizon)
    (H : Fin M → NNReal) (cap : ℕ → NNReal) (hcap0 : cap 0 = 0) (hcap : ∀ (k : Fin M), cap (↑k : ℕ) + H k ≤ endTime)
    (hstep : ∀ (k : Fin M), cap (↑k : ℕ) + H k ≤ cap ((↑k : ℕ) + 1))
    (R : (k : Fin M) → Ω → MindFormal.FrozenReference E.mind.drift (H k)) (A : Fin M → Set Ω)
    (hA : ∀ (k : Fin M), MeasurableSet (A k)) (ε : Fin M → ℝ) (hε : ∀ (k : Fin M), 1 - ε k ≤ E.ground.μ.real (A k))
    (d0 b L residual inputBill room : Fin M → ℝ) (range : Fin M → NNReal) (hrange : ∀ (k : Fin M), 0 < range k)
    (hd0 : ∀ (k : Fin M), 0 ≤ d0 k) (hb : ∀ (k : Fin M), 0 < b k) (hL : ∀ (k : Fin M), 0 ≤ L k)
    (hresidual : ∀ (k : Fin M), 0 ≤ residual k) (hinputBill : ∀ (k : Fin M), 0 ≤ inputBill k)
    (hinitial :
      ∀ (h : 0 < M),
        ∀ ω ∈ A ⟨0, h⟩,
          ‖((E.supportHistory ω).state : (a : ℝ) → MindFormal.MindState (Fin N) n T Λ) 0 -
                (↑(R ⟨0, h⟩ ω).start : MindFormal.MindState (Fin N) n T Λ)‖ ≤
            d0 ⟨0, h⟩)
    (hcarry :
      ∀ (k : Fin M) (hk : (↑k : ℕ) + 1 < M),
        ∀ ω ∈ A ⟨(↑k : ℕ) + 1, hk⟩,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            (↑(MindFormal.DescribedChoice.queryCutValue E ((↑k : ℕ) + 1) ω) : ℝ) =
                (↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : ℝ) + (↑t : ℝ) →
              ∀ (x : MindFormal.PhysicalState N n T Λ),
                ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                        ((R k ω).path :
                            (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                          t‖ ≤
                    MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) →
                  ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                        (↑(R ⟨(↑k : ℕ) + 1, hk⟩ ω).start : MindFormal.MindState (Fin N) n T Λ)‖ ≤
                    d0 ⟨(↑k : ℕ) + 1, hk⟩)
    (m : Fin M → Ω → ℝ → ℝ)
    (hm : ∀ (k : Fin M), ∀ ω ∈ A k, IntervalIntegrable (m k ω) MeasureTheory.MeasureSpace.volume 0 (↑(H k) : ℝ))
    (hbudget :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            ∫ (s : ℝ) in 0..(↑t : ℝ), m k ω s ≤ residual k + inputBill k)
    (hlocal :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (hist : MindFormal.FiniteActionHistory (Fin N)),
            MindFormal.ChronologicalHistory hist →
              ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) (x : MindFormal.PhysicalState N n T Λ),
                ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                        ((R k ω).path :
                            (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                          t‖ ≤
                    room k →
                  ∀ (q : Fin N → ℝ),
                    (∀ (i : Fin N), q i ∈ ({0, 1} : Set ℝ)) →
                      ‖MindFormal.assembledDrift E.mind.drift
                              (MindFormal.strictPastInput E.world.world
                                ((↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : ℝ) + (↑t : ℝ)) hist ω)
                              q (↑x : MindFormal.MindState (Fin N) n T Λ) -
                            MindFormal.frozenForcing E.mind.drift (NNReal.coe_nonneg (H k)) (R k ω).input (R k ω).mode
                              (R k ω).path (↑t : ℝ)‖ ≤
                        L k *
                            ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                                ((R k ω).path :
                                    (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) →
                                      MindFormal.MindState (Fin N) n T Λ)
                                  t‖ +
                          m k ω (↑t : ℝ))
    (hgeometry :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            room k +
                  ‖((R k ω).path :
                          (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                        t -
                      (↑(R k ω).start : MindFormal.MindState (Fin N) n T Λ)‖ +
                d0 k <
              (↑(range k) : ℝ))
    (G : Fin M → MindFormal.DescribedChoice.innovationIndex N n T → ℝ)
    (hV : ∀ (k : Fin M) (i : MindFormal.DescribedChoice.innovationIndex N n T), 0 < G k i)
    (hloading :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (s0 : MindFormal.PhysicalState N n T Λ),
            ‖(↑s0 : MindFormal.MindState (Fin N) n T Λ) - (↑(R k ω).start : MindFormal.MindState (Fin N) n T Λ)‖ ≤ d0 k →
              ∀ (x : NNReal → MindFormal.PhysicalState N n T Λ) (hist : NNReal → MindFormal.FiniteActionHistory (Fin N)),
                (∀ (s : NNReal), MindFormal.ChronologicalHistory (hist s)) →
                  ∀ (q : NNReal → Fin N → ℝ),
                    (∀ (s : NNReal) (i : Fin N), q s i ∈ ({0, 1} : Set ℝ)) →
                      ∀ (i : MindFormal.DescribedChoice.innovationIndex N n T),
                        ∫⁻ (s : NNReal) in Set.Ioc 0 E.horizon,
                            if
                                (↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : WithTop NNReal) <
                                    (↑s : WithTop NNReal) ∧
                                  (↑s : WithTop NNReal) ≤
                                      (↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : WithTop NNReal) +
                                        (↑(H k) : WithTop NNReal) ∧
                                    ‖(↑(x s) : MindFormal.MindState (Fin N) n T Λ) -
                                          (↑s0 : MindFormal.MindState (Fin N) n T Λ)‖ ≤
                                      (↑(range k) : ℝ) then
                              ∑ j : J,
                                ‖E.mind.amplitude
                                      ((↑(x s) : MindFormal.MindState (Fin N) n T Λ),
                                        MindFormal.strictPastInput E.world.world (↑s : ℝ) (hist s) ω, q s)
                                      (MindFormal.DescribedChoice.innovationRow i) j‖ₑ ^
                                  2
                            else 0 ∂MathFin.ItoIntegralL2.timeMeasure ≤
                          ENNReal.ofReal (G k i))
    (hroom :
      ∀ (k : Fin M), MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) < room k)
    (LO : Fin M → ℝ) (hLO : ∀ (k : Fin M), 0 ≤ LO k)
    (hread :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) (x : MindFormal.PhysicalState N n T Λ),
            ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                    ((R k ω).path :
                        (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                      t‖ ≤
                room k →
              ∀ (i : Fin N),
                |(E.mind.reads.scores Bool.false : (a : MindFormal.PhysicalState N n T Λ) → Fin N → ℝ) x i -
                      MindFormal.DescribedChoice.referenceScore E (R k ω) t i| ≤
                  LO k *
                    ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                        ((R k ω).path :
                            (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                          t‖)
    {C : Type u_5} (port : Fin M → Fin 2 ↪ Fin N) (cell : Fin M → C) (amount : Fin M → Ω → ℝ) (F : C → Ω → ℝ → ℝ)
    (Q : C → Ω → ℝ) (e : C → ℝ) (χ : Fin M → Ω → ℝ) (hχ : ∀ (k : Fin M) (ω : Ω), 0 < χ k ω)
    (hports : ∀ (k : Fin M) (i : Fin 2), E.mind.reads.outputs ((port k : (a : Fin 2) → Fin N) i) = Bool.true)
    (hcontrast :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            MindFormal.DescribedChoice.referenceScore E (R k ω) t ((port k : (a : Fin 2) → Fin N) 0) -
                MindFormal.DescribedChoice.referenceScore E (R k ω) t ((port k : (a : Fin 2) → Fin N) 1) =
              χ k ω * (Q (cell k) ω - F (cell k) ω (amount k ω)))
    (hband :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          2 * (LO k * MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k)) ≤
            χ k ω * e (cell k))
    (hdeadline :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          E.mind.reads.actionBar ≤
            Max.max
                (MindFormal.DescribedChoice.referenceScore E (R k ω) ⟨(↑(H k) : ℝ), ⟨NNReal.coe_nonneg (H k), le_rfl⟩⟩
                  ((port k : (a : Fin 2) → Fin N) 0))
                (MindFormal.DescribedChoice.referenceScore E (R k ω) ⟨(↑(H k) : ℝ), ⟨NNReal.coe_nonneg (H k), le_rfl⟩⟩
                  ((port k : (a : Fin 2) → Fin N) 1)) -
              LO k * MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k))
    (hoffmenu :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) (i : Fin N),
            i ≠ (port k : (a : Fin 2) → Fin N) 0 →
              i ≠ (port k : (a : Fin 2) → Fin N) 1 →
                E.mind.reads.outputs i = Bool.true →
                  MindFormal.DescribedChoice.referenceScore E (R k ω) t i +
                      LO k * MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) <
                    E.mind.reads.actionBar)
    (heligible : ∀ (k : Fin M), MindFormal.DescribedChoice.queryPause E (↑k : ℕ) ≤ (↑(H k) : ℝ)) (B : Set Ω)
    (hB : MeasurableSet B) (εinstrument : ℝ) (hBprob : 1 - εinstrument ≤ E.ground.μ.real B)
    (decode : C → Ω → (Fin M → Fin N ⊕ Unit) → Option ℝ) (lo hi : C → Ω → ℝ) (grid tolerance : C → ℝ)
    (represented : C → Ω → Set ℝ) (point : C → Bool)
    (hleft :
      ∀ (k : Fin M) (ω : Ω),
        point (cell k) = Bool.false → amount k ω < lo (cell k) ω → F (cell k) ω (amount k ω) < Q (cell k) ω - e (cell k))
    (hright :
      ∀ (k : Fin M) (ω : Ω),
        point (cell k) = Bool.false → hi (cell k) ω < amount k ω → Q (cell k) ω + e (cell k) < F (cell k) ω (amount k ω))
    (hsound :
      ∀ ω ∈ B,
        ∀ (word : Fin M → Fin N ⊕ Unit) (c : C) (r : ℝ),
          decode c ω word = Option.some r →
            ∃ (a : Fin M) (b : Fin M),
              cell a = c ∧
                cell b = c ∧
                  amount a ω ≤ amount b ω ∧
                    (word a = Sum.inl ((port a : (a : Fin 2) → Fin N) 0)) ≠
                        (word b = Sum.inl ((port b : (a : Fin 2) → Fin N) 0)) ∧
                      amount b ω - amount a ω + tolerance c ≤ grid c ∧
                        r ∈ Set.Icc (amount a ω - tolerance c) (amount b ω + tolerance c) ∧ r ∈ represented c ω)
    (htotal :
      ∀ ω ∈ B,
        ∀ (word : Fin M → Fin N ⊕ Unit) (c : C),
          (∃ (a : Fin M) (b : Fin M),
              cell a = c ∧
                cell b = c ∧
                  amount a ω ≤ amount b ω ∧
                    word a = Sum.inl ((port a : (a : Fin 2) → Fin N) 0) ∧
                      word b = Sum.inl ((port b : (a : Fin 2) → Fin N) 1)) →
            ∃ (r : ℝ), decode c ω word = Option.some r)
    (sign : C → ℝ) (hsign : ∀ (c : C), |sign c| = 1) (root slope mean : C → Ω → ℝ) (seeking : C → Bool)
    (hdirection :
      ∀ (c : C) (ω : Ω),
        ∀ r ∈ Set.Icc (lo c ω - grid c) (hi c ω + grid c) ∩ represented c ω,
          (seeking c = Bool.true → mean c ω < sign c * r) ∧ (seeking c = Bool.false → sign c * r < mean c ω))
    (Ilo Ihi : C → Ω → ℝ)
    (hpoint :
      ∀ (c : C) (ω : Ω), point c = Bool.true → lo c ω = root c ω - e c / slope c ω ∧ hi c ω = root c ω + e c / slope c ω)
    (hpointData :
      ∀ (c : C) (ω : Ω),
        point c = Bool.true →
          root c ω ∈ Set.Icc (Ilo c ω) (Ihi c ω) ∧
            F c ω (root c ω) = Q c ω ∧
              0 < slope c ω ∧
                0 ≤ e c ∧
                  ContinuousOn (F c ω) (Set.Icc (Ilo c ω) (Ihi c ω)) ∧
                    DifferentiableOn ℝ (F c ω) (Set.Ioo (Ilo c ω) (Ihi c ω)) ∧
                      ∀ x ∈ Set.Ioo (Ilo c ω) (Ihi c ω), slope c ω ≤ deriv (F c ω) x)
    (hamount :
      ∀ (k : Fin M) (ω : Ω), point (cell k) = Bool.true → amount k ω ∈ Set.Icc (Ilo (cell k) ω) (Ihi (cell k) ω)) :
    ∃ (good : Set Ω),
      MeasurableSet good ∧
        good ⊆ B ∧
          1 - Min.min 1 (∑ k : Fin M, Min.min 1 (ε k + MindFormal.DescribedChoice.excursionBill (b k) (G k) (H k))) -
                εinstrument ≤
              E.ground.μ.real good ∧
            ∀ ω ∈ good,
              (∀ (k : Fin M),
                  (∃ (t : ℝ) (j : Fin 2),
                      E.supportRecord endTime Bool.false (↑k : ℕ) ω = (t, Sum.inl ((port k : (a : Fin 2) → Fin N) j))) ∧
                    (F (cell k) ω (amount k ω) < Q (cell k) ω - e (cell k) →
                        (E.supportRecord endTime Bool.false (↑k : ℕ) ω).2 = Sum.inl ((port k : (a : Fin 2) → Fin N) 0)) ∧
                      (Q (cell k) ω + e (cell k) < F (cell k) ω (amount k ω) →
                        (E.supportRecord endTime Bool.false (↑k : ℕ) ω).2 = Sum.inl ((port k : (a : Fin 2) → Fin N) 1))) ∧
                (∀ (c : C) (r : ℝ),
                    (decode c ω fun (k : Fin M) => (E.supportRecord endTime Bool.false (↑k : ℕ) ω).2) = Option.some r →
                      r ∈ Set.Icc (lo c ω - grid c) (hi c ω + grid c) ∩ represented c ω ∧
                        (point c = Bool.true → |sign c * r - sign c * root c ω| ≤ e c / slope c ω + grid c) ∧
                          (seeking c = Bool.true → mean c ω < sign c * r) ∧
                            (seeking c = Bool.false → sign c * r < mean c ω)) ∧
                  ∀ (c : C),
                    (∃ (a : Fin M) (b : Fin M),
                        cell a = c ∧
                          cell b = c ∧
                            amount a ω ≤ amount b ω ∧
                              F c ω (amount a ω) < Q c ω - e c ∧ Q c ω + e c < F c ω (amount b ω)) →
                      ∃ (r : ℝ),
                        (decode c ω fun (k : Fin M) => (E.supportRecord endTime Bool.false (↑k : ℕ) ω).2) = Option.some r :=
  @MindFormal.DescribedChoice.cash_margins_native Ω inst N n T Λ J inst_1 inst_2 inst_3 E M endTime hend H cap
    hcap0 hcap hstep R A hA ε hε d0 b L residual inputBill room range hrange hd0 hb hL hresidual hinputBill
    hinitial hcarry m hm hbudget hlocal hgeometry G hV hloading hroom LO hLO hread C port cell amount F Q e χ
    hχ hports hcontrast hband hdeadline hoffmenu heligible B hB εinstrument hBprob decode lo hi grid tolerance
    represented point hleft hright hsound htotal sign hsign root slope mean seeking hdirection Ilo Ihi hpoint
    hpointData hamount

/-- 16.19; ORDER L47b. The separately acquired 16.16 numerical-report route reads the same complete
comparator. Monetary equalization is the entry’s independently checked calibration, not an identity of
latent value. Strict monotonicity and range/equalization prove the unique mathematical inverse; the
actual native report has the full signed quantization-plus-retention bound. A loss-avoidance bid remains
a nonnegative payment magnitude and its cash equivalent is negative. Every experiment is the original
admitted StateExperiment on its own state-dependent loading. The full assembled drift, vector banks, gain
and D4 attention remain; no actual enclosure, native act, report, conditional chance or derived score
certificate is supplied. R is verified reference data (E); all other named non-proof data and
type/instance binders are P, and every named h* condition below is E. The detail page L47.md gives the
primitive conditions and derivation. No U step is supplied. Named P binders: Ω,
inst, N, n, T, Λ, J,
inst_1,
inst_2,
inst_3, E, M, endTime, H, cap, A,
ε, d0, b, L, residual, inputBill, room, range, m, G, LO, lower, upper, word, K, slot, read, price,
baseline, decode, εreport, referenceRetention, LR, LJ, separate, F, Q, I, sign. Named E binders: R, hend,
hcap0, hcap, hstep, hA, hε, hrange, hd0, hb, hL, hresidual, hinputBill, hinitial, hcarry, hm, hbudget,
hlocal, hgeometry, hV, hloading, hroom, hLO, hread, hlower, hwindow, hupper, hpause, houtput, hbefore,
hqual, horder, hLR, hLJ, href, hreadLocal, hquantize, hmap, hgap, hmono, hregion, hequalize, hsign,
hnonnegative. -/
@[clause "16.19" 6]
theorem result_16_19_report_L47b
    {Ω : Type u_1} [inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
    {Λ : Type u_3} {J : Type u_4} [inst_1 : Fintype T] [inst_2 : Fintype Λ] [inst_3 : Fintype J]
    (E : MindFormal.StateExperiment Ω N n T Λ J) (M : ℕ) (endTime : NNReal) (hend : endTime ≤ E.horizon)
    (H : Fin M → NNReal) (cap : ℕ → NNReal) (hcap0 : cap 0 = 0) (hcap : ∀ (k : Fin M), cap (↑k : ℕ) + H k ≤ endTime)
    (hstep : ∀ (k : Fin M), cap (↑k : ℕ) + H k ≤ cap ((↑k : ℕ) + 1))
    (R : (k : Fin M) → Ω → MindFormal.FrozenReference E.mind.drift (H k)) (A : Fin M → Set Ω)
    (hA : ∀ (k : Fin M), MeasurableSet (A k)) (ε : Fin M → ℝ) (hε : ∀ (k : Fin M), 1 - ε k ≤ E.ground.μ.real (A k))
    (d0 b L residual inputBill room : Fin M → ℝ) (range : Fin M → NNReal) (hrange : ∀ (k : Fin M), 0 < range k)
    (hd0 : ∀ (k : Fin M), 0 ≤ d0 k) (hb : ∀ (k : Fin M), 0 < b k) (hL : ∀ (k : Fin M), 0 ≤ L k)
    (hresidual : ∀ (k : Fin M), 0 ≤ residual k) (hinputBill : ∀ (k : Fin M), 0 ≤ inputBill k)
    (hinitial :
      ∀ (h : 0 < M),
        ∀ ω ∈ A ⟨0, h⟩,
          ‖((E.supportHistory ω).state : (a : ℝ) → MindFormal.MindState (Fin N) n T Λ) 0 -
                (↑(R ⟨0, h⟩ ω).start : MindFormal.MindState (Fin N) n T Λ)‖ ≤
            d0 ⟨0, h⟩)
    (hcarry :
      ∀ (k : Fin M) (hk : (↑k : ℕ) + 1 < M),
        ∀ ω ∈ A ⟨(↑k : ℕ) + 1, hk⟩,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            (↑(MindFormal.DescribedChoice.queryCutValue E ((↑k : ℕ) + 1) ω) : ℝ) =
                (↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : ℝ) + (↑t : ℝ) →
              ∀ (x : MindFormal.PhysicalState N n T Λ),
                ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                        ((R k ω).path :
                            (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                          t‖ ≤
                    MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) →
                  ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                        (↑(R ⟨(↑k : ℕ) + 1, hk⟩ ω).start : MindFormal.MindState (Fin N) n T Λ)‖ ≤
                    d0 ⟨(↑k : ℕ) + 1, hk⟩)
    (m : Fin M → Ω → ℝ → ℝ)
    (hm : ∀ (k : Fin M), ∀ ω ∈ A k, IntervalIntegrable (m k ω) MeasureTheory.MeasureSpace.volume 0 (↑(H k) : ℝ))
    (hbudget :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            ∫ (s : ℝ) in 0..(↑t : ℝ), m k ω s ≤ residual k + inputBill k)
    (hlocal :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (hist : MindFormal.FiniteActionHistory (Fin N)),
            MindFormal.ChronologicalHistory hist →
              ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) (x : MindFormal.PhysicalState N n T Λ),
                ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                        ((R k ω).path :
                            (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                          t‖ ≤
                    room k →
                  ∀ (q : Fin N → ℝ),
                    (∀ (i : Fin N), q i ∈ ({0, 1} : Set ℝ)) →
                      ‖MindFormal.assembledDrift E.mind.drift
                              (MindFormal.strictPastInput E.world.world
                                ((↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : ℝ) + (↑t : ℝ)) hist ω)
                              q (↑x : MindFormal.MindState (Fin N) n T Λ) -
                            MindFormal.frozenForcing E.mind.drift (NNReal.coe_nonneg (H k)) (R k ω).input (R k ω).mode
                              (R k ω).path (↑t : ℝ)‖ ≤
                        L k *
                            ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                                ((R k ω).path :
                                    (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) →
                                      MindFormal.MindState (Fin N) n T Λ)
                                  t‖ +
                          m k ω (↑t : ℝ))
    (hgeometry :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            room k +
                  ‖((R k ω).path :
                          (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                        t -
                      (↑(R k ω).start : MindFormal.MindState (Fin N) n T Λ)‖ +
                d0 k <
              (↑(range k) : ℝ))
    (G : Fin M → MindFormal.DescribedChoice.innovationIndex N n T → ℝ)
    (hV : ∀ (k : Fin M) (i : MindFormal.DescribedChoice.innovationIndex N n T), 0 < G k i)
    (hloading :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (s0 : MindFormal.PhysicalState N n T Λ),
            ‖(↑s0 : MindFormal.MindState (Fin N) n T Λ) - (↑(R k ω).start : MindFormal.MindState (Fin N) n T Λ)‖ ≤ d0 k →
              ∀ (x : NNReal → MindFormal.PhysicalState N n T Λ) (hist : NNReal → MindFormal.FiniteActionHistory (Fin N)),
                (∀ (s : NNReal), MindFormal.ChronologicalHistory (hist s)) →
                  ∀ (q : NNReal → Fin N → ℝ),
                    (∀ (s : NNReal) (i : Fin N), q s i ∈ ({0, 1} : Set ℝ)) →
                      ∀ (i : MindFormal.DescribedChoice.innovationIndex N n T),
                        ∫⁻ (s : NNReal) in Set.Ioc 0 E.horizon,
                            if
                                (↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : WithTop NNReal) <
                                    (↑s : WithTop NNReal) ∧
                                  (↑s : WithTop NNReal) ≤
                                      (↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : WithTop NNReal) +
                                        (↑(H k) : WithTop NNReal) ∧
                                    ‖(↑(x s) : MindFormal.MindState (Fin N) n T Λ) -
                                          (↑s0 : MindFormal.MindState (Fin N) n T Λ)‖ ≤
                                      (↑(range k) : ℝ) then
                              ∑ j : J,
                                ‖E.mind.amplitude
                                      ((↑(x s) : MindFormal.MindState (Fin N) n T Λ),
                                        MindFormal.strictPastInput E.world.world (↑s : ℝ) (hist s) ω, q s)
                                      (MindFormal.DescribedChoice.innovationRow i) j‖ₑ ^
                                  2
                            else 0 ∂MathFin.ItoIntegralL2.timeMeasure ≤
                          ENNReal.ofReal (G k i))
    (hroom :
      ∀ (k : Fin M), MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) < room k)
    (LO : Fin M → ℝ) (hLO : ∀ (k : Fin M), 0 ≤ LO k)
    (hread :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) (x : MindFormal.PhysicalState N n T Λ),
            ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                    ((R k ω).path :
                        (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                      t‖ ≤
                room k →
              ∀ (i : Fin N),
                |(E.mind.reads.scores Bool.false : (a : MindFormal.PhysicalState N n T Λ) → Fin N → ℝ) x i -
                      MindFormal.DescribedChoice.referenceScore E (R k ω) t i| ≤
                  LO k *
                    ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                        ((R k ω).path :
                            (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                          t‖)
    (lower upper : Fin M → Ω → ℝ) (hlower : ∀ (k : Fin M) (ω : Ω), 0 ≤ lower k ω)
    (hwindow : ∀ (k : Fin M) (ω : Ω), lower k ω ≤ upper k ω) (hupper : ∀ (k : Fin M) (ω : Ω), upper k ω ≤ (↑(H k) : ℝ))
    (hpause : ∀ (k : Fin M) (ω : Ω), MindFormal.DescribedChoice.queryPause E (↑k : ℕ) ≤ upper k ω)
    (word : Ω → Fin M → Fin N) (houtput : ∀ (k : Fin M), ∀ ω ∈ A k, E.mind.reads.outputs (word ω k) = Bool.true)
    (hbefore :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            MindFormal.DescribedChoice.queryPause E (↑k : ℕ) ≤ (↑t : ℝ) →
              (↑t : ℝ) < lower k ω →
                ∀ (i : Fin N),
                  E.mind.reads.outputs i = Bool.true →
                    MindFormal.DescribedChoice.referenceScore E (R k ω) t i +
                        LO k * MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) <
                      E.mind.reads.actionBar)
    (hqual :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          E.mind.reads.actionBar ≤
            MindFormal.DescribedChoice.referenceScore E (R k ω)
                ⟨upper k ω, ⟨LE.le.trans (hlower k ω) (hwindow k ω), hupper k ω⟩⟩ (word ω k) -
              LO k * MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k))
    (horder :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            (↑t : ℝ) ∈ Set.Icc (lower k ω) (upper k ω) →
              ∀ (i : Fin N),
                i ≠ word ω k →
                  E.mind.reads.outputs i = Bool.true →
                    E.mind.reads.actionBar ≤
                        MindFormal.DescribedChoice.referenceScore E (R k ω) t i +
                          LO k *
                            MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) →
                      MindFormal.DescribedChoice.referenceScore E (R k ω) t i +
                          LO k *
                            MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) <
                        MindFormal.DescribedChoice.referenceScore E (R k ω) t (word ω k) -
                          LO k * MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k))
    {K : Type u_5} (slot : K → Fin M) (read : K → MindFormal.PhysicalState N n T Λ → ℝ) (price : K → ℝ → ℝ)
    (baseline : K → Ω → ℝ) (decode : K → Ω → (Fin M → Fin N ⊕ Unit) → ℝ) (εreport referenceRetention LR LJ : K → ℝ)
    (hLR : ∀ (c : K), 0 ≤ LR c) (hLJ : ∀ (c : K), 0 ≤ LJ c)
    (href :
      ∀ (c : K),
        ∀ ω ∈ A (slot c),
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H (slot c)) : ℝ)) : Type)),
            |read c
                    ⟨((R (slot c) ω).path :
                          (a : (↑(MindFormal.HorizonTime (↑(H (slot c)) : ℝ)) : Type)) →
                            MindFormal.MindState (Fin N) n T Λ)
                        t,
                      (R (slot c) ω).physical t⟩ -
                  baseline c ω| ≤
              referenceRetention c)
    (hreadLocal :
      ∀ (c : K),
        ∀ ω ∈ A (slot c),
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H (slot c)) : ℝ)) : Type)) (x : MindFormal.PhysicalState N n T Λ),
            ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                    ((R (slot c) ω).path :
                        (a : (↑(MindFormal.HorizonTime (↑(H (slot c)) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                      t‖ ≤
                room (slot c) →
              |read c x -
                    read c
                      ⟨((R (slot c) ω).path :
                            (a : (↑(MindFormal.HorizonTime (↑(H (slot c)) : ℝ)) : Type)) →
                              MindFormal.MindState (Fin N) n T Λ)
                          t,
                        (R (slot c) ω).physical t⟩| ≤
                LR c *
                  ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                      ((R (slot c) ω).path :
                          (a : (↑(MindFormal.HorizonTime (↑(H (slot c)) : ℝ)) : Type)) →
                            MindFormal.MindState (Fin N) n T Λ)
                        t‖)
    (hquantize :
      ∀ (c : K),
        ∀ ω ∈ A (slot c),
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H (slot c)) : ℝ)) : Type)) (x : MindFormal.PhysicalState N n T Λ),
            ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                    ((R (slot c) ω).path :
                        (a : (↑(MindFormal.HorizonTime (↑(H (slot c)) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                      t‖ ≤
                room (slot c) →
              |(decode c ω fun (k : Fin M) => Sum.inl (word ω k)) - price c (read c x)| ≤ εreport c)
    (hmap :
      ∀ (c : K) (ω : Ω) (y : ℝ),
        |y - baseline c ω| ≤
            referenceRetention c +
              LR c *
                MindFormal.DescribedChoice.errorSize (d0 (slot c)) (b (slot c)) (residual (slot c)) (inputBill (slot c))
                  (L (slot c)) (H (slot c)) →
          |price c y - price c (baseline c ω)| ≤ LJ c * |y - baseline c ω|)
    (separate : K → K → Prop)
    (hgap :
      ∀ (a b_1 : K),
        separate a b_1 →
          ∀ (ω : Ω),
            εreport a +
                  LJ a *
                    (referenceRetention a +
                      LR a *
                        MindFormal.DescribedChoice.errorSize (d0 (slot a)) (b (slot a)) (residual (slot a))
                          (inputBill (slot a)) (L (slot a)) (H (slot a))) +
                (εreport b_1 +
                  LJ b_1 *
                    (referenceRetention b_1 +
                      LR b_1 *
                        MindFormal.DescribedChoice.errorSize (d0 (slot b_1)) (b (slot b_1)) (residual (slot b_1))
                          (inputBill (slot b_1)) (L (slot b_1)) (H (slot b_1)))) <
              price b_1 (baseline b_1 ω) - price a (baseline a ω))
    (F : K → Ω → ℝ → ℝ) (Q : K → Ω → ℝ) (I : K → Set ℝ) (hmono : ∀ (c : K) (ω : Ω), StrictMonoOn (F c ω) (I c))
    (hregion : ∀ (c : K) (ω : Ω), price c (baseline c ω) ∈ I c)
    (hequalize : ∀ (c : K) (ω : Ω), F c ω (price c (baseline c ω)) = Q c ω) (sign : K → ℝ)
    (hsign : ∀ (c : K), |sign c| = 1) (hnonnegative : ∀ (c : K) (ω : Ω) (w : Fin M → Fin N ⊕ Unit), 0 ≤ decode c ω w) :
    ∃ (good : Set Ω),
      MeasurableSet good ∧
        1 - Min.min 1 (∑ k : Fin M, Min.min 1 (ε k + MindFormal.DescribedChoice.excursionBill (b k) (G k) (H k))) ≤
            E.ground.μ.real good ∧
          ∀ ω ∈ good,
            (∀ (k : Fin M),
                ∃
                  t ∈
                    Set.Icc ((↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : ℝ) + lower k ω)
                      ((↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : ℝ) + upper k ω),
                  E.supportRecord endTime Bool.false (↑k : ℕ) ω = (t, Sum.inl (word ω k))) ∧
              ∀ (c : K),
                (∃! x : ℝ, x ∈ I c ∧ F c ω x = Q c ω) ∧
                  (∀ x ∈ I c, F c ω x = Q c ω → x = price c (baseline c ω)) ∧
                    (0 ≤ decode c ω fun (k : Fin M) => (E.supportRecord endTime Bool.false (↑k : ℕ) ω).2) ∧
                      |(sign c * decode c ω fun (k : Fin M) => (E.supportRecord endTime Bool.false (↑k : ℕ) ω).2) -
                            sign c * price c (baseline c ω)| ≤
                        εreport c +
                          LJ c *
                            (referenceRetention c +
                              LR c *
                                MindFormal.DescribedChoice.errorSize (d0 (slot c)) (b (slot c)) (residual (slot c))
                                  (inputBill (slot c)) (L (slot c)) (H (slot c))) :=
  @MindFormal.DescribedChoice.inverse_report_native Ω inst N n T Λ J inst_1 inst_2 inst_3 E M endTime hend H
    cap hcap0 hcap hstep R A hA ε hε d0 b L residual inputBill room range hrange hd0 hb hL hresidual
    hinputBill hinitial hcarry m hm hbudget hlocal hgeometry G hV hloading hroom LO hLO hread lower upper
    hlower hwindow hupper hpause word houtput hbefore hqual horder K slot read price baseline decode εreport
    referenceRetention LR LJ hLR hLJ href hreadLocal hquantize hmap separate hgap F Q I hmono hregion
    hequalize sign hsign hnonnegative

/-- 16.19; ORDER L47b. Unchanged complete response calibration gives exact agreement of direct and repeated-
query response laws from the same joint entering-clock and state-continuation law. The observation
discards pre-clock trajectories; no native-answer law is a premise. Strict monotonicity gives both
noiseless signed order equivalences. On the certified finite catalogue, a mean outside the complete
expanded band agrees with every returned cash equivalent, with the same joint failure bill and the proper
loss-port orientation. Every experiment is the original admitted StateExperiment on its own state-
dependent loading. The full assembled drift, vector banks, gain and D4 attention remain; no actual
enclosure, native act, report, conditional chance or derived score certificate is supplied. R is verified
reference data (E); all other named non-proof data and type/instance binders are P, and every named h*
condition below is E. The detail page L47.md gives the primitive conditions and derivation. No U step is
supplied. Named P binders: Ω, Ω',
inst,
inst_1, N, n, T, Λ, J,
inst_2,
inst_3,
inst_4, E, M, endTime, H,
cap, A, ε, d0, b, L, residual, inputBill, room, range, m, G, LO, C, port, cell, amount, F, Q, e, χ, B,
εinstrument, decode, lo, hi, grid, tolerance, represented, point, sign, root, slope, mean, seeking, Ilo,
Ihi, meanSlot, meanMagnitude, loss, E', directCell, directIndex. Named E binders: R, hend, hcap0, hcap,
hstep, hA, hε, hrange, hd0, hb, hL, hresidual, hinputBill, hinitial, hcarry, hm, hbudget, hlocal,
hgeometry, hV, hloading, hroom, hLO, hread, hχ, hports, hcontrast, hband, hdeadline, hoffmenu, heligible,
hB, hBprob, hleft, hright, hsound, htotal, hsign, hdirection, hpoint, hpointData, hamount, hmeanCell,
hmeanAmount, hmeanSign, hconvention, hgrid, hclear, hbracket, hreads, hlaw. The global seeking/aversion direction premise makes this an entry-only sufficient corner; L55 supplies localization and local agreement without it. -/
@[clause "16.19"]
theorem result_16_19_agreement_L47b
    {Ω : Type u_1} {Ω' : Type u_2} [inst : MeasurableSpace Ω]
    [inst_1 : MeasurableSpace Ω'] {N n : ℕ} {T : Type u_3} {Λ : Type u_4} {J : Type u_5} [inst_2 : Fintype T]
    [inst_3 : Fintype Λ] [inst_4 : Fintype J] (E : MindFormal.StateExperiment Ω N n T Λ J) (M : ℕ) (endTime : NNReal)
    (hend : endTime ≤ E.horizon) (H : Fin M → NNReal) (cap : ℕ → NNReal) (hcap0 : cap 0 = 0)
    (hcap : ∀ (k : Fin M), cap (↑k : ℕ) + H k ≤ endTime) (hstep : ∀ (k : Fin M), cap (↑k : ℕ) + H k ≤ cap ((↑k : ℕ) + 1))
    (R : (k : Fin M) → Ω → MindFormal.FrozenReference E.mind.drift (H k)) (A : Fin M → Set Ω)
    (hA : ∀ (k : Fin M), MeasurableSet (A k)) (ε : Fin M → ℝ) (hε : ∀ (k : Fin M), 1 - ε k ≤ E.ground.μ.real (A k))
    (d0 b L residual inputBill room : Fin M → ℝ) (range : Fin M → NNReal) (hrange : ∀ (k : Fin M), 0 < range k)
    (hd0 : ∀ (k : Fin M), 0 ≤ d0 k) (hb : ∀ (k : Fin M), 0 < b k) (hL : ∀ (k : Fin M), 0 ≤ L k)
    (hresidual : ∀ (k : Fin M), 0 ≤ residual k) (hinputBill : ∀ (k : Fin M), 0 ≤ inputBill k)
    (hinitial :
      ∀ (h : 0 < M),
        ∀ ω ∈ A ⟨0, h⟩,
          ‖((E.supportHistory ω).state : (a : ℝ) → MindFormal.MindState (Fin N) n T Λ) 0 -
                (↑(R ⟨0, h⟩ ω).start : MindFormal.MindState (Fin N) n T Λ)‖ ≤
            d0 ⟨0, h⟩)
    (hcarry :
      ∀ (k : Fin M) (hk : (↑k : ℕ) + 1 < M),
        ∀ ω ∈ A ⟨(↑k : ℕ) + 1, hk⟩,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            (↑(MindFormal.DescribedChoice.queryCutValue E ((↑k : ℕ) + 1) ω) : ℝ) =
                (↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : ℝ) + (↑t : ℝ) →
              ∀ (x : MindFormal.PhysicalState N n T Λ),
                ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                        ((R k ω).path :
                            (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                          t‖ ≤
                    MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) →
                  ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                        (↑(R ⟨(↑k : ℕ) + 1, hk⟩ ω).start : MindFormal.MindState (Fin N) n T Λ)‖ ≤
                    d0 ⟨(↑k : ℕ) + 1, hk⟩)
    (m : Fin M → Ω → ℝ → ℝ)
    (hm : ∀ (k : Fin M), ∀ ω ∈ A k, IntervalIntegrable (m k ω) MeasureTheory.MeasureSpace.volume 0 (↑(H k) : ℝ))
    (hbudget :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            ∫ (s : ℝ) in 0..(↑t : ℝ), m k ω s ≤ residual k + inputBill k)
    (hlocal :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (hist : MindFormal.FiniteActionHistory (Fin N)),
            MindFormal.ChronologicalHistory hist →
              ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) (x : MindFormal.PhysicalState N n T Λ),
                ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                        ((R k ω).path :
                            (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                          t‖ ≤
                    room k →
                  ∀ (q : Fin N → ℝ),
                    (∀ (i : Fin N), q i ∈ ({0, 1} : Set ℝ)) →
                      ‖MindFormal.assembledDrift E.mind.drift
                              (MindFormal.strictPastInput E.world.world
                                ((↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : ℝ) + (↑t : ℝ)) hist ω)
                              q (↑x : MindFormal.MindState (Fin N) n T Λ) -
                            MindFormal.frozenForcing E.mind.drift (NNReal.coe_nonneg (H k)) (R k ω).input (R k ω).mode
                              (R k ω).path (↑t : ℝ)‖ ≤
                        L k *
                            ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                                ((R k ω).path :
                                    (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) →
                                      MindFormal.MindState (Fin N) n T Λ)
                                  t‖ +
                          m k ω (↑t : ℝ))
    (hgeometry :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            room k +
                  ‖((R k ω).path :
                          (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                        t -
                      (↑(R k ω).start : MindFormal.MindState (Fin N) n T Λ)‖ +
                d0 k <
              (↑(range k) : ℝ))
    (G : Fin M → MindFormal.DescribedChoice.innovationIndex N n T → ℝ)
    (hV : ∀ (k : Fin M) (i : MindFormal.DescribedChoice.innovationIndex N n T), 0 < G k i)
    (hloading :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (s0 : MindFormal.PhysicalState N n T Λ),
            ‖(↑s0 : MindFormal.MindState (Fin N) n T Λ) - (↑(R k ω).start : MindFormal.MindState (Fin N) n T Λ)‖ ≤ d0 k →
              ∀ (x : NNReal → MindFormal.PhysicalState N n T Λ) (hist : NNReal → MindFormal.FiniteActionHistory (Fin N)),
                (∀ (s : NNReal), MindFormal.ChronologicalHistory (hist s)) →
                  ∀ (q : NNReal → Fin N → ℝ),
                    (∀ (s : NNReal) (i : Fin N), q s i ∈ ({0, 1} : Set ℝ)) →
                      ∀ (i : MindFormal.DescribedChoice.innovationIndex N n T),
                        ∫⁻ (s : NNReal) in Set.Ioc 0 E.horizon,
                            if
                                (↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : WithTop NNReal) <
                                    (↑s : WithTop NNReal) ∧
                                  (↑s : WithTop NNReal) ≤
                                      (↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : WithTop NNReal) +
                                        (↑(H k) : WithTop NNReal) ∧
                                    ‖(↑(x s) : MindFormal.MindState (Fin N) n T Λ) -
                                          (↑s0 : MindFormal.MindState (Fin N) n T Λ)‖ ≤
                                      (↑(range k) : ℝ) then
                              ∑ j : J,
                                ‖E.mind.amplitude
                                      ((↑(x s) : MindFormal.MindState (Fin N) n T Λ),
                                        MindFormal.strictPastInput E.world.world (↑s : ℝ) (hist s) ω, q s)
                                      (MindFormal.DescribedChoice.innovationRow i) j‖ₑ ^
                                  2
                            else 0 ∂MathFin.ItoIntegralL2.timeMeasure ≤
                          ENNReal.ofReal (G k i))
    (hroom :
      ∀ (k : Fin M), MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) < room k)
    (LO : Fin M → ℝ) (hLO : ∀ (k : Fin M), 0 ≤ LO k)
    (hread :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) (x : MindFormal.PhysicalState N n T Λ),
            ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                    ((R k ω).path :
                        (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                      t‖ ≤
                room k →
              ∀ (i : Fin N),
                |(E.mind.reads.scores Bool.false : (a : MindFormal.PhysicalState N n T Λ) → Fin N → ℝ) x i -
                      MindFormal.DescribedChoice.referenceScore E (R k ω) t i| ≤
                  LO k *
                    ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                        ((R k ω).path :
                            (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                          t‖)
    {C : Type u_6} (port : Fin M → Fin 2 ↪ Fin N) (cell : Fin M → C) (amount : Fin M → Ω → ℝ) (F : C → Ω → ℝ → ℝ)
    (Q : C → Ω → ℝ) (e : C → ℝ) (χ : Fin M → Ω → ℝ) (hχ : ∀ (k : Fin M) (ω : Ω), 0 < χ k ω)
    (hports : ∀ (k : Fin M) (i : Fin 2), E.mind.reads.outputs ((port k : (a : Fin 2) → Fin N) i) = Bool.true)
    (hcontrast :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            MindFormal.DescribedChoice.referenceScore E (R k ω) t ((port k : (a : Fin 2) → Fin N) 0) -
                MindFormal.DescribedChoice.referenceScore E (R k ω) t ((port k : (a : Fin 2) → Fin N) 1) =
              χ k ω * (Q (cell k) ω - F (cell k) ω (amount k ω)))
    (hband :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          2 * (LO k * MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k)) ≤
            χ k ω * e (cell k))
    (hdeadline :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          E.mind.reads.actionBar ≤
            Max.max
                (MindFormal.DescribedChoice.referenceScore E (R k ω) ⟨(↑(H k) : ℝ), ⟨NNReal.coe_nonneg (H k), le_rfl⟩⟩
                  ((port k : (a : Fin 2) → Fin N) 0))
                (MindFormal.DescribedChoice.referenceScore E (R k ω) ⟨(↑(H k) : ℝ), ⟨NNReal.coe_nonneg (H k), le_rfl⟩⟩
                  ((port k : (a : Fin 2) → Fin N) 1)) -
              LO k * MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k))
    (hoffmenu :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) (i : Fin N),
            i ≠ (port k : (a : Fin 2) → Fin N) 0 →
              i ≠ (port k : (a : Fin 2) → Fin N) 1 →
                E.mind.reads.outputs i = Bool.true →
                  MindFormal.DescribedChoice.referenceScore E (R k ω) t i +
                      LO k * MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) <
                    E.mind.reads.actionBar)
    (heligible : ∀ (k : Fin M), MindFormal.DescribedChoice.queryPause E (↑k : ℕ) ≤ (↑(H k) : ℝ)) (B : Set Ω)
    (hB : MeasurableSet B) (εinstrument : ℝ) (hBprob : 1 - εinstrument ≤ E.ground.μ.real B)
    (decode : C → Ω → (Fin M → Fin N ⊕ Unit) → Option ℝ) (lo hi : C → Ω → ℝ) (grid tolerance : C → ℝ)
    (represented : C → Ω → Set ℝ) (point : C → Bool)
    (hleft :
      ∀ (k : Fin M) (ω : Ω),
        point (cell k) = Bool.false → amount k ω < lo (cell k) ω → F (cell k) ω (amount k ω) < Q (cell k) ω - e (cell k))
    (hright :
      ∀ (k : Fin M) (ω : Ω),
        point (cell k) = Bool.false → hi (cell k) ω < amount k ω → Q (cell k) ω + e (cell k) < F (cell k) ω (amount k ω))
    (hsound :
      ∀ ω ∈ B,
        ∀ (word : Fin M → Fin N ⊕ Unit) (c : C) (r : ℝ),
          decode c ω word = Option.some r →
            ∃ (a : Fin M) (b : Fin M),
              cell a = c ∧
                cell b = c ∧
                  amount a ω ≤ amount b ω ∧
                    (word a = Sum.inl ((port a : (a : Fin 2) → Fin N) 0)) ≠
                        (word b = Sum.inl ((port b : (a : Fin 2) → Fin N) 0)) ∧
                      amount b ω - amount a ω + tolerance c ≤ grid c ∧
                        r ∈ Set.Icc (amount a ω - tolerance c) (amount b ω + tolerance c) ∧ r ∈ represented c ω)
    (htotal :
      ∀ ω ∈ B,
        ∀ (word : Fin M → Fin N ⊕ Unit) (c : C),
          (∃ (a : Fin M) (b : Fin M),
              cell a = c ∧
                cell b = c ∧
                  amount a ω ≤ amount b ω ∧
                    word a = Sum.inl ((port a : (a : Fin 2) → Fin N) 0) ∧
                      word b = Sum.inl ((port b : (a : Fin 2) → Fin N) 1)) →
            ∃ (r : ℝ), decode c ω word = Option.some r)
    (sign : C → ℝ) (hsign : ∀ (c : C), |sign c| = 1) (root slope mean : C → Ω → ℝ) (seeking : C → Bool)
    (hdirection :
      ∀ (c : C) (ω : Ω),
        ∀ r ∈ Set.Icc (lo c ω - grid c) (hi c ω + grid c) ∩ represented c ω,
          (seeking c = Bool.true → mean c ω < sign c * r) ∧ (seeking c = Bool.false → sign c * r < mean c ω))
    (Ilo Ihi : C → Ω → ℝ)
    (hpoint :
      ∀ (c : C) (ω : Ω), point c = Bool.true → lo c ω = root c ω - e c / slope c ω ∧ hi c ω = root c ω + e c / slope c ω)
    (hpointData :
      ∀ (c : C) (ω : Ω),
        point c = Bool.true →
          root c ω ∈ Set.Icc (Ilo c ω) (Ihi c ω) ∧
            F c ω (root c ω) = Q c ω ∧
              0 < slope c ω ∧
                0 ≤ e c ∧
                  ContinuousOn (F c ω) (Set.Icc (Ilo c ω) (Ihi c ω)) ∧
                    DifferentiableOn ℝ (F c ω) (Set.Ioo (Ilo c ω) (Ihi c ω)) ∧
                      ∀ x ∈ Set.Ioo (Ilo c ω) (Ihi c ω), slope c ω ≤ deriv (F c ω) x)
    (hamount : ∀ (k : Fin M) (ω : Ω), point (cell k) = Bool.true → amount k ω ∈ Set.Icc (Ilo (cell k) ω) (Ihi (cell k) ω))
    (meanSlot : C → Fin M) (meanMagnitude : C → Ω → ℝ) (hmeanCell : ∀ (c : C), cell (meanSlot c) = c)
    (hmeanAmount : ∀ (c : C) (ω : Ω), amount (meanSlot c) ω = meanMagnitude c ω)
    (hmeanSign : ∀ (c : C) (ω : Ω), mean c ω = sign c * meanMagnitude c ω) (loss : C → Bool)
    (hconvention : ∀ (c : C), sign c = if loss c = Bool.true then -1 else 1) (hgrid : ∀ (c : C), 0 ≤ grid c)
    (hclear : ∀ (c : C), ∀ ω ∈ B, meanMagnitude c ω < lo c ω - grid c ∨ hi c ω + grid c < meanMagnitude c ω)
    (hbracket :
      ∀ (c : C),
        ∀ ω ∈ B,
          ∃ (a : Fin M) (b : Fin M),
            cell a = c ∧
              cell b = c ∧ amount a ω ≤ amount b ω ∧ F c ω (amount a ω) < Q c ω - e c ∧ Q c ω + e c < F c ω (amount b ω))
    (E' : MindFormal.StateExperiment Ω' N n T Λ J) (directCell : C) (directIndex : ℕ)
    (hreads : E'.mind.reads = E.mind.reads)
    (hlaw :
      MeasureTheory.Measure.map (MindFormal.DescribedChoice.queryObservation E endTime (↑(meanSlot directCell) : ℕ))
          E.ground.μ =
        MeasureTheory.Measure.map (MindFormal.DescribedChoice.queryObservation E' endTime directIndex) E'.ground.μ) :
    MeasureTheory.Measure.map (E.supportRecord endTime Bool.false (↑(meanSlot directCell) : ℕ)) E.ground.μ =
        MeasureTheory.Measure.map (E'.supportRecord endTime Bool.false directIndex) E'.ground.μ ∧
      (∀ (c : C) (ω : Ω) (I : Set ℝ) (r : ℝ),
          StrictMonoOn (F c ω) I →
            r ∈ I →
              meanMagnitude c ω ∈ I →
                F c ω r = Q c ω →
                  (0 < sign c * (Q c ω - F c ω (meanMagnitude c ω)) ↔ mean c ω < sign c * r) ∧
                    (sign c * (Q c ω - F c ω (meanMagnitude c ω)) < 0 ↔ sign c * r < mean c ω)) ∧
        ∃ (good : Set Ω),
          MeasurableSet good ∧
            1 - Min.min 1 (∑ k : Fin M, Min.min 1 (ε k + MindFormal.DescribedChoice.excursionBill (b k) (G k) (H k))) -
                  εinstrument ≤
                E.ground.μ.real good ∧
              ∀ ω ∈ good,
                ∀ (c : C),
                  ∃ (r : ℝ),
                    (decode c ω fun (k : Fin M) => (E.supportRecord endTime Bool.false (↑k : ℕ) ω).2) = Option.some r ∧
                      (mean c ω < sign c * r ↔
                        (E.supportRecord endTime Bool.false (↑(meanSlot c) : ℕ) ω).2 =
                          Sum.inl ((port (meanSlot c) : (a : Fin 2) → Fin N) (if loss c = Bool.true then 1 else 0))) :=
  @MindFormal.DescribedChoice.cash_agreement_native Ω Ω' inst inst_1 N n T Λ J inst_2 inst_3 inst_4 E M
    endTime hend H cap hcap0 hcap hstep R A hA ε hε d0 b L residual inputBill room range hrange hd0 hb hL
    hresidual hinputBill hinitial hcarry m hm hbudget hlocal hgeometry G hV hloading hroom LO hLO hread C port
    cell amount F Q e χ hχ hports hcontrast hband hdeadline hoffmenu heligible B hB εinstrument hBprob decode
    lo hi grid tolerance represented point hleft hright hsound htotal sign hsign root slope mean seeking
    hdirection Ilo Ihi hpoint hpointData hamount meanSlot meanMagnitude hmeanCell hmeanAmount hmeanSign loss
    hconvention hgrid hclear hbracket E' directCell directIndex hreads hlaw

end
end MindFormal

namespace MindFormal
noncomputable section
/-- 16.19: FF1.4's complete finite sequential price localization and point/interval error require no
seeking/aversion direction. Thin or mean-crossing brackets retain their price interval.
P: Ω,
inst, N, n, T, Λ, J, inst_1, inst_2, inst_3, E, M, endTime, H, cap, R, A, ε, d0, b, L, residual,
inputBill, room, range, m, G, LO, C, port, cell, amount, F, Q, e, χ, B, εinstrument, decode, lo,
hi, grid, tolerance, represented, point, sign, root, slope, Ilo, Ihi.
E: hend, hcap0, hcap,
hstep, hA, hε, hrange, hd0, hb, hL, hresidual, hinputBill, hinitial, hcarry, hm, hbudget,
hlocal, hgeometry, hV, hloading, hroom, hLO, hread, hχ, hports, hcontrast, hband, hdeadline,
hoffmenu, heligible, hB, hBprob, hleft, hright, hsound, htotal, hsign, hpoint, hpointData,
hamount.
All implicit type/measure/finiteness instances are P. Inner local read moduli,
reference envelope/margin, template-tail comparison and preparation-law identification
conditions are E; their queried observables, windows, labels and laws are P. No U. -/
@[clause "16.19" 4]
theorem result_16_19_price_localization_L55
    {Ω : Type u_1} [inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
    {Λ : Type u_3} {J : Type u_4} [inst_1 : Fintype T] [inst_2 : Fintype Λ] [inst_3 : Fintype J]
    (E : MindFormal.StateExperiment Ω N n T Λ J) (M : ℕ) (endTime : NNReal) (hend : endTime ≤ E.horizon)
    (H : Fin M → NNReal) (cap : ℕ → NNReal) (hcap0 : cap 0 = 0) (hcap : ∀ (k : Fin M), cap (↑k : ℕ) + H k ≤ endTime)
    (hstep : ∀ (k : Fin M), cap (↑k : ℕ) + H k ≤ cap ((↑k : ℕ) + 1))
    (R : (k : Fin M) → Ω → MindFormal.FrozenReference E.mind.drift (H k)) (A : Fin M → Set Ω)
    (hA : ∀ (k : Fin M), MeasurableSet (A k)) (ε : Fin M → ℝ) (hε : ∀ (k : Fin M), 1 - ε k ≤ E.ground.μ.real (A k))
    (d0 b L residual inputBill room : Fin M → ℝ) (range : Fin M → NNReal) (hrange : ∀ (k : Fin M), 0 < range k)
    (hd0 : ∀ (k : Fin M), 0 ≤ d0 k) (hb : ∀ (k : Fin M), 0 < b k) (hL : ∀ (k : Fin M), 0 ≤ L k)
    (hresidual : ∀ (k : Fin M), 0 ≤ residual k) (hinputBill : ∀ (k : Fin M), 0 ≤ inputBill k)
    (hinitial :
      ∀ (h : 0 < M),
        ∀ ω ∈ A ⟨0, h⟩,
          ‖((E.supportHistory ω).state : (a : ℝ) → MindFormal.MindState (Fin N) n T Λ) 0 -
                (↑(R ⟨0, h⟩ ω).start : MindFormal.MindState (Fin N) n T Λ)‖ ≤
            d0 ⟨0, h⟩)
    (hcarry :
      ∀ (k : Fin M) (hk : (↑k : ℕ) + 1 < M),
        ∀ ω ∈ A ⟨(↑k : ℕ) + 1, hk⟩,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            (↑(MindFormal.DescribedChoice.queryCutValue E ((↑k : ℕ) + 1) ω) : ℝ) =
                (↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : ℝ) + (↑t : ℝ) →
              ∀ (x : MindFormal.PhysicalState N n T Λ),
                ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                        ((R k ω).path :
                            (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                          t‖ ≤
                    MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) →
                  ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                        (↑(R ⟨(↑k : ℕ) + 1, hk⟩ ω).start : MindFormal.MindState (Fin N) n T Λ)‖ ≤
                    d0 ⟨(↑k : ℕ) + 1, hk⟩)
    (m : Fin M → Ω → ℝ → ℝ)
    (hm : ∀ (k : Fin M), ∀ ω ∈ A k, IntervalIntegrable (m k ω) MeasureTheory.MeasureSpace.volume 0 (↑(H k) : ℝ))
    (hbudget :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            ∫ (s : ℝ) in 0..(↑t : ℝ), m k ω s ≤ residual k + inputBill k)
    (hlocal :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (hist : MindFormal.FiniteActionHistory (Fin N)),
            MindFormal.ChronologicalHistory hist →
              ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) (x : MindFormal.PhysicalState N n T Λ),
                ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                        ((R k ω).path :
                            (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                          t‖ ≤
                    room k →
                  ∀ (q : Fin N → ℝ),
                    (∀ (i : Fin N), q i ∈ ({0, 1} : Set ℝ)) →
                      ‖MindFormal.assembledDrift E.mind.drift
                              (MindFormal.strictPastInput E.world.world
                                ((↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : ℝ) + (↑t : ℝ)) hist ω)
                              q (↑x : MindFormal.MindState (Fin N) n T Λ) -
                            MindFormal.frozenForcing E.mind.drift (NNReal.coe_nonneg (H k)) (R k ω).input (R k ω).mode
                              (R k ω).path (↑t : ℝ)‖ ≤
                        L k *
                            ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                                ((R k ω).path :
                                    (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) →
                                      MindFormal.MindState (Fin N) n T Λ)
                                  t‖ +
                          m k ω (↑t : ℝ))
    (hgeometry :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            room k +
                  ‖((R k ω).path :
                          (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                        t -
                      (↑(R k ω).start : MindFormal.MindState (Fin N) n T Λ)‖ +
                d0 k <
              (↑(range k) : ℝ))
    (G : Fin M → MindFormal.DescribedChoice.innovationIndex N n T → ℝ)
    (hV : ∀ (k : Fin M) (i : MindFormal.DescribedChoice.innovationIndex N n T), 0 < G k i)
    (hloading :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (s0 : MindFormal.PhysicalState N n T Λ),
            ‖(↑s0 : MindFormal.MindState (Fin N) n T Λ) - (↑(R k ω).start : MindFormal.MindState (Fin N) n T Λ)‖ ≤ d0 k →
              ∀ (x : NNReal → MindFormal.PhysicalState N n T Λ) (hist : NNReal → MindFormal.FiniteActionHistory (Fin N)),
                (∀ (s : NNReal), MindFormal.ChronologicalHistory (hist s)) →
                  ∀ (q : NNReal → Fin N → ℝ),
                    (∀ (s : NNReal) (i : Fin N), q s i ∈ ({0, 1} : Set ℝ)) →
                      ∀ (i : MindFormal.DescribedChoice.innovationIndex N n T),
                        ∫⁻ (s : NNReal) in Set.Ioc 0 E.horizon,
                            if
                                (↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : WithTop NNReal) <
                                    (↑s : WithTop NNReal) ∧
                                  (↑s : WithTop NNReal) ≤
                                      (↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : WithTop NNReal) +
                                        (↑(H k) : WithTop NNReal) ∧
                                    ‖(↑(x s) : MindFormal.MindState (Fin N) n T Λ) -
                                          (↑s0 : MindFormal.MindState (Fin N) n T Λ)‖ ≤
                                      (↑(range k) : ℝ) then
                              ∑ j : J,
                                ‖E.mind.amplitude
                                      ((↑(x s) : MindFormal.MindState (Fin N) n T Λ),
                                        MindFormal.strictPastInput E.world.world (↑s : ℝ) (hist s) ω, q s)
                                      (MindFormal.DescribedChoice.innovationRow i) j‖ₑ ^
                                  2
                            else 0 ∂MathFin.ItoIntegralL2.timeMeasure ≤
                          ENNReal.ofReal (G k i))
    (hroom :
      ∀ (k : Fin M), MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) < room k)
    (LO : Fin M → ℝ) (hLO : ∀ (k : Fin M), 0 ≤ LO k)
    (hread :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) (x : MindFormal.PhysicalState N n T Λ),
            ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                    ((R k ω).path :
                        (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                      t‖ ≤
                room k →
              ∀ (i : Fin N),
                |(E.mind.reads.scores Bool.false : (a : MindFormal.PhysicalState N n T Λ) → Fin N → ℝ) x i -
                      MindFormal.DescribedChoice.referenceScore E (R k ω) t i| ≤
                  LO k *
                    ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                        ((R k ω).path :
                            (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                          t‖)
    {C : Type u_5} (port : Fin M → Fin 2 ↪ Fin N) (cell : Fin M → C) (amount : Fin M → Ω → ℝ) (F : C → Ω → ℝ → ℝ)
    (Q : C → Ω → ℝ) (e : C → ℝ) (χ : Fin M → Ω → ℝ) (hχ : ∀ (k : Fin M) (ω : Ω), 0 < χ k ω)
    (hports : ∀ (k : Fin M) (i : Fin 2), E.mind.reads.outputs ((port k : (a : Fin 2) → Fin N) i) = Bool.true)
    (hcontrast :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            MindFormal.DescribedChoice.referenceScore E (R k ω) t ((port k : (a : Fin 2) → Fin N) 0) -
                MindFormal.DescribedChoice.referenceScore E (R k ω) t ((port k : (a : Fin 2) → Fin N) 1) =
              χ k ω * (Q (cell k) ω - F (cell k) ω (amount k ω)))
    (hband :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          2 * (LO k * MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k)) ≤
            χ k ω * e (cell k))
    (hdeadline :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          E.mind.reads.actionBar ≤
            Max.max
                (MindFormal.DescribedChoice.referenceScore E (R k ω) ⟨(↑(H k) : ℝ), ⟨NNReal.coe_nonneg (H k), le_rfl⟩⟩
                  ((port k : (a : Fin 2) → Fin N) 0))
                (MindFormal.DescribedChoice.referenceScore E (R k ω) ⟨(↑(H k) : ℝ), ⟨NNReal.coe_nonneg (H k), le_rfl⟩⟩
                  ((port k : (a : Fin 2) → Fin N) 1)) -
              LO k * MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k))
    (hoffmenu :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) (i : Fin N),
            i ≠ (port k : (a : Fin 2) → Fin N) 0 →
              i ≠ (port k : (a : Fin 2) → Fin N) 1 →
                E.mind.reads.outputs i = Bool.true →
                  MindFormal.DescribedChoice.referenceScore E (R k ω) t i +
                      LO k * MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) <
                    E.mind.reads.actionBar)
    (heligible : ∀ (k : Fin M), MindFormal.DescribedChoice.queryPause E (↑k : ℕ) ≤ (↑(H k) : ℝ)) (B : Set Ω)
    (hB : MeasurableSet B) (εinstrument : ℝ) (hBprob : 1 - εinstrument ≤ E.ground.μ.real B)
    (decode : C → Ω → (Fin M → Fin N ⊕ Unit) → Option ℝ) (lo hi : C → Ω → ℝ) (grid tolerance : C → ℝ)
    (represented : C → Ω → Set ℝ) (point : C → Bool)
    (hleft :
      ∀ (k : Fin M) (ω : Ω),
        point (cell k) = Bool.false → amount k ω < lo (cell k) ω → F (cell k) ω (amount k ω) < Q (cell k) ω - e (cell k))
    (hright :
      ∀ (k : Fin M) (ω : Ω),
        point (cell k) = Bool.false → hi (cell k) ω < amount k ω → Q (cell k) ω + e (cell k) < F (cell k) ω (amount k ω))
    (hsound :
      ∀ ω ∈ B,
        ∀ (word : Fin M → Fin N ⊕ Unit) (c : C) (r : ℝ),
          decode c ω word = Option.some r →
            ∃ (a : Fin M) (b : Fin M),
              cell a = c ∧
                cell b = c ∧
                  amount a ω ≤ amount b ω ∧
                    (word a = Sum.inl ((port a : (a : Fin 2) → Fin N) 0)) ≠
                        (word b = Sum.inl ((port b : (a : Fin 2) → Fin N) 0)) ∧
                      amount b ω - amount a ω + tolerance c ≤ grid c ∧
                        r ∈ Set.Icc (amount a ω - tolerance c) (amount b ω + tolerance c) ∧ r ∈ represented c ω)
    (htotal :
      ∀ ω ∈ B,
        ∀ (word : Fin M → Fin N ⊕ Unit) (c : C),
          (∃ (a : Fin M) (b : Fin M),
              cell a = c ∧
                cell b = c ∧
                  amount a ω ≤ amount b ω ∧
                    word a = Sum.inl ((port a : (a : Fin 2) → Fin N) 0) ∧
                      word b = Sum.inl ((port b : (a : Fin 2) → Fin N) 1)) →
            ∃ (r : ℝ), decode c ω word = Option.some r)
    (sign : C → ℝ) (hsign : ∀ (c : C), |sign c| = 1) (root slope : C → Ω → ℝ)
    (Ilo Ihi : C → Ω → ℝ)
    (hpoint :
      ∀ (c : C) (ω : Ω), point c = Bool.true → lo c ω = root c ω - e c / slope c ω ∧ hi c ω = root c ω + e c / slope c ω)
    (hpointData :
      ∀ (c : C) (ω : Ω),
        point c = Bool.true →
          root c ω ∈ Set.Icc (Ilo c ω) (Ihi c ω) ∧
            F c ω (root c ω) = Q c ω ∧
              0 < slope c ω ∧
                0 ≤ e c ∧
                  ContinuousOn (F c ω) (Set.Icc (Ilo c ω) (Ihi c ω)) ∧
                    DifferentiableOn ℝ (F c ω) (Set.Ioo (Ilo c ω) (Ihi c ω)) ∧
                      ∀ x ∈ Set.Ioo (Ilo c ω) (Ihi c ω), slope c ω ≤ deriv (F c ω) x)
    (hamount :
      ∀ (k : Fin M) (ω : Ω), point (cell k) = Bool.true → amount k ω ∈ Set.Icc (Ilo (cell k) ω) (Ihi (cell k) ω)) :
    ∃ (good : Set Ω),
      MeasurableSet good ∧
        good ⊆ B ∧
          1 - Min.min 1 (∑ k : Fin M, Min.min 1 (ε k + MindFormal.DescribedChoice.excursionBill (b k) (G k) (H k))) -
                εinstrument ≤
              E.ground.μ.real good ∧
            ∀ ω ∈ good,
              (∀ (k : Fin M),
                  (∃ (t : ℝ) (j : Fin 2),
                      E.supportRecord endTime Bool.false (↑k : ℕ) ω = (t, Sum.inl ((port k : (a : Fin 2) → Fin N) j))) ∧
                    (F (cell k) ω (amount k ω) < Q (cell k) ω - e (cell k) →
                        (E.supportRecord endTime Bool.false (↑k : ℕ) ω).2 = Sum.inl ((port k : (a : Fin 2) → Fin N) 0)) ∧
                      (Q (cell k) ω + e (cell k) < F (cell k) ω (amount k ω) →
                        (E.supportRecord endTime Bool.false (↑k : ℕ) ω).2 = Sum.inl ((port k : (a : Fin 2) → Fin N) 1))) ∧
                (∀ (c : C) (r : ℝ),
                    (decode c ω fun (k : Fin M) => (E.supportRecord endTime Bool.false (↑k : ℕ) ω).2) = Option.some r →
                      r ∈ Set.Icc (lo c ω - grid c) (hi c ω + grid c) ∩ represented c ω ∧
                        (point c = Bool.true → |sign c * r - sign c * root c ω| ≤ e c / slope c ω + grid c)) ∧
                  ∀ (c : C),
                    (∃ (a : Fin M) (b : Fin M),
                        cell a = c ∧
                          cell b = c ∧
                            amount a ω ≤ amount b ω ∧
                              F c ω (amount a ω) < Q c ω - e c ∧ Q c ω + e c < F c ω (amount b ω)) →
                      ∃ (r : ℝ),
                        (decode c ω fun (k : Fin M) => (E.supportRecord endTime Bool.false (↑k : ℕ) ω).2) = Option.some r :=
  @MindFormal.DescribedChoice.cash_margins_price_native Ω inst N n T Λ J inst_1 inst_2 inst_3 E M endTime hend H cap
    hcap0 hcap hstep R A hA ε hε d0 b L residual inputBill room range hrange hd0 hb hL hresidual hinputBill
    hinitial hcarry m hm hbudget hlocal hgeometry G hV hloading hroom LO hLO hread C port cell amount F Q e χ
    hχ hports hcontrast hband hdeadline hoffmenu heligible B hB εinstrument hBprob decode lo hi grid tolerance
    represented point hleft hright hsound htotal sign hsign root slope Ilo Ihi hpoint
    hpointData hamount

end
end MindFormal

namespace MindFormal
noncomputable section
/-- 16.19: unchanged complete reads and exact joint queryObservation law give CE/direct agreement
under only each condition/preparation's locally cleared mean-side bracket. No global
seeking/aversion direction is imposed.
P: Ω, Ω', inst, inst_1, N, n, T, Λ, J, inst_2, inst_3,
inst_4, E, M, endTime, H, cap, R, A, ε, d0, b, L, residual, inputBill, room, range, m, G, LO, C,
port, cell, amount, F, Q, e, χ, B, εinstrument, decode, lo, hi, grid, tolerance, represented,
point, sign, root, slope, mean, Ilo, Ihi, meanSlot, meanMagnitude, loss, E', directCell,
directIndex.
E: hend, hcap0, hcap, hstep, hA, hε, hrange, hd0, hb, hL, hresidual, hinputBill,
hinitial, hcarry, hm, hbudget, hlocal, hgeometry, hV, hloading, hroom, hLO, hread, hχ, hports,
hcontrast, hband, hdeadline, hoffmenu, heligible, hB, hBprob, hleft, hright, hsound, htotal,
hsign, hpoint, hpointData, hamount, hmeanCell, hmeanAmount, hmeanSign, hconvention, hgrid,
hclear, hbracket, hreads, hlaw.
All implicit type/measure/finiteness instances are P. Inner
local read moduli, reference envelope/margin, template-tail comparison and preparation-law
identification conditions are E; their queried observables, windows, labels and laws are P. No
U. -/
@[clause "16.19" 8]
theorem result_16_19_local_mean_agreement_L55
    {Ω : Type u_1} {Ω' : Type u_2} [inst : MeasurableSpace Ω]
    [inst_1 : MeasurableSpace Ω'] {N n : ℕ} {T : Type u_3} {Λ : Type u_4} {J : Type u_5} [inst_2 : Fintype T]
    [inst_3 : Fintype Λ] [inst_4 : Fintype J] (E : MindFormal.StateExperiment Ω N n T Λ J) (M : ℕ) (endTime : NNReal)
    (hend : endTime ≤ E.horizon) (H : Fin M → NNReal) (cap : ℕ → NNReal) (hcap0 : cap 0 = 0)
    (hcap : ∀ (k : Fin M), cap (↑k : ℕ) + H k ≤ endTime) (hstep : ∀ (k : Fin M), cap (↑k : ℕ) + H k ≤ cap ((↑k : ℕ) + 1))
    (R : (k : Fin M) → Ω → MindFormal.FrozenReference E.mind.drift (H k)) (A : Fin M → Set Ω)
    (hA : ∀ (k : Fin M), MeasurableSet (A k)) (ε : Fin M → ℝ) (hε : ∀ (k : Fin M), 1 - ε k ≤ E.ground.μ.real (A k))
    (d0 b L residual inputBill room : Fin M → ℝ) (range : Fin M → NNReal) (hrange : ∀ (k : Fin M), 0 < range k)
    (hd0 : ∀ (k : Fin M), 0 ≤ d0 k) (hb : ∀ (k : Fin M), 0 < b k) (hL : ∀ (k : Fin M), 0 ≤ L k)
    (hresidual : ∀ (k : Fin M), 0 ≤ residual k) (hinputBill : ∀ (k : Fin M), 0 ≤ inputBill k)
    (hinitial :
      ∀ (h : 0 < M),
        ∀ ω ∈ A ⟨0, h⟩,
          ‖((E.supportHistory ω).state : (a : ℝ) → MindFormal.MindState (Fin N) n T Λ) 0 -
                (↑(R ⟨0, h⟩ ω).start : MindFormal.MindState (Fin N) n T Λ)‖ ≤
            d0 ⟨0, h⟩)
    (hcarry :
      ∀ (k : Fin M) (hk : (↑k : ℕ) + 1 < M),
        ∀ ω ∈ A ⟨(↑k : ℕ) + 1, hk⟩,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            (↑(MindFormal.DescribedChoice.queryCutValue E ((↑k : ℕ) + 1) ω) : ℝ) =
                (↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : ℝ) + (↑t : ℝ) →
              ∀ (x : MindFormal.PhysicalState N n T Λ),
                ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                        ((R k ω).path :
                            (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                          t‖ ≤
                    MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) →
                  ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                        (↑(R ⟨(↑k : ℕ) + 1, hk⟩ ω).start : MindFormal.MindState (Fin N) n T Λ)‖ ≤
                    d0 ⟨(↑k : ℕ) + 1, hk⟩)
    (m : Fin M → Ω → ℝ → ℝ)
    (hm : ∀ (k : Fin M), ∀ ω ∈ A k, IntervalIntegrable (m k ω) MeasureTheory.MeasureSpace.volume 0 (↑(H k) : ℝ))
    (hbudget :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            ∫ (s : ℝ) in 0..(↑t : ℝ), m k ω s ≤ residual k + inputBill k)
    (hlocal :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (hist : MindFormal.FiniteActionHistory (Fin N)),
            MindFormal.ChronologicalHistory hist →
              ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) (x : MindFormal.PhysicalState N n T Λ),
                ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                        ((R k ω).path :
                            (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                          t‖ ≤
                    room k →
                  ∀ (q : Fin N → ℝ),
                    (∀ (i : Fin N), q i ∈ ({0, 1} : Set ℝ)) →
                      ‖MindFormal.assembledDrift E.mind.drift
                              (MindFormal.strictPastInput E.world.world
                                ((↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : ℝ) + (↑t : ℝ)) hist ω)
                              q (↑x : MindFormal.MindState (Fin N) n T Λ) -
                            MindFormal.frozenForcing E.mind.drift (NNReal.coe_nonneg (H k)) (R k ω).input (R k ω).mode
                              (R k ω).path (↑t : ℝ)‖ ≤
                        L k *
                            ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                                ((R k ω).path :
                                    (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) →
                                      MindFormal.MindState (Fin N) n T Λ)
                                  t‖ +
                          m k ω (↑t : ℝ))
    (hgeometry :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            room k +
                  ‖((R k ω).path :
                          (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                        t -
                      (↑(R k ω).start : MindFormal.MindState (Fin N) n T Λ)‖ +
                d0 k <
              (↑(range k) : ℝ))
    (G : Fin M → MindFormal.DescribedChoice.innovationIndex N n T → ℝ)
    (hV : ∀ (k : Fin M) (i : MindFormal.DescribedChoice.innovationIndex N n T), 0 < G k i)
    (hloading :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (s0 : MindFormal.PhysicalState N n T Λ),
            ‖(↑s0 : MindFormal.MindState (Fin N) n T Λ) - (↑(R k ω).start : MindFormal.MindState (Fin N) n T Λ)‖ ≤ d0 k →
              ∀ (x : NNReal → MindFormal.PhysicalState N n T Λ) (hist : NNReal → MindFormal.FiniteActionHistory (Fin N)),
                (∀ (s : NNReal), MindFormal.ChronologicalHistory (hist s)) →
                  ∀ (q : NNReal → Fin N → ℝ),
                    (∀ (s : NNReal) (i : Fin N), q s i ∈ ({0, 1} : Set ℝ)) →
                      ∀ (i : MindFormal.DescribedChoice.innovationIndex N n T),
                        ∫⁻ (s : NNReal) in Set.Ioc 0 E.horizon,
                            if
                                (↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : WithTop NNReal) <
                                    (↑s : WithTop NNReal) ∧
                                  (↑s : WithTop NNReal) ≤
                                      (↑(MindFormal.DescribedChoice.queryCutValue E (↑k : ℕ) ω) : WithTop NNReal) +
                                        (↑(H k) : WithTop NNReal) ∧
                                    ‖(↑(x s) : MindFormal.MindState (Fin N) n T Λ) -
                                          (↑s0 : MindFormal.MindState (Fin N) n T Λ)‖ ≤
                                      (↑(range k) : ℝ) then
                              ∑ j : J,
                                ‖E.mind.amplitude
                                      ((↑(x s) : MindFormal.MindState (Fin N) n T Λ),
                                        MindFormal.strictPastInput E.world.world (↑s : ℝ) (hist s) ω, q s)
                                      (MindFormal.DescribedChoice.innovationRow i) j‖ₑ ^
                                  2
                            else 0 ∂MathFin.ItoIntegralL2.timeMeasure ≤
                          ENNReal.ofReal (G k i))
    (hroom :
      ∀ (k : Fin M), MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) < room k)
    (LO : Fin M → ℝ) (hLO : ∀ (k : Fin M), 0 ≤ LO k)
    (hread :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) (x : MindFormal.PhysicalState N n T Λ),
            ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                    ((R k ω).path :
                        (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                      t‖ ≤
                room k →
              ∀ (i : Fin N),
                |(E.mind.reads.scores Bool.false : (a : MindFormal.PhysicalState N n T Λ) → Fin N → ℝ) x i -
                      MindFormal.DescribedChoice.referenceScore E (R k ω) t i| ≤
                  LO k *
                    ‖(↑x : MindFormal.MindState (Fin N) n T Λ) -
                        ((R k ω).path :
                            (a : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) → MindFormal.MindState (Fin N) n T Λ)
                          t‖)
    {C : Type u_6} (port : Fin M → Fin 2 ↪ Fin N) (cell : Fin M → C) (amount : Fin M → Ω → ℝ) (F : C → Ω → ℝ → ℝ)
    (Q : C → Ω → ℝ) (e : C → ℝ) (χ : Fin M → Ω → ℝ) (hχ : ∀ (k : Fin M) (ω : Ω), 0 < χ k ω)
    (hports : ∀ (k : Fin M) (i : Fin 2), E.mind.reads.outputs ((port k : (a : Fin 2) → Fin N) i) = Bool.true)
    (hcontrast :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)),
            MindFormal.DescribedChoice.referenceScore E (R k ω) t ((port k : (a : Fin 2) → Fin N) 0) -
                MindFormal.DescribedChoice.referenceScore E (R k ω) t ((port k : (a : Fin 2) → Fin N) 1) =
              χ k ω * (Q (cell k) ω - F (cell k) ω (amount k ω)))
    (hband :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          2 * (LO k * MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k)) ≤
            χ k ω * e (cell k))
    (hdeadline :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          E.mind.reads.actionBar ≤
            Max.max
                (MindFormal.DescribedChoice.referenceScore E (R k ω) ⟨(↑(H k) : ℝ), ⟨NNReal.coe_nonneg (H k), le_rfl⟩⟩
                  ((port k : (a : Fin 2) → Fin N) 0))
                (MindFormal.DescribedChoice.referenceScore E (R k ω) ⟨(↑(H k) : ℝ), ⟨NNReal.coe_nonneg (H k), le_rfl⟩⟩
                  ((port k : (a : Fin 2) → Fin N) 1)) -
              LO k * MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k))
    (hoffmenu :
      ∀ (k : Fin M),
        ∀ ω ∈ A k,
          ∀ (t : (↑(MindFormal.HorizonTime (↑(H k) : ℝ)) : Type)) (i : Fin N),
            i ≠ (port k : (a : Fin 2) → Fin N) 0 →
              i ≠ (port k : (a : Fin 2) → Fin N) 1 →
                E.mind.reads.outputs i = Bool.true →
                  MindFormal.DescribedChoice.referenceScore E (R k ω) t i +
                      LO k * MindFormal.DescribedChoice.errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) <
                    E.mind.reads.actionBar)
    (heligible : ∀ (k : Fin M), MindFormal.DescribedChoice.queryPause E (↑k : ℕ) ≤ (↑(H k) : ℝ)) (B : Set Ω)
    (hB : MeasurableSet B) (εinstrument : ℝ) (hBprob : 1 - εinstrument ≤ E.ground.μ.real B)
    (decode : C → Ω → (Fin M → Fin N ⊕ Unit) → Option ℝ) (lo hi : C → Ω → ℝ) (grid tolerance : C → ℝ)
    (represented : C → Ω → Set ℝ) (point : C → Bool)
    (hleft :
      ∀ (k : Fin M) (ω : Ω),
        point (cell k) = Bool.false → amount k ω < lo (cell k) ω → F (cell k) ω (amount k ω) < Q (cell k) ω - e (cell k))
    (hright :
      ∀ (k : Fin M) (ω : Ω),
        point (cell k) = Bool.false → hi (cell k) ω < amount k ω → Q (cell k) ω + e (cell k) < F (cell k) ω (amount k ω))
    (hsound :
      ∀ ω ∈ B,
        ∀ (word : Fin M → Fin N ⊕ Unit) (c : C) (r : ℝ),
          decode c ω word = Option.some r →
            ∃ (a : Fin M) (b : Fin M),
              cell a = c ∧
                cell b = c ∧
                  amount a ω ≤ amount b ω ∧
                    (word a = Sum.inl ((port a : (a : Fin 2) → Fin N) 0)) ≠
                        (word b = Sum.inl ((port b : (a : Fin 2) → Fin N) 0)) ∧
                      amount b ω - amount a ω + tolerance c ≤ grid c ∧
                        r ∈ Set.Icc (amount a ω - tolerance c) (amount b ω + tolerance c) ∧ r ∈ represented c ω)
    (htotal :
      ∀ ω ∈ B,
        ∀ (word : Fin M → Fin N ⊕ Unit) (c : C),
          (∃ (a : Fin M) (b : Fin M),
              cell a = c ∧
                cell b = c ∧
                  amount a ω ≤ amount b ω ∧
                    word a = Sum.inl ((port a : (a : Fin 2) → Fin N) 0) ∧
                      word b = Sum.inl ((port b : (a : Fin 2) → Fin N) 1)) →
            ∃ (r : ℝ), decode c ω word = Option.some r)
    (sign : C → ℝ) (hsign : ∀ (c : C), |sign c| = 1) (root slope mean : C → Ω → ℝ)
    (Ilo Ihi : C → Ω → ℝ)
    (hpoint :
      ∀ (c : C) (ω : Ω), point c = Bool.true → lo c ω = root c ω - e c / slope c ω ∧ hi c ω = root c ω + e c / slope c ω)
    (hpointData :
      ∀ (c : C) (ω : Ω),
        point c = Bool.true →
          root c ω ∈ Set.Icc (Ilo c ω) (Ihi c ω) ∧
            F c ω (root c ω) = Q c ω ∧
              0 < slope c ω ∧
                0 ≤ e c ∧
                  ContinuousOn (F c ω) (Set.Icc (Ilo c ω) (Ihi c ω)) ∧
                    DifferentiableOn ℝ (F c ω) (Set.Ioo (Ilo c ω) (Ihi c ω)) ∧
                      ∀ x ∈ Set.Ioo (Ilo c ω) (Ihi c ω), slope c ω ≤ deriv (F c ω) x)
    (hamount : ∀ (k : Fin M) (ω : Ω), point (cell k) = Bool.true → amount k ω ∈ Set.Icc (Ilo (cell k) ω) (Ihi (cell k) ω))
    (meanSlot : C → Fin M) (meanMagnitude : C → Ω → ℝ) (hmeanCell : ∀ (c : C), cell (meanSlot c) = c)
    (hmeanAmount : ∀ (c : C) (ω : Ω), amount (meanSlot c) ω = meanMagnitude c ω)
    (hmeanSign : ∀ (c : C) (ω : Ω), mean c ω = sign c * meanMagnitude c ω) (loss : C → Bool)
    (hconvention : ∀ (c : C), sign c = if loss c = Bool.true then -1 else 1) (hgrid : ∀ (c : C), 0 ≤ grid c)
    (hclear : ∀ (c : C), ∀ ω ∈ B, meanMagnitude c ω < lo c ω - grid c ∨ hi c ω + grid c < meanMagnitude c ω)
    (hbracket :
      ∀ (c : C),
        ∀ ω ∈ B,
          ∃ (a : Fin M) (b : Fin M),
            cell a = c ∧
              cell b = c ∧ amount a ω ≤ amount b ω ∧ F c ω (amount a ω) < Q c ω - e c ∧ Q c ω + e c < F c ω (amount b ω))
    (E' : MindFormal.StateExperiment Ω' N n T Λ J) (directCell : C) (directIndex : ℕ)
    (hreads : E'.mind.reads = E.mind.reads)
    (hlaw :
      MeasureTheory.Measure.map (MindFormal.DescribedChoice.queryObservation E endTime (↑(meanSlot directCell) : ℕ))
          E.ground.μ =
        MeasureTheory.Measure.map (MindFormal.DescribedChoice.queryObservation E' endTime directIndex) E'.ground.μ) :
    MeasureTheory.Measure.map (E.supportRecord endTime Bool.false (↑(meanSlot directCell) : ℕ)) E.ground.μ =
        MeasureTheory.Measure.map (E'.supportRecord endTime Bool.false directIndex) E'.ground.μ ∧
      (∀ (c : C) (ω : Ω) (I : Set ℝ) (r : ℝ),
          StrictMonoOn (F c ω) I →
            r ∈ I →
              meanMagnitude c ω ∈ I →
                F c ω r = Q c ω →
                  (0 < sign c * (Q c ω - F c ω (meanMagnitude c ω)) ↔ mean c ω < sign c * r) ∧
                    (sign c * (Q c ω - F c ω (meanMagnitude c ω)) < 0 ↔ sign c * r < mean c ω)) ∧
        ∃ (good : Set Ω),
          MeasurableSet good ∧
            1 - Min.min 1 (∑ k : Fin M, Min.min 1 (ε k + MindFormal.DescribedChoice.excursionBill (b k) (G k) (H k))) -
                  εinstrument ≤
                E.ground.μ.real good ∧
              ∀ ω ∈ good,
                ∀ (c : C),
                  ∃ (r : ℝ),
                    (decode c ω fun (k : Fin M) => (E.supportRecord endTime Bool.false (↑k : ℕ) ω).2) = Option.some r ∧
                      (mean c ω < sign c * r ↔
                        (E.supportRecord endTime Bool.false (↑(meanSlot c) : ℕ) ω).2 =
                          Sum.inl ((port (meanSlot c) : (a : Fin 2) → Fin N) (if loss c = Bool.true then 1 else 0))) :=
  @MindFormal.DescribedChoice.cash_agreement_price_native Ω Ω' inst inst_1 N n T Λ J inst_2 inst_3 inst_4 E M
    endTime hend H cap hcap0 hcap hstep R A hA ε hε d0 b L residual inputBill room range hrange hd0 hb hL
    hresidual hinputBill hinitial hcarry m hm hbudget hlocal hgeometry G hV hloading hroom LO hLO hread C port
    cell amount F Q e χ hχ hports hcontrast hband hdeadline hoffmenu heligible B hB εinstrument hBprob decode
    lo hi grid tolerance represented point hleft hright hsound htotal sign hsign root slope mean Ilo Ihi hpoint hpointData hamount meanSlot meanMagnitude hmeanCell hmeanAmount hmeanSign loss
    hconvention hgrid hclear hbracket E' directCell directIndex hreads hlaw

end
end MindFormal


namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators
open FiniteRepresentation
attribute [local instance] Classical.propDecidable Classical.decEq

/-- 16.2; L64. Finite complete comparisons have ordinal representations exactly at consistent ties and an acyclic strict quotient. Finiteness and completeness are the source scope. See L64.md for every P/E/U classification and source span. -/
@[clause "16.2" 1]
theorem result_16_2_ordinal_L64 :
    ∀ {X : Type*} [Finite X] (r : X → X → Prop)
    (_complete : ∀ i j, r i j ∨ r j i),
    (∃ u : X → ℝ, ∀ i j, r i j ↔ u j ≤ u i) ↔
      Equivalence (tie r) ∧
        ∀ a, ¬ Relation.TransGen (FiniteOrder.quotientStrict (tie r) (strict r)) a a :=
  @FiniteRepresentation.ordinal_iff

/-- 16.2; L64. A scalar representation induces an injective utility on the actual generated tie quotient, so distinct ordered classes need distinct levels. The representation is the premise of this necessity assertion. See L64.md for every P/E/U classification and source span. -/
@[clause "16.2" 2]
theorem result_16_2_levels_L64 :
    ∀ {X : Type*} (r : X → X → Prop) (u : X → ℝ)
    (_representation : ∀ i j, r i j ↔ u j ≤ u i),
    ∃ v : Quotient (Relation.EqvGen.setoid (tie r)) → ℝ,
      Function.Injective v ∧ ∀ i, v (Quotient.mk _ i) = u i :=
  @FiniteRepresentation.levels_injective

/-- 16.2; L64. One family-wide unique-maximizer vector, normalized at the declared outside outcome, is equivalent to point masses and an acyclic winner graph. Every tested menu explicitly contains deferral. See L64.md for every P/E/U classification and source span. -/
@[clause "16.2" 3]
theorem result_16_2_unique_L64 :
    ∀ {X T : Type*} [Finite X]
    (menu : T → Finset X) (q : T → X → ℝ) (outside : X),
    (∃ u : X → ℝ, u outside = 0 ∧ ∀ t, ∃ c ∈ insert outside (menu t),
      q t = point c ∧ ∀ j ∈ insert outside (menu t), j ≠ c → u j < u c) ↔
    (∃ winner : T → X,
      (∀ t, winner t ∈ insert outside (menu t) ∧ q t = point (winner t)) ∧
      ∀ i, ¬ Relation.TransGen
        (winnerGraph (fun t ↦ insert outside (menu t)) winner) i i) :=
  @FiniteRepresentation.unique_deferral_iff

/-- 16.2; L64. Generated co-support ties, all strict quotient edges including loops, repeated-support probabilities and the prescribed full-support rule check characterize the same common utility problem with deferral. See L64.md for every P/E/U classification and source span. -/
@[clause "16.2" 4]
theorem result_16_2_random_ties_L64 :
    ∀ {X T : Type*} [Fintype X] (menu : T → Finset X) (q : T → X → ℝ) (outside : X)
    (_probability : ∀ t, FiniteDecision.Probability (q t))
    (_supported : ∀ t, support (q t) ⊆ insert outside (menu t)),
    ((∃ (u : X → ℝ) (τ : Finset X → X → ℝ), fullRule τ ∧
      ∀ t, q t = τ (maxima (insert outside (menu t)) u)) ↔
      ((∀ a, ¬ Relation.TransGen (FiniteOrder.quotientStrict (cotie q)
        (supportStrict (fun t ↦ insert outside (menu t)) q)) a a) ∧
        ∀ t r, support (q t) = support (q r) → q t = q r)) ∧
    (∀ τ : Finset X → X → ℝ, fullRule τ →
      ((∃ u : X → ℝ, ∀ t, q t = τ (maxima (insert outside (menu t)) u)) ↔
        ((∀ a, ¬ Relation.TransGen (FiniteOrder.quotientStrict (cotie q)
          (supportStrict (fun t ↦ insert outside (menu t)) q)) a a) ∧
          (∀ t r, support (q t) = support (q r) → q t = q r) ∧
          ∀ t, q t = τ (support (q t))))) :=
  @FiniteRepresentation.deferral_tie_tests

/-- 16.2; L64. Every probability mixture of globally strict resolved orderings obeys the triangle ceiling. Winning events are measurable and can be subsets of comparisons, retaining deferral. Transitivity and irreflexivity express the declared ordering. See L64.md for every P/E/U classification and source span. -/
@[clause "16.2" 7]
theorem result_16_2_mixture_ceiling_L64 :
    ∀ {Ω X : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (order : Ω → X → X → Prop)
    (_trans : ∀ ω ⦃i j k⦄, order ω i j → order ω j k → order ω i k)
    (_irrefl : ∀ ω i, ¬ order ω i i)
    (a b c : X) (winsAB winsBC winsCA : Set Ω)
    (_hAB : MeasurableSet winsAB) (_hBC : MeasurableSet winsBC) (_hCA : MeasurableSet winsCA)
    (_AB : ∀ ω ∈ winsAB, order ω b a) (_BC : ∀ ω ∈ winsBC, order ω c b)
    (_CA : ∀ ω ∈ winsCA, order ω a c),
    μ.real winsAB + μ.real winsBC + μ.real winsCA ≤ 2 :=
  @FiniteRepresentation.fixed_order_mixture_cycle

end
end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory Prospect
open scoped NNReal BigOperators

/-- 16.17; ORDER L59, assembled conditional prospect comparison. P:
Ω, its measurable instance, N, n, K, T, Λ, J and finite instances, E, H;
projection, curve_u, curve_q, curve_s, curve_code, Pc, Hc, basec, Dc, dc,
gc; exposure_u, exposure_q, exposure_s, exposure_code, Ae, de, Je; side,
amount, prob, bank, codes, standalone, mass, base; B, C, R, keep; ex0,
dT, ev0, L, bridge, offset, χ and w. E: hPc, hDc, hAc, hactivec,
h_fieldsc, h_presencec, h_readsc, h_otherc are the separate complete-field
and reference holds; hAe, hJe, hJed, hfloore, hstronge, h_loade,
h_presencee are exposure-domain and settled-reference conditions;
h_amount, h_prob, h_mass, h_standalone, h_routing are finite learned
representation/access conditions. B, C, R contain primitive whole-box,
load and signed-read controls; hH, hcell, hstart, hex, hdT, hev, hL,
hbridge, hbx, hbv, h_enter, h_errors, h_support, h_value,
h_activity_read, h_value_read, h_local, h_outside, hw, hkw, h_margin,
h_deadline and h_pairs are PT1.13--15's independent finite error and
race conditions. Two-sided concavity, nonlinear exposure weights,
complete routed finite scores and the actual native winner probability
are derived together. No stationary law, attained score enclosure,
native event or conditional chance is assumed. -/
@[clause "16.17" 1]
theorem result_16_17_assembled_prospect_L59
    {Ω : Type*} [MeasurableSpace Ω] {N n K : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0}
    (projection : T → Fin n → ℝ)
    (curve_u curve_q : Bool → ℝ → Fin N → ℝ) (curve_s : Bool → ℝ → MindState (Fin N) n T Λ)
    (curve_code : Bool → Fin N) (Pc Hc basec : ℝ) (Dc dc gc : Bool → ℝ)
    (hPc : 0 < Pc) (hDc : ∀ side, 0 < Dc side)
    (hAc : ∀ side, 0 < gc side * (dc side-E.mind.activity.g*Dc side))
    (hactivec : ∀ side, ∀ h ∈ Icc 0 Hc, 0 ≤ (dc side-E.mind.activity.g*Dc side)*h)
    (h_fieldsc : ∀ side, ∀ h ∈ Icc 0 Hc,
      (assembledInputs E.mind.drift (curve_u side h) (curve_q side h) (curve_s side h)) (curve_code side) =
        E.mind.activity.g*Pc+dc side*h ∧
      pool E.mind.activity.σ (assembledInputs E.mind.drift (curve_u side h) (curve_q side h) (curve_s side h)) = Pc+Dc side*h)
    (h_presencec : ∀ side, ∀ h ∈ Icc 0 Hc, E.mind.presence (mindTrace (curve_s side h) (curve_code side)) =
      normalizedTarget E.mind.activity.σ E.mind.activity.g
        (assembledInputs E.mind.drift (curve_u side h) (curve_q side h) (curve_s side h)) (curve_code side))
    (h_readsc : ∀ side, ∀ h ∈ Icc 0 Hc,
      (∑ a, ∑ b, projection a b * mindValue (curve_s side h) (curve_code side) b a) =
        (if side then 1 else -1)*gc side)
    (h_otherc : ∀ side, ∀ h ∈ Icc 0 Hc,
      (∑ j ∈ Finset.univ.erase (curve_code side), E.mind.presence (mindTrace (curve_s side h) j) *
        ∑ a, ∑ b, projection a b * mindValue (curve_s side h) j b a) = basec)
    (exposure_u exposure_q : Bool → ℝ → Fin N → ℝ) (exposure_s : Bool → ℝ → MindState (Fin N) n T Λ)
    (exposure_code : Fin N) (Ae de Je : ℝ) (hAe : 0 < Ae) (hJe : 0 < Je) (hJed : Je < de)
    (hfloore : E.mind.activity.g*(de+1)<Je)
    (hstronge : E.mind.activity.g/4<de*(Je-E.mind.activity.g*(de+1)))
    (h_loade : ∀ side p, p ∈ Icc 0 1 →
      assembledInputs E.mind.drift (exposure_u side p) (exposure_q side p) (exposure_s side p) exposure_code=Ae*Je ∧
      pool E.mind.activity.σ (assembledInputs E.mind.drift (exposure_u side p) (exposure_q side p) (exposure_s side p))=
        Ae*(de+(if side then p else 1-p)))
    (h_presencee : ∀ side p, p ∈ Icc 0 1 →
      E.mind.presence (mindTrace (exposure_s side p) exposure_code)=normalizedTarget E.mind.activity.σ E.mind.activity.g
        (assembledInputs E.mind.drift (exposure_u side p) (exposure_q side p) (exposure_s side p)) exposure_code)
    (side : Fin K → Bool) (amount : Fin K → ℝ)
    (h_amount : ∀ j, amount j ∈ Icc 0 Hc)
    (prob : Fin N → Fin K → ℝ) (h_prob : ∀ i j, prob i j ∈ Icc 0 1)
    (bank : Fin N → MindState (Fin N) n T Λ)
    (codes : Fin N → Finset (Fin N)) (standalone : Fin N → Fin K → Fin N → ℝ)
    (mass base : Fin N → ℝ) (h_mass : ∀ i, 0 < mass i)
    (h_standalone : ∀ i j, ∑ c ∈ codes i, standalone i j c*
      (∑ a, ∑ b, projection a b*mindValue (bank i) c b a) =
        projectedForecast E.mind projection (curve_s (side j) (amount j))-basec)
    (h_routing : ∀ i, routingResidual
      (fun c ↦ E.mind.presence (mindTrace (bank i) c))
      (fun c ↦ ∑ a, ∑ b, projection a b*mindValue (bank i) c b a)
      (codes i) (fun j ↦ settledExposure E.mind exposure_s exposure_code (prob i j))
      (standalone i) (mass i) (base i)=0)
    (B : OwnBox E H) (C : LoadComparison B) (R : OutputComparison C)
    (keep : Fin N → Bool)
    (hH : H ≤ E.horizon) (hcell : C.cells=1) (hstart : ∀ i, keep i=true → C.start i=0)
    (ex0 dT ev0 L bridge : ℝ) (hex : 0 ≤ ex0) (hdT : 0 ≤ dT)
    (hev : 0 ≤ ev0) (hL : 0 ≤ L) (hbridge : 0 ≤ bridge)
    (hbx : 0 ≤ B.ϖx) (hbv : 0 ≤ B.ϖv)
    (h_enter : ∀ i, keep i=true → C.startError i ≤ ex0)
    (h_errors : ∀ i, 0 ≤ C.error 0 i)
    (h_support : ∀ i, keep i=true → (C.error 0 i+∑ j,C.error 0 j)/E.mind.activity.σ ≤ dT)
    (h_value : ∀ i, keep i=true → ∀ b a, R.initialError i b a ≤ ev0)
    (h_activity_read : ∀ i, keep i=true → R.activityModulus i ≤ 1)
    (h_value_read : ∀ i, keep i=true → (∑ b, ∑ a, R.valueModulus i b a) ≤ L)
    (offset χ : ℝ)
    (h_local : ∀ i, keep i=true → ∀ t ∈ Icc (0:ℝ) H,
      |physicalReadReal E.mind.reads.output (C.reference i t) (R.value i)-
        (C.reference i t+offset+χ*((projectedForecast E.mind projection (bank i)-base i)/mass i))| ≤ bridge)
    (h_outside : ∀ s0 ∈ B.starts, ∀ s : PhysicalState N n T Λ,
      InCorridorBox s0.val B.X B.Xr B.ρW B.ρv s.val →
      ∀ j, E.mind.reads.outputs j=true → keep j=false →
        E.mind.reads.scores false s j<E.mind.reads.actionBar)
    (w : Fin N) (hw : E.mind.reads.outputs w=true) (hkw : keep w=true)
    (h_margin : ∀ i, keep i=true → ex0+dT+4*B.ϖx+L*(ev0+B.Kv*H+B.ϖv)+bridge <
      E.mind.reads.actionBar-(offset+χ*(encodedScore E.mind projection curve_s basec exposure_s exposure_code prob side amount) i))
    (h_deadline : E.mind.reads.actionBar-(offset+χ*(encodedScore E.mind projection curve_s basec exposure_s exposure_code prob side amount) w)+
      (ex0+dT+4*B.ϖx+L*(ev0+B.Kv*H+B.ϖv)+bridge) ≤
      referenceActivity E.mind.activity.ν
        (normalizedTarget E.mind.activity.σ E.mind.activity.g (C.load 0) w) 0 H)
    (h_pairs : ∀ j, j ≠ w → E.mind.reads.outputs j=true → keep j=true →
      0 < normalizedTarget E.mind.activity.σ E.mind.activity.g (C.load 0) j →
      (E.mind.reads.actionBar-(offset+χ*(encodedScore E.mind projection curve_s basec exposure_s exposure_code prob side amount) w)+
        (ex0+dT+4*B.ϖx+L*(ev0+B.Kv*H+B.ϖv)+bridge))*
          normalizedTarget E.mind.activity.σ E.mind.activity.g (C.load 0) j <
      (E.mind.reads.actionBar-(offset+χ*(encodedScore E.mind projection curve_s basec exposure_s exposure_code prob side amount) j)-
        (ex0+dT+4*B.ϖx+L*(ev0+B.Kv*H+B.ϖv)+bridge))*
          normalizedTarget E.mind.activity.σ E.mind.activity.g (C.load 0) w) :
    (∀ side, ∀ h ∈ Icc 0 Hc,
      projectedForecast E.mind projection (curve_s side h)-basec =
        (if side then 1 else -1)*branch (gc side*(dc side-E.mind.activity.g*Dc side)) Pc (Dc side) h ∧
      HasDerivAt (branch (gc side*(dc side-E.mind.activity.g*Dc side)) Pc (Dc side))
        (branchSlope (gc side*(dc side-E.mind.activity.g*Dc side)) Pc (Dc side) h) h ∧
      HasDerivAt (branchSlope (gc side*(dc side-E.mind.activity.g*Dc side)) Pc (Dc side))
        (branchCurvature (gc side*(dc side-E.mind.activity.g*Dc side)) Pc (Dc side) h) h ∧
      0 < branchSlope (gc side*(dc side-E.mind.activity.g*Dc side)) Pc (Dc side) h ∧
      branchCurvature (gc side*(dc side-E.mind.activity.g*Dc side)) Pc (Dc side) h < 0) ∧
    ((∀ p ∈ Icc 0 1, settledExposure E.mind exposure_s exposure_code p=weight de Je E.mind.activity.g p) ∧
    StrictMonoOn (settledExposure E.mind exposure_s exposure_code) (Icc 0 1) ∧
    settledExposure E.mind exposure_s exposure_code 0=0 ∧ settledExposure E.mind exposure_s exposure_code 1=1 ∧
    (∀ p ∈ Icc 0 1, settledExposure E.mind exposure_s exposure_code (1-p)=1-settledExposure E.mind exposure_s exposure_code p) ∧
    (∀ p ∈ Ioo 0 (1/2), p<settledExposure E.mind exposure_s exposure_code p) ∧
    (∀ p ∈ Ioo (1/2) 1, settledExposure E.mind exposure_s exposure_code p<p)) ∧
    (∀ i, projectedForecast E.mind projection (bank i)=base i+mass i*(encodedScore E.mind projection curve_s basec exposure_s exposure_code prob side amount) i) ∧
    (∀ i, (encodedScore E.mind projection curve_s basec exposure_s exposure_code prob side amount) i = ∑ j, weight de Je E.mind.activity.g (prob i j)*
      ((if side j then 1 else -1)*branch (gc (side j)*(dc (side j)-E.mind.activity.g*Dc (side j)))
        Pc (Dc (side j)) (amount j))) ∧
    1-B.errorProbability ≤ E.ground.μ.real
      {ω | ∃ t ∈ Icc (0:ℝ) H, E.supportRecord H false 0 ω=(t,Sum.inl w)} :=
  Prospect.assembled_prospect projection curve_u curve_q curve_s curve_code Pc Hc basec Dc dc gc hPc hDc hAc hactivec h_fieldsc h_presencec h_readsc h_otherc exposure_u exposure_q exposure_s exposure_code Ae de Je hAe hJe hJed hfloore hstronge h_loade h_presencee side amount h_amount prob h_prob bank codes standalone mass base h_mass h_standalone h_routing B C R keep hH hcell hstart ex0 dT ev0 L bridge hex hdT hev hL hbridge hbx hbv h_enter h_errors h_support h_value h_activity_read h_value_read offset χ h_local h_outside w hw hkw h_margin h_deadline h_pairs

end
end MindFormal


namespace MindFormal
noncomputable section
open Set MeasureTheory Filter Topology ChoicePreparations.Awareness
open scoped NNReal

/-- 16.9.1; L69. P: Ω and its measurable space, G with its original independent
Brownian sources, completed ground hG, and positive finite H,hH. The exact
two-content/two-kind constructor supplies the equal-rate/equal-response corner
and activity-independent action read, admission, all positive innovations,
both writers, nonconstant gain and bounded action-responsive primary input.
The native action/no-awareness event has positive probability for a chosen
positive activity loading. No path, winner or probability is a premise.
Source: 16.9 construction and (12); all hypothesis/source details: L69.md. -/
@[clause "16.9" 1]
theorem result_16_9_awareness_unnecessary_L69
    {Ω : Type*} [MeasurableSpace Ω] (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) {H : ℝ≥0} (hH : 0 < H) :
    ∃ ε : ℝ, ∃ hε : 0 < ε, InstanceAdmission (mind ε) ∧
      0 < G.μ.real
        ({z | ∃ t, (experiment ε hε G hG H).supportRecord H false 0 z = (t, Sum.inl 0)} \
          awarenessEvent (experiment ε hε G hG H) H) :=
  admitted_awareness_unnecessary G hG hH

/-- 16.9.2; L69. P: Ω, its measurable space, completed original Brownian ground
G,hG, positive loading ε,hε and positive finite deadline H,hH. The same native
member's first action has exactly the standard-normal CDF law printed in 16.9.
The complete III drifts cancel; the contrast's variance is 2t. All moving
coordinates and returned input remain in the experiment. No E/U premise. -/
@[clause "16.9" 2]
theorem result_16_9_first_action_law_L69
    {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    {H : ℝ≥0} (hH : 0 < H) :
    G.μ.real {z | ∃ t,
      (experiment ε hε G hG H).supportRecord H false 0 z = (t, Sum.inl 0)} =
        2 * (1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
          (1 / Real.sqrt (2 * H))) :=
  first_action_law ε hε G hG hH

/-- 16.9.3; L69. P: Ω, its measurable space, G,hG, positive ε,hε and
any finite nonnegative H. Equation (12) concerns the same actual run and both
contents throughout the deadline. The zero deadline has an empty action event;
for H>0 deadlineHitProbability is exactly the printed CDF. The simultaneous
awareness bill is subtracted without an independence premise. No E/U premise. -/
@[clause "16.9" 3]
theorem result_16_9_joint_bound_L69
    {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (H : ℝ≥0) :
    let A := {z | ∃ t, (experiment ε hε G hG H).supportRecord H false 0 z = (t, Sum.inl 0)}
    max 0 (deadlineHitProbability H - 4 * Real.exp (-(gap H)^2 / (8 * ε^2 * H))) ≤
      G.μ.real (A \ awarenessEvent (experiment ε hε G hG H) H) ∧
    G.μ.real (A \ awarenessEvent (experiment ε hε G hG H) H) ≤ deadlineHitProbability H :=
  joint_probability_all ε hε G hG H

/-- 16.9.4; L69. P: Ω, its measurable space, G,hG, positive ε,hε and H,hH.
E: hsmall is precisely the source's displayed strict epsilon inequality,
not a supplied probability. It makes both the printed lower bound and the
actual joint native probability strictly positive. No U premise. -/
@[clause "16.9" 4]
theorem result_16_9_epsilon_positive_L69
    {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    {H : ℝ≥0} (hH : 0 < H) (hsmall : ε < epsilonCeiling H) :
    0 < hitProbability H - 4 * Real.exp (-(gap H)^2 / (8 * ε^2 * H)) ∧
      0 < G.μ.real
        ({z | ∃ t, (experiment ε hε G hG H).supportRecord H false 0 z = (t, Sum.inl 0)} \
          awarenessEvent (experiment ε hε G hG H) H) :=
  ⟨small_noise_positive hH hε hsmall, positive_joint_probability ε hε G hG hH hsmall⟩

/-- 16.9.5; L69. P: Ω, its measurable space, G,hG and a fixed positive H,hH.
The same family's actual joint probability tends to its exact action law
through positive activity loadings. `jointProbability` uses the native event
for every ε>0; its total extension elsewhere is irrelevant to this limit.
No independence, E or U premise. Source: 16.9's squeezing argument. -/
@[clause "16.9" 5]
theorem result_16_9_small_noise_limit_L69
    {Ω : Type*} [MeasurableSpace Ω] (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) {H : ℝ≥0} (hH : 0 < H) :
    Tendsto (jointProbability G hG H) (𝓝[>] 0) (𝓝 (hitProbability H)) :=
  joint_probability_limit G hG hH

/-- 16.9.6; L69. P: Ω, its measurable space, G,hG and positive ε,hε.
Each uncapped activity in the same source member reaches awareness almost
surely. `finite_eternal_state` and `finite_eternal_records` identify its finite
restrictions with the experiments in the other five clauses. The proof derives
geometric survival decay from the original independent unit-time increments.
No cap, silence invariant, E or U premise. Source: 16.9's final proof paragraph. -/
@[clause "16.9" 6]
theorem result_16_9_eventual_awareness_L69
    {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    ∀ᵐ z ∂G.μ, ∀ i : Fin 2, ∃ t : ℝ, 0 ≤ t ∧
      1 ≤ ((eternal ε hε G hG).data.toPhysicalBrownianData.globalData z).x t i :=
  eventual_awareness ε hε G hG

end
end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory ChoicePreparations.Cycle
open scoped NNReal

/-- 16.2.6; L69. P: Ω, its measurable space, original ground G and completed
Brownian realization hG. The source constructors fix one admitted 02.1 mind,
loading and start for all three offered-unit-input experiments. Menus 0,1,2
are AB,BC,CA; right 0,1,2 are B,C,A. The event is the label of the original
first native act at horizon .3, including deferral in its complement. The
full pool, both II terms, every III coordinate, trace and focus remain live.
No supplied state bound, winner or probability; no E/U premise. -/
@[clause "16.2" 6]
theorem result_16_2_native_cycle_L69
    {Ω : Type*} [MeasurableSpace Ω] (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    InstanceAdmission mind ∧ ∀ m : Fin 3, 1-54/100000000 ≤ G.μ.real (wins G hG m) :=
  admitted_cycle G hG

/-- 16.2.8; L69. P: the same native ground G,hG; an arbitrary probability
mixing space Ξ, outcome set X, measure μ, resolved order and three labels;
AB,BC,CA are its measurable winning events. E: transitivity, irreflexivity
and the three comparison inclusions are exactly a fixed-order utility
mixture with globally resolved ties, allowing deferral. The native sum and
strict separation are derived from the constructed paths and L64's ceiling.
No native probability or desired mixture bound is a premise; no U step. -/
@[clause "16.2" 8]
theorem result_16_2_native_mixture_violation_L69
    {Ω : Type*} [MeasurableSpace Ω] (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G)
    {Ξ X : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (order : Ξ → X → X → Prop)
    (trans : ∀ ξ ⦃i j k⦄, order ξ i j → order ξ j k → order ξ i k)
    (irrefl : ∀ ξ i, ¬order ξ i i) (a b c : X)
    (AB BC CA : Set Ξ) (hAB : MeasurableSet AB) (hBC : MeasurableSet BC) (hCA : MeasurableSet CA)
    (wAB : ∀ ξ ∈ AB, order ξ b a) (wBC : ∀ ξ ∈ BC, order ξ c b)
    (wCA : ∀ ξ ∈ CA, order ξ a c) :
    299999838/100000000 ≤
      G.μ.real (wins G hG 0)+G.μ.real (wins G hG 1)+G.μ.real (wins G hG 2) ∧
    μ.real AB+μ.real BC+μ.real CA ≤ 2 ∧
    μ.real AB+μ.real BC+μ.real CA <
      G.μ.real (wins G hG 0)+G.μ.real (wins G hG 1)+G.μ.real (wins G hG 2) :=
  exceeds_mixture G hG μ order trans irrefl a b c AB BC CA hAB hBC hCA wAB wBC wCA

end
end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory ChoicePreparations.Pool
open scoped NNReal BigOperators Topology
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- 16.15.1; L69. P: original experiment, common preparation, two permitted
worlds, complete content/innovation sets and compared labels. E: the verified
reference, preparation/stream, full coefficient/loading, read, crossing,
other-candidate and deadline margins of PI1 §2 and PI6.1. These retain every
original own innovation and every enabled output, including unoffered ones.
The supplied bounds concern coefficients/reference data only; the actual
state corridor, native winners and absolute share difference are derived.
The exhaustive binder/source classification is in L69.md. No U step. -/
@[clause "16.15" 1]
theorem result_16_15_pool_crossing_L69 (E : StateExperiment Ω N n T Λ J)
    (world : Bool → ConstructedWorld E.mind E.ground) (H : ℝ≥0) (hH : H≤E.horizon)
    (s0 : PhysicalState N n T Λ)
    (y : Bool → C(HorizonTime (H:ℝ),MindState (Fin N) n T Λ))
    (force : Bool → ℝ → MindState (Fin N) n T Λ)
    (hf : ∀ m, IntervalIntegrable (force m) volume 0 H)
    (hy : ∀ m, reflectedForcing H.coe_nonneg mindFloor (force m) (hf m) s0.val 0=y m)
    (hy0 : ∀ m, y m ⟨0,le_rfl,H.coe_nonneg⟩=s0.val)
    (stream : Bool → Set Ω) (Gd : Bool → CoordinateIndex (Fin N) n T Λ → ℝ)
    (mismatch : Bool → Ω → ℝ → ℝ)
    (failure d0 b L A R clearance : Bool → ℝ)
    (hm : ∀ m, MeasurableSet (stream m))
    (hmass : ∀ m, 1-failure m≤E.ground.μ.real (stream m))
    (hd0 : ∀ m, 0≤d0 m) (hb : ∀ m, 0<b m) (hL : ∀ m, 0≤L m)
    (hA : ∀ m, 0≤A m) (hR : ∀ m, 0≤R m)
    (hstart : ∀ m, ∀ ω ∈ stream m, ‖(E.start.state ω).val-s0.val‖≤d0 m)
    (hmis : ∀ m, ∀ ω ∈ stream m, IntervalIntegrable (mismatch m ω) volume 0 H)
    (hbudget : ∀ m, ∀ ω ∈ stream m, ∀ t : HorizonTime (H:ℝ),
      (∫ s in (0:ℝ)..t,mismatch m ω s)≤A m+R m)
    (hdrift : ∀ m, ∀ ω ∈ stream m, ∀ t : HorizonTime (H:ℝ), ∀ s,
      PhysicalMindState s → ‖s-y m t‖≤clearance m →
      ‖assembledDrift E.mind.drift ((menuExperiment E (world m)).supportHistory ω |>.input t)
        ((menuExperiment E (world m)).supportHistory ω |>.pulse t) s-force m t‖≤
          L m*‖s-y m t‖+mismatch m ω t)
    (hloading : ∀ m, ∀ ω ∈ stream m, ∀ t : HorizonTime (H:ℝ), ∀ s,
      PhysicalMindState s → ‖s-y m t‖≤clearance m → ∀ c,
      (∃ i l, c=.inr (.inr (.inr (i,l)))) ∨
        ∑ j,(E.mind.amplitude (s,((menuExperiment E (world m)).supportHistory ω).input t,
          ((menuExperiment E (world m)).supportHistory ω).pulse t) c j)^2≤(Gd m c)^2)
    (hroom : ∀ m, stateError H (d0 m) (b m) (L m) (A m) (R m)<clearance m)
    (ν : ℝ) (LO refError : Bool → ℝ) (load : Bool → Fin N → ℝ)
    (hload : ∀ m i, 0≤load m i)
    (needs : Fin N → ℝ) (hν : 0<ν) (hLO : ∀ m, 0≤LO m) (hrefError : ∀ m, 0≤refError m)
    (hread : ∀ m, ∀ t : HorizonTime (H:ℝ), ∀ s : PhysicalState N n T Λ,
      ‖s.val-y m t‖≤clearance m → ∀ i, E.mind.reads.outputs i=true →
      |E.mind.reads.scores false s i-
        (referenceActivity ν (normalizedTarget E.mind.activity.σ E.mind.activity.g (load m) i) 0 t+
          E.mind.reads.actionBar-needs i)|≤
          LO m*‖s.val-y m t‖+refError m)
    (w : Bool → Fin N) (hw : ∀ m, E.mind.reads.outputs (w m)=true) (hwne : w false≠w true)
    (hne : ∀ m i, E.mind.reads.outputs i=true →
      LO m*stateError H (d0 m) (b m) (L m) (A m) (R m)+refError m<needs i)
    (deadline : ∀ m, needs (w m)+(LO m*stateError H (d0 m) (b m) (L m) (A m) (R m)+refError m)≤
      referenceActivity ν (normalizedTarget E.mind.activity.σ E.mind.activity.g (load m) (w m)) 0 H)
    (zM zH : ℝ) (shared : ∀ m, load m (w false)=zM ∧ load m (w true)=zH)
    (left : 0<normalizedTarget E.mind.activity.σ E.mind.activity.g (load false) (w true) →
      (LO false*stateError H (d0 false) (b false) (L false) (A false) (R false)+refError false)*
        (normalizedTarget E.mind.activity.σ E.mind.activity.g (load false) (w false)+
         normalizedTarget E.mind.activity.σ E.mind.activity.g (load false) (w true))<
      difference (needs (w false)) (needs (w true)) zM zH E.mind.activity.g
        (pool E.mind.activity.σ (load false))/pool E.mind.activity.σ (load false))
    (right : 0<normalizedTarget E.mind.activity.σ E.mind.activity.g (load true) (w false) →
      (LO true*stateError H (d0 true) (b true) (L true) (A true) (R true)+refError true)*
        (normalizedTarget E.mind.activity.σ E.mind.activity.g (load true) (w false)+
         normalizedTarget E.mind.activity.σ E.mind.activity.g (load true) (w true))<
      -(difference (needs (w false)) (needs (w true)) zM zH E.mind.activity.g
        (pool E.mind.activity.σ (load true))/pool E.mind.activity.σ (load true)))
    (other : ∀ m j, j≠w false → j≠w true → E.mind.reads.outputs j=true →
      0<normalizedTarget E.mind.activity.σ E.mind.activity.g (load m) j →
      (needs (w m)+(LO m*stateError H (d0 m) (b m) (L m) (A m) (R m)+refError m))*
        normalizedTarget E.mind.activity.σ E.mind.activity.g (load m) j<
      (needs j-(LO m*stateError H (d0 m) (b m) (L m) (A m) (R m)+refError m))*
        normalizedTarget E.mind.activity.σ E.mind.activity.g (load m) (w m)) :
    (∀ m, 1-failureBill H (b m) (Gd m) (failure m)≤E.ground.μ.real
      {ω | ((menuExperiment E (world m)).supportRecord H false 0 ω).2=Sum.inl (w m)}) ∧
    1-failureBill H (b false) (Gd false) (failure false)-
      failureBill H (b true) (Gd true) (failure true)≤
      E.ground.μ.real
        {ω | ((menuExperiment E (world false)).supportRecord H false 0 ω).2=Sum.inl (w false)}-
      E.ground.μ.real
        {ω | ((menuExperiment E (world true)).supportRecord H false 0 ω).2=Sum.inl (w false)} ∧
    (failureBill H (b false) (Gd false) (failure false)+
      failureBill H (b true) (Gd true) (failure true)<1 →
      E.ground.μ.real
        {ω | ((menuExperiment E (world true)).supportRecord H false 0 ω).2=Sum.inl (w false)}<
      E.ground.μ.real
        {ω | ((menuExperiment E (world false)).supportRecord H false 0 ω).2=Sum.inl (w false)}) := by
  have hp := conditional_pool_crossing E world H hH s0 y force hf hy hy0 stream Gd mismatch
    failure d0 b L A R clearance hm hmass hd0 hb hL hA hR hstart hmis hbudget hdrift hloading hroom
    ν LO refError load hload needs hν hLO hrefError hread w hw hwne hne deadline
    zM zH shared left right other
  refine ⟨hp.1,hp.2,?_⟩
  intro useful
  linarith [hp.2]

end
end MindFormal

namespace MindFormal
noncomputable section

/-- 16.19.7; ORDER L508. FF1.5 comprises the universal whole-race implication
and its compatible finite price/direct counterexample. P: the outer Ω, inst,
N, n, T, Λ, J, instT, instΛ, instJ; within WholeRaceBridge, E, H, s0, y,
force, stream, Gd, mismatch, failure, d0, b, L, A, R, clearance, ν, LO,
refError, targets, needs and w specify the original experiment and comparison.
E: its displayed horizon, reflected-forcing, measurability/mass, initial,
integrated mismatch, primitive assembled drift/loading, tube closure, local
read, all-enabled-rival, positive-need, raised-deadline and strict pair tests.
These coefficient/reference conditions derive the native event and its full
failureBill; a native enclosure, winner or successful event is not supplied.
ReferenceRatioBranch gives exactly the strict positive, reachable rest-start
ratio equivalence. BinaryBridge retains the native first/current-score/priority
rules and derives a binary act from the deadline without any preference gap,
including the thin band; censor/timeout is instrument failure.

The final conjunct constructs WorkedCircuit on any original ground G (P),
with CompletedEquationGround hG (E, the existing solver's null-completion
restriction). Its four-content, two-kind primitive mind, fixed two commands,
positive constant original loading, causal calendars and literal D13 start
are fixed data. Monetary/probability literacy is independently given: the
single duration code amountTime, F=m/(1+m), zero contrast, scale 22/21 and
probabilityRead(.1)=.22. This is an existential prepared corner, not learning
arbitrary number meanings from blank banks. The global reference identity and
whole represented-interval retention are proved from those literals through
both signed II writers, every III bank/rate, traces, gain, D4/focus, complete
pools and all intervening writes. No successful acquired row or mass is data.

The actual carried .13/.12 price queries and .1 mean query share one mind,
start, code and original ground. Their native acts measurably decode to the
interval [.12,.13] and point .125 above .1, with complete slope ≥1/4, grid .01,
inverse/error reserve and score error 10⁻⁵. The baseline chooses the prospect;
only the changed final input changes the complete targets to (.15,.24),
retaining needs (.1,.12). Supports (.25,.34), pool 1 and residual .41 include
the positive floor and every other content. Reference times are log 2/ν and
log 3/ν; the exact changed margin is .006−.39E>0 for E<1/65. One original-noise
event gives both arms and all queries probability >.99 with one failure bill
<.01, without independence. Actual awareness, earliest action, every enabled
rival, priorities, releases, strict-past returns and the final act plus return
room are included through H=.14. No new population mean, numerical bid,
unbounded tail, four-cell or general constant-loading interface is claimed.
No U step. Clauses .1–.6 and identical-comparison agreement .8 are retained. -/
@[clause "16.19" 7]
theorem result_16_19_cash_direct_L508
    {Ω : Type*} [inst : MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [instT : Fintype T] [instΛ : Fintype Λ] [instJ : Fintype J] :
    CashDirect.WholeRaceBridge (Ω := Ω) (N := N) (n := n) (T := T) (Λ := Λ) (J := J) ∧
    CashDirect.ReferenceRatioBranch ∧
    (∀ K : ℕ, CashDirect.BinaryBridge K) ∧
    ∀ (G : EquationGround Ω CashDirect.Coord) (hG : CompletedEquationGround G),
      CashDirect.WorkedCircuit G hG :=
  ⟨CashDirect.whole_race_bridge,CashDirect.reference_ratio_branch,
    CashDirect.binary_bridge,CashDirect.worked_circuit⟩

end
end MindFormal


namespace MindFormal.ChanceControls
noncomputable section
open Set MeasureTheory ChanceCycle
open scoped NNReal

/-- 08.29.3; ORDER L517; retained A428 scope. P: N, baseline, prize,
coupling, cutoff, total, contrast, deadline, port, target, need, requirement
and ν specify the held comparison. The four reference holds fix relations,
vector values, focus contributions and feature supports only in this
comparison: hroute is PC1.5 with its complete positive pool and the full
current-value requirements are need. E: hcoupling, hpool and hpositive
are the positive-coupling/full-pool/two-positive-target restrictions;
hrequirement, hν, hH, hneed, hequal and hdeadline impose the original common
positive remaining requirement, zero starts, released clock, positive rate
and actual deadlines. hother excludes every additional output by its own
complete requirement. hroute is the named common attribute calibration.
The strict PC1.4 condition is equivalent to all three strict advantages;
those strict inequalities themselves supply separation and first-choice
sufficiency. FirstAt retains the entire maximum/priority test at equality.
There is no independent separation premise and no necessity claim for first
choices. U: none. Native minds are not held by this reference theorem. -/
@[clause "08.29" 3]
theorem result_08_29_reference_L517 {N : ℕ} (baseline prize coupling cutoff : ℝ)
    (total contrast deadline : Fin 3 → ℝ) (port : Fin 3 → Fin 2 → Fin N)
    (target need : Fin 3 → Fin N → ℝ) {requirement ν : ℝ}
    (hcoupling : 0 < coupling) (hpool : ∀ q, 0 < total q)
    (hpositive : ∀ q i, 0 < queryTargets baseline prize coupling cutoff total contrast q i)
    (hrequirement : 0 < requirement) (hν : 0 < ν)
    (hH : ∀ q, 0 ≤ deadline q) (hneed : ∀ q j, 0 < need q j)
    (hroute : ∀ q i, target q (port q i) =
      queryTargets baseline prize coupling cutoff total contrast q i)
    (hequal : ∀ q i, need q (port q i) = requirement)
    (hdeadline : ∀ q, requirement ≤ referenceActivity ν
      (queryTargets baseline prize coupling cutoff total contrast q (winner q)) 0 (deadline q))
    (hother : ∀ q j, (∀ i, j ≠ port q i) → 0 < target q j →
      requirement * target q j < need q j *
        queryTargets baseline prize coupling cutoff total contrast q (winner q)) :
    (strictAdvantages (queryTargets baseline prize coupling cutoff total contrast) ↔
      strictCycle prize coupling contrast) ∧
    (strictCycle prize coupling contrast → ∀ q, ∃ t ≤ deadline q,
      FirstAt (fun j ↦ referenceActivity ν (target q j) 0) (need q) t (port q (winner q))) :=
  retained_reference baseline prize coupling cutoff total contrast deadline port target need
    hcoupling hpool hpositive hrequirement hν hH hneed hroute hequal hdeadline hother

/-- 08.29.7; ORDER L517. P: Ω, inst and the original 96-coordinate ground
G; E: hG is the existing solver's completion restriction. ConstructedControls
is proved, not a successful-event or response-law premise. It installs the
admitted eight-content/two-value-kind attribute circuit, both signed II
writers, unequal positive III rates, nonconstant gain, D4 traces, residue,
all pool contents and actual IV focus. Every required nontrace coordinate
has strictly positive original noise 10⁻¹⁰⁰. The χ=1/2 and χ=1/10 entering
banks have no option-to-option links. Prize, sector and position dictionaries
are common; g=.1, γd=1.2, γp=.01, baseline=.2 and σ+background=.6. Exact
reference pools are 239/200, 237/200 and 129/100, with zero short contrasts
and the positive square-root extreme branch.
The common finite uniform plan randomizes order, sides and one chosen
payment per session; five sessions, eight blocks of ten and four critical
repetitions give 400 carried queries. All preceding activities, W, v, traces,
clocks and causal returned benefit/cost inputs continue. Actual finite
washout/settling pays the complete input/pool/focus/contrast/value/read and
all-rival errors. One original event of mass >.99 closes the stopped box
and supplies all native acts and releases, with requirement .05, rate 1,
deadline 1 and score allowance 10⁻⁵. The horizon 5000001 includes the final
returned payment and no additional output follows query 400. Both compatible
controls have the same supplied presentation. Their actual measurable
protocol laws give χ=.5 the AC,CE,EA majority cycle and χ=.1 three higher-prize
majorities, including EA below .01. Thus the supplied givens do not determine
a cyclic preparation fraction. Prepared calibration is allowed; acquisition,
blank banks, identical complete choice laws, human fit, rarity and the 6/8
selection statistic are not asserted. U: none. The general moving implications
already confirmed in .1/.4/.5 and the other confirmations are retained. -/
@[clause "08.29" 7]
theorem result_08_29_native_controls_L517
    {Ω : Type*} [inst : MeasurableSpace Ω]
    (G : EquationGround Ω Native.Coord) (hG : CompletedEquationGround G) :
    ConstructedControls G hG ∧ Native.cyclicMajority G hG 0 ∧
      ¬ Native.cyclicMajority G hG 1 ∧
      Native.populationFraction G hG (Measure.dirac (0 : Native.Preparation)) ≠
        Native.populationFraction G hG (Measure.dirac (1 : Native.Preparation)) := by
  have hc := Native.classified_controls G hG
  have hd := Native.different_preparation_fractions G hG
  refine ⟨constructed_controls G hG,hc.1,hc.2.1,?_⟩
  rw [hd.1,hd.2]
  norm_num

/-- 08.29.9; ORDER L517. P: Ω, inst, G; E: hG is null completion of
this original ground. The same fully constructed control/event certificate
as .7 is included once; no independent control/noise bill is added. q_AC,
q_CE and q_EA are finite uniform-plan/repetition averages of measurable
actual query-window records, at any retained native index and with all
preceding histories. Failed innovation paths remain in these laws. The
indicator is measurable and PC1.9's population integral equals the measure
of complete specifications with the three strict majority edges. The two
explicit probability preparations δ₀ and δ₁ are supported on the compatible
controls, keep the same Given/Brought presentation and have fractions 1
and 0. No parameter-region volume, assumed classification, empirical minority,
finite-sample equality, independence or fixed cyclic preference is inferred.
U: none; .11 remains a nonasserting scope note. -/
@[clause "08.29" 9]
theorem result_08_29_population_L517
    {Ω : Type*} [inst : MeasurableSpace Ω]
    (G : EquationGround Ω Native.Coord) (hG : CompletedEquationGround G) :
    ConstructedControls G hG ∧ Measurable (Native.cyclicIndicator G hG) ∧
      (∀ μ : Measure Native.Preparation, Native.populationFraction G hG μ =
        μ.real {z | Native.cyclicMajority G hG z}) ∧
      ∃ μ ν : Measure Native.Preparation, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        μ {z | z = 0 ∨ z = 1} = 1 ∧ ν {z | z = 0 ∨ z = 1} = 1 ∧
        Native.populationFraction G hG μ = 1 ∧ Native.populationFraction G hG ν = 0 := by
  refine ⟨constructed_controls G hG,Native.cyclicIndicator_measurable G hG,
    Native.population_integral G hG,Measure.dirac 0,Measure.dirac 1,
    inferInstance,inferInstance,?_,?_,Native.different_preparation_fractions G hG⟩
  · simp
  · simp

/-- 08.29.10; ORDER L517. P: Ω, inst, original ground G; E: hG is the
installed completion restriction. This uses the same finite prepared family,
full carried protocol, actual outputs/returns and one original-innovation
bill as .7/.9. Preparations 2 and 3 have identical printed numeral inputs.
The actual input on numeral content 7 is the strictly positive code
small*(p_high+2*p_low) during every card; the monetary prize code already
enters the common response supports. Numeral pool load, focus, both II and
all III writes are included in the native error bound. The unchanged χ=.5
route retains its actual majority cycle. Preparation 3 instead has the
separately calibrated common additive monetary route C(m,p)=m/100 and χ=0.
Its response calibration is derived from these literal supports and entering
relations, and its actual native acts select the higher prize on all three
critical pairs, giving no cycle. Common additive transitivity follows by
arithmetic; no ranking or successful answer is supplied. This uses the
permitted additive option, not an expected-money claim. The optional source
products 70,76,81,85,88 in forty-eighths are separately checked in Protocol.
Values, attention, gain, clocks and returned inputs continue throughout;
neither a reset nor acquisition of arithmetic from labels nor universal
removal by printing numbers is claimed. U: none. The finite constant-loading
witness does not narrow any confirmed moving implication. -/
@[clause "08.29" 10]
theorem result_08_29_numerals_L517
    {Ω : Type*} [inst : MeasurableSpace Ω]
    (G : EquationGround Ω Native.Coord) (hG : CompletedEquationGround G) :
    ConstructedControls G hG ∧
      (∀ p : Protocol.Plan, Native.presentation 2 p = Native.presentation 3 p) ∧
      (∃ good : Set Ω, MeasurableSet good ∧ 99/100 < G.μ.real good ∧
        ∀ ω ∈ good, ∀ p : Protocol.Plan, ∀ z : Native.Preparation, z = 2 ∨ z = 3 →
          ∀ j : Protocol.Trial, ∀ t ∈ Native.stageWindow j,
            ((Native.experiment G hG z p).supportHistory ω).input t 7 =
              Native.small*Native.numeralSignal p t ∧
            0 < ((Native.experiment G hG z p).supportHistory ω).input t 7) ∧
      Native.cyclicMajority G hG 2 ∧ ¬ Native.cyclicMajority G hG 3 ∧
      (∀ ma pa mb pb : ℝ, Arithmetic.additiveValue mb pb < Arithmetic.additiveValue ma pa ↔ mb < ma) := by
  refine ⟨constructed_controls G hG,fun p ↦ (Native.same_presentations p).2,?_,
    (Native.classified_controls G hG).2.2.1,(Native.classified_controls G hG).2.2.2,
    Arithmetic.additive_comparison⟩
  obtain ⟨good,hm,hp,hgood⟩ := Native.common_event G hG
  exact ⟨good,hm,hp,fun ω hω p z hz j t ht ↦
    Native.actual_numeral G hG z hz p ω (hgood ω hω z p) ht⟩

end
end MindFormal.ChanceControls
