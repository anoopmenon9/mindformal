import MindTag
import MindFormal.Example.A617Market.Prepared.Outcome

set_option linter.style.header false
set_option linter.style.longLine false
namespace MindFormal.A617Market
noncomputable section
open Set MeasureTheory ReceiptTiming Prepared

/-- 18.27.1--5, L618. P: Q0.2's prepared complete four-content mind,
any finite N>=2 and 0<epsilon<=10^-12 on the original population ground.
C: Q0.5's ONE event, with exact radius 10^-6 and bill 56N exp(-b²/(20epsilon²)),
has every person's assigned-versus-every-other comparison above .68 at 10.
The entering feasible cycle improves each judging coefficient by exactly 1/5.
Actual V uses the assignment at zero and retains it at 10, with causal positive
returned reward; IV focuses at every unit release. Positive unequal III rates,
full II, nonconstant gain, zero-floor activity, all pools and original innovations
remain active. On the declared quantity-linear continuum, the endpoint is
continuous, convex, locally nonsatiated and maximizes every affordable bundle
at equal prices; the assignment clears and has the proved price certificate.
PopulationOutcome exposes all histories and native conclusions, not a supplied
successful certificate. The initial state and linear quantity meaning are the
printed prepared premises, not claims of acquisition or entering equilibrium. -/
theorem result_18_27_1_5_L618 {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (hN : 2 ≤ N) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000000000000)
    (G : EquationGround Ω (Fin N × Source)) (hG : CompletedEquationGround G) :
    ∃ good : Set Ω,MeasurableSet good ∧
      1-56*N*Real.exp (-(noiseRadius^2/(20*ε^2))) ≤ G.μ.real good ∧
      ∀ ω ∈ good,PopulationOutcome hN hε G hG ω :=
  population_outcome hN hε hε1 G hG

/-- 18.27.1, L618. P: Q0.2's prepared complete four-content mind,
any finite N>=2 and 0<epsilon<=10^-12 on the original population ground.
C: Q0.5's ONE event, with exact radius 10^-6 and bill 56N exp(-b²/(20epsilon²)),
has every person's assigned-versus-every-other comparison above .68 at 10.
The entering feasible cycle improves each judging coefficient by exactly 1/5.
Actual V uses the assignment at zero and retains it at 10, with causal positive
returned reward; IV focuses at every unit release. Positive unequal III rates,
full II, nonconstant gain, zero-floor activity, all pools and original innovations
remain active. On the declared quantity-linear continuum, the endpoint is
continuous, convex, locally nonsatiated and maximizes every affordable bundle
at equal prices; the assignment clears and has the proved price certificate.
PopulationOutcome exposes all histories and native conclusions, not a supplied
successful certificate. The initial state and linear quantity meaning are the
printed prepared premises, not claims of acquisition or entering equilibrium.
Selected conclusion: Every assigned comparison beats every represented rival at time ten by more than 0.68. The joint outcome keeps all common-event conclusions. -/
@[clause "18.27" 1]
theorem result_18_27_1_L618 {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (hN : 2 ≤ N) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000000000000)
    (G : EquationGround Ω (Fin N × Source)) (hG : CompletedEquationGround G) :
    ∃ good : Set Ω,MeasurableSet good ∧
      1-56*N*Real.exp (-(noiseRadius^2/(20*ε^2))) ≤ G.μ.real good ∧
      ∀ ω ∈ good,PopulationOutcome hN hε G hG ω :=
  result_18_27_1_5_L618 hN hε hε1 G hG

/-- 18.27.2, L618. P: Q0.2's prepared complete four-content mind,
any finite N>=2 and 0<epsilon<=10^-12 on the original population ground.
C: Q0.5's ONE event, with exact radius 10^-6 and bill 56N exp(-b²/(20epsilon²)),
has every person's assigned-versus-every-other comparison above .68 at 10.
The entering feasible cycle improves each judging coefficient by exactly 1/5.
Actual V uses the assignment at zero and retains it at 10, with causal positive
returned reward; IV focuses at every unit release. Positive unequal III rates,
full II, nonconstant gain, zero-floor activity, all pools and original innovations
remain active. On the declared quantity-linear continuum, the endpoint is
continuous, convex, locally nonsatiated and maximizes every affordable bundle
at equal prices; the assignment clears and has the proved price certificate.
PopulationOutcome exposes all histories and native conclusions, not a supplied
successful certificate. The initial state and linear quantity meaning are the
printed prepared premises, not claims of acquisition or entering equilibrium.
Selected conclusion: The complete population event has the displayed Q0.5 probability bill. The joint outcome keeps all common-event conclusions. -/
@[clause "18.27" 2]
theorem result_18_27_2_L618 {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (hN : 2 ≤ N) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000000000000)
    (G : EquationGround Ω (Fin N × Source)) (hG : CompletedEquationGround G) :
    ∃ good : Set Ω,MeasurableSet good ∧
      1-56*N*Real.exp (-(noiseRadius^2/(20*ε^2))) ≤ G.μ.real good ∧
      ∀ ω ∈ good,PopulationOutcome hN hε G hG ω :=
  result_18_27_1_5_L618 hN hε hε1 G hG

/-- 18.27.3, L618. P: Q0.2's prepared complete four-content mind,
any finite N>=2 and 0<epsilon<=10^-12 on the original population ground.
C: Q0.5's ONE event, with exact radius 10^-6 and bill 56N exp(-b²/(20epsilon²)),
has every person's assigned-versus-every-other comparison above .68 at 10.
The entering feasible cycle improves each judging coefficient by exactly 1/5.
Actual V uses the assignment at zero and retains it at 10, with causal positive
returned reward; IV focuses at every unit release. Positive unequal III rates,
full II, nonconstant gain, zero-floor activity, all pools and original innovations
remain active. On the declared quantity-linear continuum, the endpoint is
continuous, convex, locally nonsatiated and maximizes every affordable bundle
at equal prices; the assignment clears and has the proved price certificate.
PopulationOutcome exposes all histories and native conclusions, not a supplied
successful certificate. The initial state and linear quantity meaning are the
printed prepared premises, not claims of acquisition or entering equilibrium.
Selected conclusion: Every native endpoint act retains the assigned good. The joint outcome keeps all common-event conclusions. -/
@[clause "18.27" 3]
theorem result_18_27_3_L618 {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (hN : 2 ≤ N) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000000000000)
    (G : EquationGround Ω (Fin N × Source)) (hG : CompletedEquationGround G) :
    ∃ good : Set Ω,MeasurableSet good ∧
      1-56*N*Real.exp (-(noiseRadius^2/(20*ε^2))) ≤ G.μ.real good ∧
      ∀ ω ∈ good,PopulationOutcome hN hε G hG ω :=
  result_18_27_1_5_L618 hN hε hε1 G hG

/-- 18.27.4, L618. P: Q0.2's prepared complete four-content mind,
any finite N>=2 and 0<epsilon<=10^-12 on the original population ground.
C: Q0.5's ONE event, with exact radius 10^-6 and bill 56N exp(-b²/(20epsilon²)),
has every person's assigned-versus-every-other comparison above .68 at 10.
The entering feasible cycle improves each judging coefficient by exactly 1/5.
Actual V uses the assignment at zero and retains it at 10, with causal positive
returned reward; IV focuses at every unit release. Positive unequal III rates,
full II, nonconstant gain, zero-floor activity, all pools and original innovations
remain active. On the declared quantity-linear continuum, the endpoint is
continuous, convex, locally nonsatiated and maximizes every affordable bundle
at equal prices; the assignment clears and has the proved price certificate.
PopulationOutcome exposes all histories and native conclusions, not a supplied
successful certificate. The initial state and linear quantity meaning are the
printed prepared premises, not claims of acquisition or entering equilibrium.
Selected conclusion: Equal prices support the endpoint assignment over the complete continuous bundle domain. The joint outcome keeps all common-event conclusions. -/
@[clause "18.27" 4]
theorem result_18_27_4_L618 {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (hN : 2 ≤ N) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000000000000)
    (G : EquationGround Ω (Fin N × Source)) (hG : CompletedEquationGround G) :
    ∃ good : Set Ω,MeasurableSet good ∧
      1-56*N*Real.exp (-(noiseRadius^2/(20*ε^2))) ≤ G.μ.real good ∧
      ∀ ω ∈ good,PopulationOutcome hN hε G hG ω :=
  result_18_27_1_5_L618 hN hε hε1 G hG

/-- 18.27.5, L618. P: Q0.2's prepared complete four-content mind,
any finite N>=2 and 0<epsilon<=10^-12 on the original population ground.
C: Q0.5's ONE event, with exact radius 10^-6 and bill 56N exp(-b²/(20epsilon²)),
has every person's assigned-versus-every-other comparison above .68 at 10.
The entering feasible cycle improves each judging coefficient by exactly 1/5.
Actual V uses the assignment at zero and retains it at 10, with causal positive
returned reward; IV focuses at every unit release. Positive unequal III rates,
full II, nonconstant gain, zero-floor activity, all pools and original innovations
remain active. On the declared quantity-linear continuum, the endpoint is
continuous, convex, locally nonsatiated and maximizes every affordable bundle
at equal prices; the assignment clears and has the proved price certificate.
PopulationOutcome exposes all histories and native conclusions, not a supplied
successful certificate. The initial state and linear quantity meaning are the
printed prepared premises, not claims of acquisition or entering equilibrium.
Selected conclusion: The feasible entering cyclic reassignment strictly Pareto-improves the assigned allocation. The joint outcome keeps all common-event conclusions. -/
@[clause "18.27" 5]
theorem result_18_27_5_L618 {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (hN : 2 ≤ N) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000000000000)
    (G : EquationGround Ω (Fin N × Source)) (hG : CompletedEquationGround G) :
    ∃ good : Set Ω,MeasurableSet good ∧
      1-56*N*Real.exp (-(noiseRadius^2/(20*ε^2))) ≤ G.μ.real good ∧
      ∀ ω ∈ good,PopulationOutcome hN hε G hG ω :=
  result_18_27_1_5_L618 hN hε hε1 G hG

/-- 18.27.6--7, L618. P: the same Q0 native shapes, costs, clocks, initial
state and common source ground, changing only K. C: fair controls (1/25,19/25)
and (1/5,4/5) have the respective constant means 2/5 and 1/2 and strictly greater
primary variance. Constant approval is at most epsilon_run and at least
1-epsilon_run respectively; each fair approval is within epsilon_run of 1/2.
All probabilities concern the constructed full native comparison, simultaneously
over the population. Fair selection may be shared; it is the printed calibration.
The comparison signs are derived from the exact common finite enclosure. -/
theorem result_18_27_6_7_L618 {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (hN : 2 ≤ N) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000000000000)
    (G : EquationGround Ω (Fin N × Source)) (hG : CompletedEquationGround G) :
    ((controlReward 3+controlReward 4)/2=controlReward 1 ∧
      0 < ((controlReward 3-controlReward 1)^2+(controlReward 4-controlReward 1)^2)/2 ∧
      (controlReward 5+controlReward 0)/2=controlReward 2 ∧
      0 < ((controlReward 5-controlReward 2)^2+(controlReward 0-controlReward 2)^2)/2) ∧
    (let δ := 56*N*Real.exp (-(noiseRadius^2/(20*ε^2)));
      G.μ.real (approvalSet hε 1 G hG) ≤ δ ∧
      |fairApprovalProbability hε 3 4 G hG-1/2| ≤ δ ∧
      1-δ ≤ G.μ.real (approvalSet hε 2 G hG) ∧
      |fairApprovalProbability hε 5 0 G hG-1/2| ≤ δ) :=
  ⟨matched_reward_variance,variability_controls hN hε hε1 G hG⟩

/-- 18.27.6, L618. P/H: the prepared native population, its original
source ground and positive noise at most 10^-12, with the calibrated
mean-matched primary control (1/25,19/25). C: its primary variance is
strictly larger, its full native fair approval is within delta of 1/2,
and the constant arm approves with probability at most delta. Under the
strict complete margin delta<1/4, fair approval is strictly higher. All
mental coordinates, outputs and returned inputs remain native. -/
@[clause "18.27" 6]
theorem result_18_27_6_L618 {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (hN : 2 ≤ N) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000000000000)
    (G : EquationGround Ω (Fin N × Source)) (hG : CompletedEquationGround G) :
    (controlReward 3+controlReward 4)/2=controlReward 1 ∧
    0 < ((controlReward 3-controlReward 1)^2+(controlReward 4-controlReward 1)^2)/2 ∧
    (let δ := 56*N*Real.exp (-(noiseRadius^2/(20*ε^2)));
      G.μ.real (approvalSet hε 1 G hG) ≤ δ ∧
      |fairApprovalProbability hε 3 4 G hG-1/2| ≤ δ ∧
      (δ<1/4 → G.μ.real (approvalSet hε 1 G hG)<fairApprovalProbability hε 3 4 G hG)) := by
  obtain ⟨hm,hb⟩ := result_18_27_6_7_L618 hN hε hε1 G hG
  refine ⟨hm.1,hm.2.1,hb.1,hb.2.1,?_⟩
  intro hδ
  have hf := (abs_le.mp hb.2.1).1
  linarith [hb.1]

/-- 18.27.7, L618. P/H: the same prepared native population and original
source ground, with the opposed mean-matched primary control (1/5,4/5).
C: the fair control has strictly larger primary variance, its approval
is within delta of 1/2, and the constant arm approves with probability at
least 1-delta. Under delta<1/4, fair approval is strictly lower. The
comparison uses the same complete finite event and actual native acts. -/
@[clause "18.27" 7]
theorem result_18_27_7_L618 {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (hN : 2 ≤ N) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000000000000)
    (G : EquationGround Ω (Fin N × Source)) (hG : CompletedEquationGround G) :
    (controlReward 5+controlReward 0)/2=controlReward 2 ∧
    0 < ((controlReward 5-controlReward 2)^2+(controlReward 0-controlReward 2)^2)/2 ∧
    (let δ := 56*N*Real.exp (-(noiseRadius^2/(20*ε^2)));
      1-δ ≤ G.μ.real (approvalSet hε 2 G hG) ∧
      |fairApprovalProbability hε 5 0 G hG-1/2| ≤ δ ∧
      (δ<1/4 → fairApprovalProbability hε 5 0 G hG<G.μ.real (approvalSet hε 2 G hG))) := by
  obtain ⟨hm,hb⟩ := result_18_27_6_7_L618 hN hε hε1 G hG
  refine ⟨hm.2.2.1,hm.2.2.2,hb.2.2.1,hb.2.2.2,?_⟩
  intro hδ
  have hf := (abs_le.mp hb.2.2.2).2
  linarith [hb.2.2.1]

end
end MindFormal.A617Market
