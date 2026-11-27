import MindFormal.Chapters.Ch17.A686SharedComparison.Derivative
import MindFormal.Chapters.Ch17.A686SharedComparison.PayoffTests

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A686SharedComparison
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A640Standards.NativeRows A640SharedReports
open scoped NNReal ENNReal

/-- The score convention is declared before comparing the three native
protocols; all scored distributions use the same task units. -/
inductive ScoreConvention
  | loss
  | payoff

def scoreAdvantage (direction : ScoreConvention) (mixed homogeneous : ℝ) : Prop :=
  match direction with
  | .loss => mixed < homogeneous
  | .payoff => homogeneous < mixed

def referenceGap (direction : ScoreConvention) (mixed homogeneous : ℝ) : ℝ :=
  match direction with
  | .loss => homogeneous - mixed
  | .payoff => mixed - homogeneous

/-- Complete protocol facts, including actual source identification,
scored pushforward, ratio and physical encounter sequence limit. The named
conditional branches below are full formulas, not opaque theorem tokens. -/
def SettledConclusion {D : NativeSetting} (S : ScoredProtocol D)
    (Q : S.EncounterSequence) : Prop :=
  ((D.μ.map S.p.enter) ⊗ₘ S.p.kernel S.E = D.μ.map (fun ω ↦ (S.p.enter ω,
    S.E.observed.offerRecord S.p.entry S.p.exit (fun _ ↦ ())
      S.p.entryBefore S.p.deadlineClosed ω))) ∧
  S.scoredLaw = (cond (S.p.kernel S.E ∘ₘ S.π) (recordFree S.p)).map S.score ∧
  IsProbabilityMeasure S.scoredLaw ∧
  S.q = (∫ z, z ∂S.scoredLaw) ∧
  S.q = KernelPoisson.freeRatio S.π (scoreRow S.E S.p S.score) (freeRow S.E S.p) ∧
  0 < S.markedLaw.real (recordFree S.p) ∧
  (∀ n (f : D.Record → ℝ), Measurable f → ∀ C : ℝ, (∀ r, ‖f r‖ ≤ C) →
    D.μ[fun ω ↦ f (Q.actualRecord n ω) | Q.past n] =ᵐ[D.μ]
      fun ω ↦ ∫ r, f r ∂S.p.kernel S.E ((Q.protocol n).enter ω)) ∧
  (∀ n, Q.entering n = MinorizedInvariant.iterate (S.p.transition S.E) (Q.entering 0) n) ∧
  Filter.Tendsto
    (fun n ↦ ∫ z, z ∂(cond (D.μ.map (Q.actualRecord n)) (recordFree S.p)).map S.score)
    Filter.atTop (nhds S.q) ∧
  (∀ (ζ : ℕ → Measure D.X) [∀ n, IsProbabilityMeasure (ζ n)],
    Filter.Tendsto (fun n ↦ Page.totalVariation (ζ n) S.π) Filter.atTop (nhds 0) →
      Filter.Tendsto
        (fun n ↦ ∫ z, z ∂(cond (S.p.kernel S.E ∘ₘ ζ n) (recordFree S.p)).map S.score)
        Filter.atTop (nhds S.q)) ∧
  S.BlockConclusion ∧ S.ResponseConclusion ∧ DifferentiableConclusion D ∧ PayoffConclusion S

theorem settled_conclusion {D : NativeSetting} (S : ScoredProtocol D) (Q : S.EncounterSequence)
    (converges : VaryingProbability.ReadsTendsto Q.entering S.π Filter.atTop) :
    SettledConclusion S Q := by
  refine ⟨S.actual_joint, rfl, inferInstance, rfl, S.actual_ratio, ?_, Q.predictive, Q.entering_iterate,
    Q.actual_score_limit converges, ?_, S.block_conclusion, S.response_conclusion,
    differentiable_conclusion D, payoff_conclusion S⟩
  · rw [S.free_mass]
    exact S.positive_free
  · intro ζ hζ htv
    exact S.score_limit ζ (reads_of_tv ζ S.π htv)

/-- P: three actually specified complete native protocols, mixed k and
homogeneous 0,N, possibly with different groups and retained carriers.
Each scored law is exactly the pushforward of its own free-conditioned
full OfferRecord law by its declared bounded measurable task score; the
score includes the target, omissions, duration and actual delivery costs
as specified by that instrument. The record retains all native W/x/v/r,
original finite Brownian sources, both writers, all III kinds, clocks,
pulses, actual acts and strict-past returned inputs. H: each supplied actual
invariant, positive free mass, complete protocol sufficiency and complete
encounter bounded-read convergence (in particular TV convergence suffices);
each actual/reference pair supplies its own uniform full transition/mark
errors, reference one-step minorization 0<χ≤1, two invariant probabilities
and both free masses≥d>0. No target winner, score discrepancy or desired
stationary law is an extra premise. Steps: none.
C: one assembly gives the actual source/full-mark/scored laws, OM1.1 ratios
and actual physical encounter score limits for all three protocols. General
convergence adds no minorization; a separately conditional block branch
constructs/identifies the invariant and convergence. Signed same-state
response retains direct mark change, free reweighting and the future Poisson
term; OM1.4 is conditional on exactly its bounded measurable uniform
row/kernel derivatives and convergence holds. Different carriers are compared
only through their real scored laws. Each error charge is derived internally:
Δ=min(1,εP/χ+εK), e=min(1,2Δ/d), charge=the actual score oscillation times e.
A mixed advantage in the convention fixed before comparing transfers only
when each reference gap pays BOTH protocol charges. Declared equilibrium
labels additionally pass 19.15 on these same native free acts and actual
feedback channels, including zero missing-menu mass, product play and every
mixed deviation where required. Ties, reversed signs, vector scalarization,
productive selection and universal composition signs receive no extra claim;
a finite teaching certificate supplies no uniform stationary error hold. -/
@[clause "19.28" 37]
theorem result_19_28_37_L687
    {D D₀ DN : NativeSetting}
    (mixed : ScoredProtocol D) (homogeneous₀ : ScoredProtocol D₀) (homogeneousN : ScoredProtocol DN)
    (Q : mixed.EncounterSequence) (Q₀ : homogeneous₀.EncounterSequence)
    (QN : homogeneousN.EncounterSequence)
    (converges : VaryingProbability.ReadsTendsto Q.entering mixed.π Filter.atTop)
    (converges₀ : VaryingProbability.ReadsTendsto Q₀.entering homogeneous₀.π Filter.atTop)
    (convergesN : VaryingProbability.ReadsTendsto QN.entering homogeneousN.π Filter.atTop)
    (direction : ScoreConvention) :
    SettledConclusion mixed Q ∧ SettledConclusion homogeneous₀ Q₀ ∧ SettledConclusion homogeneousN QN ∧
    ∀ (R : ReferenceComparison mixed) (R₀ : ReferenceComparison homogeneous₀)
      (RN : ReferenceComparison homogeneousN),
    R.ErrorConclusion ∧ R₀.ErrorConclusion ∧ RN.ErrorConclusion ∧
    ((R.charge + R₀.charge < referenceGap direction R.q R₀.q ∧
      R.charge + RN.charge < referenceGap direction R.q RN.q) →
        scoreAdvantage direction mixed.q homogeneous₀.q ∧
        scoreAdvantage direction mixed.q homogeneousN.q) := by
  refine ⟨settled_conclusion mixed Q converges,
    settled_conclusion homogeneous₀ Q₀ converges₀,
    settled_conclusion homogeneousN QN convergesN, ?_⟩
  intro R R₀ RN
  have h := R.error_conclusion
  have h₀ := R₀.error_conclusion
  have hN := RN.error_conclusion
  refine ⟨h, h₀, hN, ?_⟩
  intro gaps
  cases direction with
  | loss => exact ⟨result_19_28_37_gap_L642 h.2.2 h₀.2.2 gaps.1,
      result_19_28_37_gap_L642 h.2.2 hN.2.2 gaps.2⟩
  | payoff =>
    have g₀ : R₀.charge + R.charge < R.q - R₀.q := by
      simpa only [referenceGap, add_comm] using gaps.1
    have gN : RN.charge + R.charge < R.q - RN.q := by
      simpa only [referenceGap, add_comm] using gaps.2
    exact ⟨result_19_28_37_gap_L642 h₀.2.2 h.2.2 g₀,
      result_19_28_37_gap_L642 hN.2.2 h.2.2 gN⟩

end
end MindFormal.A686SharedComparison
