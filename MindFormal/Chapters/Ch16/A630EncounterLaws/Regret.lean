import MindTag
import MindFormal.Run.A630EncounterLaws.NashCertificate

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A630EncounterLaws
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A640Standards
open NativeRows MenuGames FiniteDecision
open scoped NNReal ENNReal
attribute [local instance] Classical.decEq Classical.propDecidable

/-- OM2.3: independently calibrated payoff-unit acquired means, at the
fixed positive Gaussian response scale, have regret at most twice the
exact best-offset fit plus sigma sqrt(2 log menu-size). All maximizers
and the response law are constructed inside the proof. -/
@[clause "19.15" 9]
theorem result_19_15_9_L631 {C : Type*} [Fintype C] [Nonempty C] [LinearOrder C]
    (learned actual : C → ℝ) {σ : ℝ≥0} (hs : 0 < σ) :
    upper actual-mean (Quantal.response (gaussianErrors σ) learned) actual ≤
      2*fit learned actual+(σ:ℝ)*Real.sqrt (2*Real.log (Fintype.card C)) :=
  gaussian_regret learned actual hs

variable {Ω A J X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
  [Fintype A] [Nonempty A] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)
  (p : EncounterProtocol (Ω:=Ω) (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) (X:=X))
  (π : Measure X) [IsProbabilityMeasure π]
  {C : A → Type*} [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)] [∀ i, LinearOrder (C i)]
  (decode : (i : A) → Fin (N i) → Option (C i))
  (freePositive : 0 < (p.marks E π).accepted Prod.fst)

include freePositive

/-- OM2.4: the complete native free-act error, with missing and off-menu
outcomes included, plus calibrated Gaussian regret below the same game's
separation modulus certifies distance strictly below epsilon to a genuine
Nash law. The printed native error is a separately verified finite or
stationary bill; a finite enclosure is not promoted to an invariant. -/
@[clause "19.15" 11]
theorem result_19_15_11_L631 (S : Law A C) (u : A → ((i : A) → C i) → ℝ)
    (learned : (i : A) → C i → ℝ) (σ : A → ℝ≥0) (positive : ∀ i, 0 < σ i)
    (response : ∀ i, S.marginal i=Quantal.response (gaussianErrors (σ i)) (learned i))
    {ε εR : ℝ}
    (error : MarkError.tv (nativeMenuMass E p π decode)
      (MarkError.push S.productJoint menuEmbed) ≤ εR)
    (separation : ENNReal.ofReal (upper (noiseBill S u learned σ)) <
      Law.regretModulus u (ε-εR)) :
    Probability (nativeMenuMass E p π decode) ∧
      ∃ Q : Law A C, Q.Nash u ∧
        MarkError.tv (nativeMenuMass E p π decode) (MarkError.push Q.joint menuEmbed) < ε :=
  ⟨nativeMenuMass_probability E p π decode freePositive,
    gaussian_nash_certificate S u learned σ positive response _ error separation⟩

/-- OM1's calibrated comparison uses OM2's actual fit, declared Gaussian
scale, game-specific separation and complete native mark error. The
result is a distance-to-Nash certificate on the original menus with
no-act errors retained, rather than an unqualified stationarity label. -/
@[clause "19.13" 18]
theorem result_19_13_18_L631 (S : Law A C) (u : A → ((i : A) → C i) → ℝ)
    (learned : (i : A) → C i → ℝ) (σ : A → ℝ≥0) (positive : ∀ i, 0 < σ i)
    (response : ∀ i, S.marginal i=Quantal.response (gaussianErrors (σ i)) (learned i))
    {ε εR : ℝ}
    (error : MarkError.tv (nativeMenuMass E p π decode)
      (MarkError.push S.productJoint menuEmbed) ≤ εR)
    (separation : ENNReal.ofReal (upper (noiseBill S u learned σ)) <
      Law.regretModulus u (ε-εR)) :
    Probability (nativeMenuMass E p π decode) ∧
      ∃ Q : Law A C, Q.Nash u ∧
        MarkError.tv (nativeMenuMass E p π decode) (MarkError.push Q.joint menuEmbed) < ε :=
  ⟨nativeMenuMass_probability E p π decode freePositive,
    gaussian_nash_certificate S u learned σ positive response _ error separation⟩

end
end MindFormal.A630EncounterLaws
