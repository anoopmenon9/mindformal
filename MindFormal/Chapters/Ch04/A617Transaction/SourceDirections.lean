import MindTag
import MindFormal.Run.A617Transaction.SourceDirections
import MindFormal.Example.A617Transaction.SourcePopulation
import MindFormal.Example.A617Transaction.SourceQuery
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.A617Transaction
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A595Trade
open scoped NNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
  {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}

/-- Both directions for finite strength OR repetition comparisons. The
printed complete S4--S7 hypotheses concern the actual native continuation,
its full I/III read, all rivals, earlier acts and carried V release. The
probabilities and the failures of universal monotonicity are conclusions.
The initial ordinary-context law is identical across all tested conditions. -/
@[clause "04.27" 4]
theorem result_04_27_4_L619 {K : Type*} [Preorder K]
    {r : K → ObservedContinuation μ ℱ (Fin N) M n V Λ J}
    {H : K → ℝ≥0} {a : Fin N} {index : K → ℕ} {seen imagined : Fin (M a)}
    {entry deadline ell ν P Z δ d0 dT bx dR : K → ℝ} {θ : Ω → ℝ}
    (C : SourceTests r H a index seen imagined entry deadline ell ν P Z δ d0 dT bx dR θ)
    (law : Measure ℝ) [IsProbabilityMeasure law] [NullSingletonClass law]
    (hθ : HasLaw θ law μ) {i j : K} (hij : i ≤ j) :
    (cdf law (Z i+δ i)+C.failure i+C.failure j < cdf law (Z j-δ j) →
      sourceReportChance r H a index seen entry deadline i <
        sourceReportChance r H a index seen entry deadline j ∧
      ¬Antitone (sourceReportChance r H a index seen entry deadline)) ∧
    (cdf law (Z j+δ j)+C.failure j+C.failure i < cdf law (Z i-δ i) →
      sourceReportChance r H a index seen entry deadline j <
        sourceReportChance r H a index seen entry deadline i ∧
      ¬Monotone (sourceReportChance r H a index seen entry deadline)) :=
  C.counterdirections law hθ hij

/-- S8's two separated finite reference gaps reach actual native reports
precisely under the printed strict S7 margins. These hypotheses contain no
report event, winner or desired probability ordering. -/
@[clause "04.27" 5]
theorem result_04_27_5_L619
    {r : Fin 3 → ObservedContinuation μ ℱ (Fin N) M n V Λ J}
    {H : Fin 3 → ℝ≥0} {a : Fin N} {index : Fin 3 → ℕ} {seen imagined : Fin (M a)}
    {entry deadline ell ν P Z δ d0 dT bx dR : Fin 3 → ℝ} {θ : Ω → ℝ}
    (C : SourceTests r H a index seen imagined entry deadline ell ν P Z δ d0 dT bx dR θ)
    (law : Measure ℝ) [IsProbabilityMeasure law] [NullSingletonClass law]
    (hθ : HasLaw θ law μ)
    (hup : cdf law (Z 0+δ 0)+C.failure 0+C.failure 1 < cdf law (Z 1-δ 1))
    (hdown : cdf law (Z 2+δ 2)+C.failure 2+C.failure 1 < cdf law (Z 1-δ 1)) :
    sourceReportChance r H a index seen entry deadline 0 <
      sourceReportChance r H a index seen entry deadline 1 ∧
    sourceReportChance r H a index seen entry deadline 2 <
      sourceReportChance r H a index seen entry deadline 1 ∧
    ¬Monotone (sourceReportChance r H a index seen entry deadline) ∧
    ¬Antitone (sourceReportChance r H a index seen entry deadline) :=
  C.rise_fall law hθ hup hdown

end
end MindFormal.A617Transaction
