import MindFormal.Run.CompanionTransactions.MarkovQuotient
import MindFormal.Run.CompanionTransactions.MarkovAlmostSure
import MindTag

set_option linter.style.header false

namespace MindFormal.CompanionTransactions
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal ENNReal

/-- 17.1.3. For a supplied finite homogeneous quotient certified against
the full original past, actual first marked acceptance has positive
probability exactly when an accepting state is reachable from the given
initial support. The Boolean finite graph procedure decides that question.
The retention premise binds the quotient to the actual native first record,
so competing first marks are never silently searched past. -/
@[clause "17.1" 3]
theorem result_17_1_3
    {Ω A J Q : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
    [Fintype Q] [DecidableEq Q]
    {N n : A → ℕ} {V Λ : A → Type*}
    [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
    (E : NativeExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (w : Fin (N a)) (process : ℕ → Ω → Q) (P : Q → Q → ℝ≥0∞)
    [DecidableRel (fun x y => 0 < P x y)]
    (C : FiniteMarkovCertificate μ (integerPast ℱ) process P)
    (S accept : Finset Q)
    (support : ∀ x, x ∈ S ↔ 0 < μ {ω | process 0 ω = x})
    (retains : ∀ k ω, process k ω ∈ accept ↔
      ω ∈ firstAccepts E.observed k a w) :
    (0 < μ {ω | ∃ k : ℕ, ω ∈ firstAccepts E.observed k a w} ↔
      ∃ x ∈ S, ∃ y ∈ accept, ∃ k, supportPath P k x y) ∧
    (graphDecision (fun x y => 0 < P x y) S accept = true ↔
      0 < μ {ω | ∃ k : ℕ, ω ∈ firstAccepts E.observed k a w}) :=
  native_markov_positive E a w process P C S accept support retains

/-- 17.1.4. Actual acceptance has probability one exactly when every
reachable closed recurrent class is accepting. The complete original past
certifies homogeneity; accepting terminal flags are absorbing. Competing
absorbing marks remain nonaccepting closed classes and therefore prevent
probability one when reachable. The finite Boolean class test is effective
at the supplied decidable support and initial support. -/
@[clause "17.1" 4]
theorem result_17_1_4
    {Ω A J Q : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
    [Fintype Q] [DecidableEq Q]
    {N n : A → ℕ} {V Λ : A → Type*}
    [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
    (E : NativeExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (w : Fin (N a)) (process : ℕ → Ω → Q) (P : Q → Q → ℝ≥0∞)
    [DecidableRel (fun x y => 0 < P x y)]
    (C : FiniteMarkovCertificate μ (integerPast ℱ) process P)
    (S accept : Finset Q)
    (support : ∀ x, x ∈ S ↔ 0 < μ {ω | process 0 ω = x})
    (retains : ∀ k ω, process k ω ∈ accept ↔
      ω ∈ firstAccepts E.observed k a w)
    (closed : SupportClosed P (accept : Set Q))
    (absorbs : ∀ k ω, process k ω ∈ accept → process (k + 1) ω ∈ accept) :
    (μ {ω | ∃ k : ℕ, ω ∈ firstAccepts E.observed k a w} = 1 ↔
      ∀ D : Finset Q, ClosedRecurrentClass P D →
        (∃ x ∈ S, ∃ y ∈ D, ∃ k, supportPath P k x y) → D ⊆ accept) ∧
    (classDecision P S accept = true ↔
      μ {ω | ∃ k : ℕ, ω ∈ firstAccepts E.observed k a w} = 1) :=
  native_markov_almostSure E a w process P C S accept support retains closed absorbs

end
end MindFormal.CompanionTransactions
