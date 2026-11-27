import MindFormal.Run.CompanionTransactions.MarketInterface
import MindFormal.Tools.CompanionTransactions.MarkovLaws

set_option linter.style.header false

namespace MindFormal.CompanionTransactions
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal ENNReal

/-- Integer sampling retains the complete original filtration, including
the world, physical paths and both clocks up to each deadline. -/
def integerPast {Ω : Type*} [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ≥0 mΩ) :
    Filtration ℕ mΩ where
  seq n := ℱ n
  mono' := fun _ _ h ↦ ℱ.mono (by exact_mod_cast h)
  le' n := ℱ.le n

variable {Ω A J Q : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  [Fintype Q] [DecidableEq Q]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- A certified quotient preserves the actual first marked act, rather
than a hand-selected later acceptable act. Its homogeneous law is tested
against the full original past. Positivity and its finite decision follow. -/
theorem native_markov_positive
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
      0 < μ {ω | ∃ k : ℕ, ω ∈ firstAccepts E.observed k a w}) := by
  have he : {ω | ∃ k, process k ω ∈ accept} =
      {ω | ∃ k : ℕ, ω ∈ firstAccepts E.observed k a w} := by
    ext ω
    simp only [Set.mem_ofPred_eq, retains]
  have hd := C.decides_positive S accept support
  rw [he] at hd
  exact ⟨hd.symm.trans (graphDecision_correct P S accept), hd⟩

end
end MindFormal.CompanionTransactions
