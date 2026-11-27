import MindTag
import MindFormal.Run.A640Standards.MenuLaw
import MindFormal.Tools.A630EncounterLaws.Offset

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A630EncounterLaws
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A640Standards
open NativeRows FiniteDecision MenuGames
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω A J X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
  [Fintype A] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  (p : EncounterProtocol (Ω := Ω) (A := A) (N := N) (n := n)
    (V := V) (Λ := Λ) (X := X))
  (π : Measure X) [IsProbabilityMeasure π]
  {C : A → Type*} [∀ i, Fintype (C i)]
  (decode : (i : A) → Fin (N i) → Option (C i))
  (positive : 0 < (p.marks E π).accepted Prod.fst) (fallback : (i : A) → C i)

/-- OM2.1--2.2: on the same complete native free record, exact original
menu Nash excludes absent/off-menu acts and is equivalent to product
play plus zero unilateral payoff regret. All player-specific menus and
all mixed deviations are retained. No response or invariant is inferred. -/
@[clause "19.15" 2]
theorem result_19_15_2_L631 [∀ i, Nonempty (C i)]
    (u : A → ((i : A) → C i) → ℝ) :
    (p.menuInvalid E π decode ∧ (p.menuLaw E π decode positive fallback).Nash u) ↔
      p.menuInvalid E π decode ∧ (p.menuLaw E π decode positive fallback).Product ∧
        ∀ i, upper ((p.menuLaw E π decode positive fallback).payoff u i)-
          mean ((p.menuLaw E π decode positive fallback).marginal i)
            ((p.menuLaw E π decode positive fallback).payoff u i)=0 := by
  rw [Law.nash_iff]
  rfl

/-- OM2.1: an arbitrary declared response family is tested at the game
payoffs on each player's own menu. Product play and the zero-invalid
mark test are simultaneous conditions; settling adds neither one. -/
@[clause "19.15" 3]
theorem result_19_15_3_L631 (u : A → ((i : A) → C i) → ℝ)
    (Q : (i : A) → (C i → ℝ) → C i → ℝ) :
    (p.menuInvalid E π decode ∧ Quantal (p.menuLaw E π decode positive fallback) u Q) ↔
      p.menuInvalid E π decode ∧ (p.menuLaw E π decode positive fallback).Product ∧
        ∀ i a, (p.menuLaw E π decode positive fallback).marginal i a =
          Q i ((p.menuLaw E π decode positive fallback).payoff u i) a := by
  rw [quantal_iff]

/-- OM2.6: every deterministic recommendation-conditioned deviation
is tested on this same dependent native joint law. No product assumption
or common dummy menu is introduced. Missing marks must be excluded for
an exact original-game label; randomized deviations follow by convexity. -/
@[clause "19.15" 6]
theorem result_19_15_6_L631 (u : A → ((i : A) → C i) → ℝ) :
    (p.menuInvalid E π decode ∧ (p.menuLaw E π decode positive fallback).Correlated u) ↔
      p.menuInvalid E π decode ∧ ∀ i (d : C i → C i),
        0 ≤ ∑ a, (p.menuLaw E π decode positive fallback).gain u i a (d a) := by
  rw [obedience_iff]

end
end MindFormal.A630EncounterLaws
