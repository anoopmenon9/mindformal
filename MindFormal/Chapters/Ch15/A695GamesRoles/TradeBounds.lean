import MindTag
import MindFormal.Run.A695GamesRoles.TradeBounds
import MindFormal.Tools.SequentialEvents

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration A595Trade A678NativeRoles
open CountableScopeRepair.CompleteProjection
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω A J X Bundle : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
  [Fintype A] [Finite J] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  (p : Protocol (Ω := Ω) (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (X := X))


/-- Complete W1.4 finite predictable holdings bounds, on one common event.
The full original Brownian bracket includes all cross terms and each
original coordinate; the pathwise accounting retains the entire III writer.
Each trader is assessed in the declared own units, without independence. -/
@[clause "18.22" 2]
theorem result_18_22_2_L697 {K : Type*} [Fintype K]
    (member : K → A)
    (ell : (k : K) → Bundle → Fin (N (member k)) × Fin (n (member k)) × V (member k) → ℝ)
    (H : ℝ≥0) (m : K → ℕ)
    (D : (k : K) → NativeTradePlan E p (member k) (ell k) H (m k))
    (Γlo Γhi Dlo Dhi b variance : K → ℝ)
    (hb : ∀ k, 0 < b k) (hV : ∀ k, 0 ≤ variance k)
    (enclosure : Set Ω) (hm : MeasurableSet enclosure) {failure : ℝ}
    (mass : 1-failure ≤ μ.real enclosure)
    (hΓ : ∀ ω ∈ enclosure, ∀ k, Γlo k ≤ (D k).instant ω ∧ (D k).instant ω ≤ Γhi k)
    (hD : ∀ ω ∈ enclosure, ∀ k, Dlo k ≤ (D k).drift ω ∧ (D k).drift ω ≤ Dhi k)
    (energy : ∀ ω ∈ enclosure, ∀ k, (D k).energy ω ≤ ENNReal.ofReal (variance k)) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ enclosure ∧
      1-min 1 (failure+∑ k, CountableScopeRepair.rowPrice (b k) (variance k)) ≤ μ.real good ∧
      ∀ ω ∈ good, ∀ k,
        (Γlo k+Dlo k-b k ≤ (D k).gain ω ∧ (D k).gain ω ≤ Γhi k+Dhi k+b k) ∧
        (0 < Γlo k+Dlo k-b k → 0 < (D k).gain ω) ∧
        (Γhi k+Dhi k+b k < 0 → (D k).gain ω < 0) :=
  native_trade_signed_bounds E p member ell H m D Γlo Γhi Dlo Dhi b variance hb hV enclosure hm mass hΓ hD energy

end
end MindFormal.A695GamesRoles
