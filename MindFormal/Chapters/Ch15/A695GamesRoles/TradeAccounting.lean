import MindTag
import MindFormal.Run.A695GamesRoles.TradeAccounting

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration A678NativeRoles A595Trade
open CountableScopeRepair.CompleteProjection
open scoped NNReal BigOperators

variable {Ω A J X Bundle : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
  [Fintype A] [Finite J] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

omit [Finite J] in
/-- W1.2: the holdings and times are decoded from the same complete
native encounter record. Repeated time-zero cuts include a trade at zero;
decoding the pre-release record gives the strict-before convention.
The finite parts retain all native III writes and any physical push;
the original innovation increments are not replaced by their means. -/
@[clause "18.22" 1]
theorem result_18_22_1_L697
    (p : Protocol (Ω := Ω) (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (X := X))
    (a : A) (ell : Bundle → Fin (N a) × Fin (n a) × V a → ℝ)
    (holdings : OfferRecord A N n V Λ Unit → ℕ → Bundle)
    (cuts : OfferRecord A N n V Λ Unit → ℕ → ℝ≥0)
    (H : ℝ≥0) (m : ℕ) (ω : Ω)
    (bounded : ∀ j ≤ m, cuts (actualRecord E p ω) j ≤ H) :
    let record := actualRecord E p ω
    let z := holdings record
    let t := cuts record
    let F := fun s z ↦ read E a (valueCoefficients (ell z)) s ω
    let A := fun z s ↦ finitePart E a (valueCoefficients (ell z)) H s ω
    let noise := fun z s ↦ innovation E a (valueCoefficients (ell z)) s ω
    F (t m) (z m) - F (t m) (z 0) =
      (∑ j ∈ Finset.range m, (F (t (j+1)) (z (j+1)) - F (t (j+1)) (z j))) +
      (∑ j ∈ Finset.range m,
        ((A (z j) (t (j+1)) - A (z j) (t j)) -
          (A (z 0) (t (j+1)) - A (z 0) (t j)))) +
      (∑ j ∈ Finset.range m,
        ((noise (z j) (t (j+1)) - noise (z j) (t j)) -
          (noise (z 0) (t (j+1)) - noise (z 0) (t j)))) :=
  native_trade_accounting E p a ell holdings cuts H m ω bounded

end
end MindFormal.A695GamesRoles
