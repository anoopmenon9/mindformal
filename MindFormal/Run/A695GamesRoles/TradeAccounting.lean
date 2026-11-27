import MindFormal.Run.A695GamesRoles.ValueReads
import MindFormal.Run.A678NativeRoles.Performance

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
theorem native_trade_accounting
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
          (noise (z 0) (t (j+1)) - noise (z 0) (t j)))) := by
  dsimp only
  let record := actualRecord E p ω
  let z := holdings record
  let t := cuts record
  let F := fun s z ↦ read E a (valueCoefficients (ell z)) s ω
  let G := fun s bundle ↦ F s bundle - F s (z 0)
  have he := read_event_accounting G t z m
  have hstep (j : ℕ) (hj : j ∈ Finset.range m) :
      G (t (j+1)) (z j) - G (t j) (z j) =
      ((finitePart E a (valueCoefficients (ell (z j))) H (t (j+1)) ω -
        finitePart E a (valueCoefficients (ell (z j))) H (t j) ω) -
        (finitePart E a (valueCoefficients (ell (z 0))) H (t (j+1)) ω -
        finitePart E a (valueCoefficients (ell (z 0))) H (t j) ω)) +
      ((innovation E a (valueCoefficients (ell (z j))) (t (j+1)) ω -
        innovation E a (valueCoefficients (ell (z j))) (t j) ω) -
        (innovation E a (valueCoefficients (ell (z 0))) (t (j+1)) ω -
        innovation E a (valueCoefficients (ell (z 0))) (t j) ω)) := by
    have hjm := Finset.mem_range.mp hj
    have h0 := accounting E a (valueCoefficients (ell (z j))) H ω
      (bounded j (by omega))
    have h1 := accounting E a (valueCoefficients (ell (z j))) H ω
      (bounded (j+1) (by omega))
    have h2 := accounting E a (valueCoefficients (ell (z 0))) H ω
      (bounded j (by omega))
    have h3 := accounting E a (valueCoefficients (ell (z 0))) H ω
      (bounded (j+1) (by omega))
    dsimp only [G, F]
    linarith
  have he' : F (t m) (z m) - F (t m) (z 0) =
      ∑ j ∈ Finset.range m,
        ((G (t (j+1)) (z j) - G (t j) (z j)) +
          (F (t (j+1)) (z (j+1)) - F (t (j+1)) (z j))) := by
    simpa only [G, sub_self, sub_zero, sub_sub_sub_cancel_right] using he
  rw [he']
  simp_rw [Finset.sum_add_distrib]
  have hs := Finset.sum_congr rfl hstep
  rw [Finset.sum_add_distrib] at hs
  dsimp only [F, z, t, record] at hs ⊢
  linarith

end
end MindFormal.A695GamesRoles
