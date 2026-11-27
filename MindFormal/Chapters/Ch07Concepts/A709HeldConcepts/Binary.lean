import MindFormal.Run.A709HeldConcepts.BinaryRead
import MindFormal.Run.A709HeldConcepts.Presentation
import MindFormal.Run.A709HeldConcepts.AffineRead
import MindFormal.Tools.A709HeldConcepts.AffineBoundary
import MindTag
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A709HeldConcepts
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory A699Shared
open scoped NNReal
attribute [local instance] Classical.propDecidable
variable {Ω A J Z : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- 10.14.4; L711. P: the actual matched TWO-label native held race.
H: equal nonnegative subthreshold starts, positive noise norm/rate/deadline,
independent original innovations through the aperture and actual complete
held targets under the declared action-independent map. C: the prepared
input is identified with that physical map and the positive
arrival denominator is derived; all three bias signs are exactly the
clipped target order. Unconditioned label masses retain no-hit outcomes;
only the displayed ratio conditions on arrival. On the additionally
declared unclipped ReLU branch in the SAME complete positive pool this is
the actual learned raw-input difference. The separate affine-family branch
requires native feature activities a_j+b_j z, unchanged learned rows and
other drives/residues on its domain, and the declared physical input map.
It DERIVES the raw polynomial coefficients from those evaluations, then
both boundary orientations, root/domain membership, an outside root and
all zero-slope degeneracies. No affine encoding follows from spacing,
and the affine premises do not restrict the general binary branch. -/
@[clause "10.14" 4]
theorem result_10_14_4_L711 :
    (∀ (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
      (a : A) (concept : Fin 2 ↪ Fin (N a))
      (P : PreparedRead E a) (presentation : TestPresentation E Z)
      (Q : BinaryComparison E a concept P),
      let p := Q.mass
      let b := 2 * p 1 / (p 0 + p 1) - 1
      P.input = presentation.inputMap 0 presentation.view a ∧
      (0 < p 0 + p 1) ∧
      (0 < b ↔ P.clippedTarget (concept 0) < P.clippedTarget (concept 1)) ∧
      (b = 0 ↔ P.clippedTarget (concept 0) = P.clippedTarget (concept 1)) ∧
      (b < 0 ↔ P.clippedTarget (concept 1) < P.clippedTarget (concept 0)) ∧
      (∀ _U : UnclippedReLU E a concept P,
        (0 < b ↔ 0 < P.raw (concept 1) - P.raw (concept 0)) ∧
        (b = 0 ↔ P.raw (concept 1) - P.raw (concept 0) = 0) ∧
        (b < 0 ↔ P.raw (concept 1) - P.raw (concept 0) < 0))) ∧
    (∀ (E : ℝ → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
      (a : A) (concept : Fin 2 ↪ Fin (N a))
      (P : ∀ z, PreparedRead (E z) a) (D : Set ℝ)
      (inputMap : ℝ≥0 → ℝ → GroupInput A N)
      (_input_binding : ∀ z ∈ D, ∀ t ω, (E z).observed.input t ω = inputMap t z)
      (Q : AffinePreparation E a P D (concept 0) (concept 1))
      (R : ∀ z ∈ D, BinaryComparison (E z) a concept (P z))
      (_unclipped : ∀ z ∈ D, UnclippedReLU (E z) a concept (P z)),
      let b := fun z ↦ if hz : z ∈ D then (R z hz).bias else 0
      (∀ z ∈ D, (P z).input = inputMap 0 z a) ∧
      (∀ z ∈ D, (P z).raw (concept 1) - (P z).raw (concept 0) =
        Q.d0 + Q.d1 * z) ∧
      AffineBoundaryRead D b Q.d0 Q.d1) := by
  constructor
  · intro E a concept P presentation Q p b
    exact ⟨presentation.prepared_input P,
      Q.signs.1, Q.signs.2.1, Q.signs.2.2.1, Q.signs.2.2.2, Q.raw_signs⟩
  · intro E a concept P D inputMap input_binding Q R unclipped b
    have he z (hz : z ∈ D) : b z = (R z hz).bias := by
      dsimp only [b]
      rw [dite_eq_left hz]
    have hp z (hz : z ∈ D) := (R z hz).raw_signs (unclipped z hz)
    have hinput z (hz : z ∈ D) : (P z).input = inputMap 0 z a := by
      obtain ⟨ω, hω⟩ := (P z).initial.exists
      exact hω.2.1.symm.trans (congrFun (input_binding z hz 0 ω) a)
    refine ⟨hinput, fun z hz ↦ Q.raw_difference hz, ?_⟩
    apply affine_boundary_read
    · intro z hz
      rw [he z hz, (hp z hz).1, Q.raw_difference hz]
    · intro z hz
      rw [he z hz, (hp z hz).2.1, Q.raw_difference hz]
    · intro z hz
      rw [he z hz, (hp z hz).2.2, Q.raw_difference hz]

end
end MindFormal.A709HeldConcepts
