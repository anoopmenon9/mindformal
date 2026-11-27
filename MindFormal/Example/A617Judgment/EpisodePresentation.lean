import MindFormal.Tools.A617Judgment.EpisodeRelabel
import MindFormal.Example.A617Judgment.EpisodeLearnedMatrix
set_option linter.style.header false

/-! N1's evidence and hypothesis ports installed as native contents.
The comparison association is computed from that same clock and occupancy. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Matrix Episodes
open scoped BigOperators
variable {E H : Type*} [Fintype E] [Fintype H] [DecidableEq E] [DecidableEq H]
    {N : ℕ} (R : Table E H) (label : E ⊕ H ≃ Fin N)

def presentationGenerator : Generator (Fin N) := R.generator.relabel label
def presentationOccupancy : Fin N → ℝ := R.occupancy ∘ label.symm

theorem presentation_irreducible : (presentationGenerator R label).Irreducible :=
  R.generator.relabel_irreducible label R.irreducible

theorem presentation_stationary : presentationOccupancy R label ᵥ*
    (presentationGenerator R label).Q = 0 :=
  R.generator.relabel_stationary label R.occupancy R.occupancy_stationary

omit [DecidableEq E] [DecidableEq H] in
theorem presentation_sum : ∑ i, presentationOccupancy R label i = 1 :=
  (label.symm.sum_comp R.occupancy).trans R.occupancy_sum

omit [DecidableEq E] [DecidableEq H] in
theorem presentation_positive (i : Fin N) : 0 < presentationOccupancy R label i :=
  R.occupancy_pos (label.symm i)

def presentationAssociation (A rate : ℝ) (i j : Fin N) : ℝ :=
  A*presentationOccupancy R label j*
    (presentationGenerator R label).resolvent rate j i/presentationOccupancy R label i

theorem presentation_association (A rate : ℝ) (i j : E ⊕ H) :
    presentationAssociation R label A rate (label i) (label j) = R.association A rate i j := by
  unfold presentationAssociation presentationGenerator presentationOccupancy
  rw [R.generator.relabel_resolvent]
  simp only [Function.comp_def,Equiv.symm_apply_apply]
  rfl

theorem presentation_forward {rate : ℝ} (hrate : 0 < rate) (A : ℝ) (e : E) (h : H) :
    presentationAssociation R label A rate (label (.inr h)) (label (.inl e)) =
      A*R.b*R.π e/((rate+R.a)*(rate+R.b))*
        (rate*R.P e h/R.marginal h+R.a*R.b/(rate+R.a+R.b)) := by
  rw [presentation_association]
  exact R.association_forward hrate A e h

theorem presentation_reverse {rate : ℝ} (hrate : 0 < rate) (A : ℝ) (h : H) (e : E) :
    presentationAssociation R label A rate (label (.inl e)) (label (.inr h)) =
      A*R.a*R.marginal h/(rate+R.a+R.b) := by
  rw [presentation_association]
  exact R.association_reverse hrate A h e

end
end MindFormal.A617Judgment.EpisodeFamily
