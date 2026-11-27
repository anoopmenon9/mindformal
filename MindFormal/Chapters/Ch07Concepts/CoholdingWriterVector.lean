import MindFormal.Chapters.Ch07Concepts.CoholdingRowCalculus
import MindFormal.Chapters.Ch07Concepts.CoholdingHeldFreeze
set_option linter.style.header false

namespace MindFormal.ConceptPreparation
noncomputable section
open Set
open scoped BigOperators
open CoholdingExample

variable {N : ℕ}

def relationRow (s : CoholdingExample.State N) (i : Fin N) : Fin N → ℝ :=
  fun j ↦ mindRelation s i j

theorem relationRow_continuous (i : Fin N) : Continuous (fun s ↦ relationRow s i) := by
  apply continuous_pi
  intro j
  change Continuous (fun s : CoholdingExample.State N ↦ s (.inl (i, j)))
  exact continuous_apply _

def writerVector (P : Parameters) (e : ℝ) (U : Fin N → ℝ)
    (s : CoholdingExample.State N) (i : Fin N) : EuclideanSpace ℝ (Fin N) :=
  euclideanLift (fun j ↦ assembledDrift (coefficients N P e) U 0 s (.inl (i, j)))

theorem writerVector_continuous (P : Parameters) (e : ℝ) (U : Fin N → ℝ) (i : Fin N) :
    Continuous (fun s ↦ writerVector P e U s i) := by
  apply euclideanLift.continuous.comp
  apply continuous_pi
  intro j
  have heq : (fun s : CoholdingExample.State N ↦
      assembledDrift (coefficients N P e) U 0 s (.inl (i, j))) =
      fun s ↦ (P.m : ℝ) * ((1 / 10 : ℝ) * mindTrace s j () *
        (U i - ∑ l, mindRelation s i l * mindActivity s l) +
          (9 / 10 : ℝ) * mindActivity s i * (mindTrace s j () - mindRelation s i j)) := by
    funext s
    exact formation_relation P e U s i j
  rw [heq]
  unfold mindTrace mindRelation mindActivity
  fun_prop

/-- The complete forcing error after freezing activity and presence.
This definition retains the actual row in both writers. -/
def heldForcing (P : Parameters) (e : ℝ) (U a : Fin N → ℝ)
    (s : CoholdingExample.State N) (i : Fin N) : EuclideanSpace ℝ (Fin N) :=
  writerVector P e U s i - heldVector P.m (9 / 10) (U i) (a i) a (relationRow s i)

theorem heldForcing_continuous (P : Parameters) (e : ℝ) (U a : Fin N → ℝ) (i : Fin N) :
    Continuous (fun s ↦ heldForcing P e U a s i) :=
  (writerVector_continuous P e U i).sub
    ((heldVector_continuous P.m (9 / 10) (U i) (a i) a).comp (relationRow_continuous i))

theorem heldForcing_bound (P : Parameters) (e : ℝ) (U a : Fin N → ℝ)
    {s : CoholdingExample.State N} {Ub X K V δ : ℝ} (hX : 0 ≤ X) (hK : 0 ≤ K)
    (hδ : 0 ≤ δ) (hU : ∀ i, |U i| ≤ Ub) (hs : InFormationBox X K V s)
    (ha : ∀ i, a i ∈ Icc 0 X) (hx : ∀ i, |mindActivity s i - a i| ≤ δ)
    (hr : ∀ i, |mindTrace s i () - a i| ≤ δ) (i : Fin N) :
    ‖heldForcing P e U a s i‖ ≤ Real.sqrt N * sourceLW N P Ub X K * δ := by
  have h := held_row_forcing_error P e U hX hK hδ hU hs ha hx hr i
  have heq : heldForcing P e U a s i =
      euclideanLift (fun j ↦ assembledDrift (coefficients N P e) U 0 s (.inl (i, j)) -
        (coholdLoss P.m (9 / 10) (a i) a (relationRow s i) j +
          coholdSource P.m (9 / 10) (U i) (a i) a j)) := by
    rw [heldForcing, writerVector, heldVector, ← map_sub]
    rfl
  rw [heq]
  exact h

end
end MindFormal.ConceptPreparation
