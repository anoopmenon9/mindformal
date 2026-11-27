import MindFormal.Run.A641Awareness.MeanRows

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A641Awareness
noncomputable section
open GivenCompleteHistory
open scoped BigOperators

def projectRow {C D : Type*} [Fintype C] (Q : D → C → ℝ) (w : C → ℝ) (d : D) : ℝ :=
  ∑ j,Q d j*w j

def fullRowForce {C T Λ : Type*} {n : ℕ} [Fintype C] (d : MindDriftData C n T Λ)
    (u q : C → ℝ) (s : MindState C n T Λ) (i : C) : ℝ :=
  (1-d.β)*(d.drive (u i) (q i) (mindValue s i)-
    ∑ j,mindRelation s i j*mindActivity s j)+d.β*mindActivity s i

/-- Applying any fixed linear projection to the literal complete II row
retains its full prediction error, actual surprise gain and receiving dose.
Orthogonal projections are a special case; no held coefficient is used. -/
theorem projected_writer {C D T Λ : Type*} {n : ℕ} [Fintype C] [Fintype Λ]
    (d : MindDriftData C n T Λ) (u q : C → ℝ) (s : MindState C n T Λ)
    (Q : D → C → ℝ) (i : C) (k : D) :
    projectRow Q (fun j ↦ assembledDrift d u q s (.inl (i,j))) k =
      -d.β*rowGain d u s*mindActivity s i*projectRow Q (mindRelation s i) k+
        rowGain d u s*fullRowForce d u q s i*
          projectRow Q (fun j ↦ d.presence (mindTrace s j)) k := by
  unfold projectRow
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [assembledDrift,Sum.elim_inl,rowGain,fullRowForce]
  ring

end
end MindFormal.A641Awareness
