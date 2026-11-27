import MindFormal.Run.A641Awareness.ProjectedDrift
import MindFormal.Run.A641Awareness.ObservableMoments

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section
open MeasureTheory GroupsWorld CountableScopeRepair.CompleteProjection
open scoped BigOperators NNReal Topology
attribute [local instance] Classical.decEq

variable {C D T Λ : Type*} {n : ℕ} [Fintype C] [Fintype D] [Fintype T] [Fintype Λ]

def relationWeights (Q : D → C → ℝ) (i : C) (k : D) :
    CoordinateIndex C n T Λ → ℝ
  | .inl (r,j) => if r=i then Q k j else 0
  | .inr _ => 0

omit [Fintype D] in
theorem relationWeights_apply (Q : D → C → ℝ) (i : C) (s : MindState C n T Λ)
    (k : D) :
    linearForm (relationWeights Q i k) s=projectRow Q (mindRelation s i) k := by
  simp [linearForm_apply,relationWeights,Fintype.sum_sum_type,Fintype.sum_prod_type,
    projectRow,mindRelation]

theorem relationSquare_drift (Q : D → C → ℝ) (i : C)
    (d : MindDriftData C n T Λ) (u q : C → ℝ) (s : MindState C n T Λ) :
    (∑ c,stateFirst (projectedSquare (relationWeights Q i)) s c*assembledDrift d u q s c)=
      2*(-d.β*rowGain d u s*mindActivity s i*
        (∑ k,(projectRow Q (mindRelation s i) k)^2)+
        rowGain d u s*fullRowForce d u q s i*
          ∑ k,projectRow Q (mindRelation s i) k*
            projectRow Q (fun j ↦ d.presence (mindTrace s j)) k) := by
  rw [projectedSquare_drift]
  simp_rw [relationWeights_apply]
  change 2*(∑ k,projectRow Q (mindRelation s i) k*
    projectRow Q (fun j ↦ assembledDrift d u q s (.inl (i,j))) k)=_
  simp_rw [projected_writer]
  congr 1
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem relationSquare_qv {J : Type*} [Fintype J]
    (Q : D → C → ℝ) (i : C) (s : MindState C n T Λ)
    (amp : CoordinateIndex C n T Λ → J → ℝ) :
    (1/2:ℝ)*(∑ c,∑ d,stateSecond (projectedSquare (relationWeights Q i)) s c d*
      (∑ source,amp c source*amp d source))=
      ∑ k,∑ source,(∑ j,Q k j*amp (.inl (i,j)) source)^2 := by
  rw [projectedSquare_covariance]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro source _
  congr 1
  simpa only [linearForm_apply,projectRow,mindRelation] using
    relationWeights_apply Q i (fun c ↦ amp c source) k

end
end MindFormal.A641Awareness
