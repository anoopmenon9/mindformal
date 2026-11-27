import MindFormal.Example.LeadConfidence.DecisionBox
set_option linter.style.header false
set_option linter.style.longLine false
namespace MindFormal.LeadConfidence
noncomputable section
open scoped BigOperators
variable {N n : ℕ} {T Λ J : Type*}

/-- The numbered source innovations: every writer and every activity,
with the two answer rows read as residuals. -/
abbrev InnovationIndex (N n : ℕ) (T : Type*) := WriterIndex N n T ⊕ Fin N

def innovationCoord : InnovationIndex N n T → CoordinateIndex (Fin N) n T Λ :=
  Sum.elim writerCoord (fun i ↦ .inr (.inl i))

def contrastLoading [DecidableEq J] (fav riv : Fin N) (j : J) (υ : ℝ) :
    InnovationIndex N n T → J → ℝ :=
  Sum.elim (fun _ _ ↦ 0)
    (fun i k ↦ if k=j then (if i=fav then υ else if i=riv then -υ else 0) else 0)

theorem contrast_sum [Fintype J] [DecidableEq J] (fav riv : Fin N) (j : J) (υ : ℝ)
    (z : J → ℝ) (i : Fin N) :
    (∑ k, contrastLoading (n := n) (T := T) fav riv j υ (.inr i) k*z k)=
      (if i=fav then υ else if i=riv then -υ else 0)*z j := by
  simp [contrastLoading,ite_mul]

theorem contrast_sum_writer [Fintype J] [DecidableEq J] (fav riv : Fin N) (j : J) (υ : ℝ)
    (z : J → ℝ) (c : WriterIndex N n T) :
    (∑ k, contrastLoading fav riv j υ (.inl c) k*z k)=0 := by
  simp [contrastLoading]

end
end MindFormal.LeadConfidence
