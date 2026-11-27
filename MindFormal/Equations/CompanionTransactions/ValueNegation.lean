import MindFormal.Equations.AssembledDrift

set_option linter.style.header false

namespace MindFormal.CompanionTransactions
noncomputable section
open scoped BigOperators
variable {C T Λ : Type*} {n : ℕ}

def negateValues (s : MindState C n T Λ) : MindState C n T Λ
  | .inl ij => s (.inl ij)
  | .inr (.inl i) => s (.inr (.inl i))
  | .inr (.inr (.inl ibt)) => -s (.inr (.inr (.inl ibt)))
  | .inr (.inr (.inr il)) => s (.inr (.inr (.inr il)))

@[simp] theorem negateValues_activity (s : MindState C n T Λ) (i : C) :
    mindActivity (negateValues s) i = mindActivity s i := rfl
@[simp] theorem negateValues_relation (s : MindState C n T Λ) (i j : C) :
    mindRelation (negateValues s) i j = mindRelation s i j := rfl
@[simp] theorem negateValues_trace (s : MindState C n T Λ) (i : C) :
    mindTrace (negateValues s) i = mindTrace s i := rfl
@[simp] theorem negateValues_value (s : MindState C n T Λ) (i : C) :
    mindValue (negateValues s) i = -mindValue s i := rfl

variable [Fintype C] [Fintype Λ]

theorem negateValues_residual (d : MindDriftData C n T Λ) (u : C → ℝ)
    (hu : d.reward u = 0) (s : MindState C n T Λ) :
    assembledResidual d u (negateValues s) = -assembledResidual d u s := by
  funext a b
  simp [assembledResidual, assembledPresenceRate, hu, mul_neg, Finset.sum_neg_distrib]

omit [Fintype Λ] in
theorem negateValues_inputs (d : MindDriftData C n T Λ)
    (evenDrive : ∀ u q v, d.drive u q (-v) = d.drive u q v)
    (u q : C → ℝ) (s : MindState C n T Λ) :
    assembledInputs d u q (negateValues s) = assembledInputs d u q s := by
  funext i
  simp [assembledInputs, rawInput, evenDrive]

/-- Negating all signed values is a full drift symmetry with zero primary
return, an even value dependence of drive, and an odd surprise response.
The gain can retain its full dependence on absolute shared surprise. -/
theorem negateValues_drift (d : MindDriftData C n T Λ)
    (evenDrive : ∀ u q v, d.drive u q (-v) = d.drive u q v)
    (oddResponse : ∀ z, d.response (-z) = -d.response z)
    (u q : C → ℝ) (hu : d.reward u = 0) (s : MindState C n T Λ) :
    assembledDrift d u q (negateValues s) = negateValues (assembledDrift d u q s) := by
  have hr := negateValues_residual d u hu s
  have hi := negateValues_inputs d evenDrive u q s
  have hg : (fun a b ↦ |assembledResidual d u (negateValues s) a b|) =
      (fun a b ↦ |assembledResidual d u s a b|) := by
    simp only [hr, Pi.neg_apply, abs_neg]
  funext c
  rcases c with ⟨i,j⟩ | (i | (⟨i,b,a⟩ | ⟨i,l⟩))
  · simp [assembledDrift, negateValues, hg, evenDrive]
  · simp [assembledDrift, negateValues, hi]
  · change _ = -(assembledDrift d u q s (.inr (.inr (.inl (i,b,a)))))
    simp [assembledDrift, hr, oddResponse, mul_neg]
  · rfl

end
end MindFormal.CompanionTransactions
