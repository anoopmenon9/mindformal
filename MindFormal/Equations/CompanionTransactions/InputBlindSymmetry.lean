import MindFormal.Equations.ContentPermutation

set_option linter.style.header false

namespace MindFormal.CompanionTransactions
noncomputable section
open ContentPermutation
open scoped BigOperators
variable {C T Λ : Type*} {n : ℕ} [Fintype C] [Fintype Λ]

omit [Fintype Λ] in
theorem input_blind_inputs (e : C ≃ C) (d : MindDriftData C n T Λ)
    (blind : ∀ u u' q v, d.drive u q v = d.drive u' q v)
    (u q : C → ℝ) (hq : ∀ i, q (e i) = q i) (s : MindState C n T Λ) :
    assembledInputs d u q (state e s) = fun i ↦ assembledInputs d u q s (e i) := by
  funext i
  unfold assembledInputs rawInput
  simp only [value,trace,relation,activity,hq]
  rw [blind (u i) (u (e i))]
  congr 2
  exact e.sum_comp (fun j : C ↦ mindRelation s (e i) j * mindActivity s j)

/-- An input-blind drive allows different primary inputs at symmetric
contents. The actual input is retained in the complete shared residual;
both II writers, the full pool and derivative-of-presence remain. -/
theorem input_blind_drift (e : C ≃ C) (d : MindDriftData C n T Λ)
    (blind : ∀ u u' q v, d.drive u q v = d.drive u' q v)
    (u q : C → ℝ) (hq : ∀ i, q (e i) = q i) (s : MindState C n T Λ) :
    assembledDrift d u q (state e s) = state e (assembledDrift d u q s) := by
  have hj := input_blind_inputs e d blind u q hq s
  have hr := residual e d u s
  funext c
  rcases c with ⟨i,j⟩ | (i | (⟨i,b,a⟩ | ⟨i,l⟩))
  · change _ = assembledDrift d u q s (.inl (e i,e j))
    simp only [assembledDrift,Sum.elim_inl,trace,activity,relation,value,hr,hq]
    rw [blind (u i) (u (e i))]
    rw [e.sum_comp (fun k : C ↦ mindRelation s (e i) k * mindActivity s k)]
  · change _ = assembledDrift d u q s (.inr (.inl (e i)))
    simp only [assembledDrift,Sum.elim_inr,Sum.elim_inl,activity,hj,normalizedTarget,pool]
    rw [e.sum_comp]
  · change _ = assembledDrift d u q s (.inr (.inr (.inl (e i,b,a))))
    simp only [assembledDrift,Sum.elim_inr,Sum.elim_inl,trace,hr]
  · rfl

end
end MindFormal.CompanionTransactions
