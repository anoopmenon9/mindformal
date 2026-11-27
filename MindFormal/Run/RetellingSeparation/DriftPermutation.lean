import MindFormal.Equations.ContentPermutation
set_option linter.style.header false
namespace MindFormal.RetellingSeparation
noncomputable section
open ContentPermutation
open scoped BigOperators
variable {C T Λ : Type*} {n : ℕ} [Fintype C] [Fintype Λ]

theorem transported_residual (e : C ≃ C) (d : MindDriftData C n T Λ)
    (u u' : C → ℝ) (hr : d.reward u' = d.reward u) (s : MindState C n T Λ) :
    assembledResidual d u' (state e s)=assembledResidual d u s := by
  rw [ContentPermutation.residual]
  funext a b
  simp only [assembledResidual,hr]

omit [Fintype Λ] in
theorem transported_inputs (e : C ≃ C) (d : MindDriftData C n T Λ)
    (u q u' q' : C → ℝ) (hu : ∀ i, u' i = u (e i)) (hq : ∀ i, q' i = q (e i))
    (s : MindState C n T Λ) :
    assembledInputs d u' q' (state e s)=fun i ↦ assembledInputs d u q s (e i) := by
  funext i
  unfold assembledInputs rawInput
  simp only [ContentPermutation.value,ContentPermutation.trace,
    ContentPermutation.relation,ContentPermutation.activity,hu,hq]
  congr 2
  exact e.sum_comp (fun j : C ↦ mindRelation s (e i) j * mindActivity s j)

/-- Primitive input transport retains every term of both writers and the
moving residual/gain. Its reward equality is proved at the instance's actual
primary channel by each consumer. -/
theorem transported_drift (e : C ≃ C) (d : MindDriftData C n T Λ)
    (u q u' q' : C → ℝ) (hu : ∀ i, u' i = u (e i)) (hq : ∀ i, q' i = q (e i))
    (hr : d.reward u' = d.reward u) (s : MindState C n T Λ) :
    assembledDrift d u' q' (state e s)=state e (assembledDrift d u q s) := by
  have hj := transported_inputs e d u q u' q' hu hq s
  have hres := transported_residual e d u u' hr s
  funext c
  rcases c with ⟨i,j⟩ | (i | (⟨i,b,a⟩ | ⟨i,l⟩))
  · change _ = assembledDrift d u q s (.inl (e i,e j))
    simp only [assembledDrift,Sum.elim_inl,ContentPermutation.trace,
      ContentPermutation.activity,ContentPermutation.relation,ContentPermutation.value,hres,hu,hq]
    rw [e.sum_comp (fun k : C ↦ mindRelation s (e i) k * mindActivity s k)]
  · change _ = assembledDrift d u q s (.inr (.inl (e i)))
    simp only [assembledDrift,Sum.elim_inr,Sum.elim_inl,ContentPermutation.activity,
      hj,normalizedTarget,pool]
    rw [e.sum_comp]
  · change _ = assembledDrift d u q s (.inr (.inr (.inl (e i,b,a))))
    simp only [assembledDrift,Sum.elim_inr,Sum.elim_inl,ContentPermutation.trace,hres]
  · rfl
end
end MindFormal.RetellingSeparation
