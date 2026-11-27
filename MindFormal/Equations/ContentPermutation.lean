import MindFormal.Equations.AssembledDrift
set_option linter.style.header false

namespace MindFormal.ContentPermutation
noncomputable section
open scoped BigOperators
variable {C T Λ : Type*} {n : ℕ} 

/-- Relabel every occurrence of a content, including both relation indices. -/
def coord (e : C ≃ C) : CoordinateIndex C n T Λ ≃ CoordinateIndex C n T Λ :=
  Equiv.sumCongr (Equiv.prodCongr e e)
    (Equiv.sumCongr e (Equiv.sumCongr (Equiv.prodCongr e (Equiv.refl _))
      (Equiv.prodCongr e (Equiv.refl _))))

def state (e : C ≃ C) (s : MindState C n T Λ) : MindState C n T Λ := fun c ↦ s (coord e c)

@[simp] theorem activity (e : C ≃ C) (s : MindState C n T Λ) (i : C) :
    mindActivity (state e s) i = mindActivity s (e i) := rfl
@[simp] theorem relation (e : C ≃ C) (s : MindState C n T Λ) (i j : C) :
    mindRelation (state e s) i j = mindRelation s (e i) (e j) := rfl
@[simp] theorem value (e : C ≃ C) (s : MindState C n T Λ) (i : C) :
    mindValue (state e s) i = mindValue s (e i) := rfl
@[simp] theorem trace (e : C ≃ C) (s : MindState C n T Λ) (i : C) :
    mindTrace (state e s) i = mindTrace s (e i) := rfl

variable [Fintype C] [Fintype Λ]

omit [Fintype Λ] in
theorem prediction (e : C ≃ C) (s : MindState C n T Λ) (i : C) :
    (∑ j, mindRelation (state e s) i j * mindActivity (state e s) j) =
      ∑ j, mindRelation s (e i) j * mindActivity s j := by
  simp only [relation,activity]
  exact e.sum_comp (fun j : C ↦ mindRelation s (e i) j * mindActivity s j)

/-- The full residual is invariant, including the canonical presence
rate. The encountered input stays fixed in this calculation. -/
theorem residual (e : C ≃ C) (d : MindDriftData C n T Λ) (u : C → ℝ)
    (s : MindState C n T Λ) : assembledResidual d u (state e s) = assembledResidual d u s := by
  funext a b
  unfold assembledResidual assembledPresenceRate
  simp only [trace,activity,value]
  congr 1
  simpa only [assembledPresenceRate] using e.sum_comp (fun j : C ↦
    (assembledPresenceRate d s j - d.presence (mindTrace s j) / d.τ a) * mindValue s j b a)

omit [Fintype Λ] in
theorem inputs (e : C ≃ C) (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (hu : ∀ i, u (e i) = u i) (hq : ∀ i, q (e i) = q i) (s : MindState C n T Λ) :
    assembledInputs d u q (state e s) = fun i ↦ assembledInputs d u q s (e i) := by
  funext i
  unfold assembledInputs rawInput
  simp only [value,trace,relation,activity,hu,hq]
  congr 2
  exact e.sum_comp (fun j : C ↦ mindRelation s (e i) j * mindActivity s j)

/-- All I/II/III/D4 coordinates commute with relabeling, when the actual
input and focus treat the exchanged contents equally. No writer is removed. -/
theorem drift (e : C ≃ C) (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (hu : ∀ i, u (e i) = u i) (hq : ∀ i, q (e i) = q i) (s : MindState C n T Λ) :
    assembledDrift d u q (state e s) = state e (assembledDrift d u q s) := by
  have hj := inputs e d u q hu hq s
  have hr := residual e d u s
  funext c
  rcases c with ⟨i,j⟩ | (i | (⟨i,b,a⟩ | ⟨i,l⟩))
  · change _ = assembledDrift d u q s (.inl (e i,e j))
    simp only [assembledDrift,Sum.elim_inl,trace,activity,relation,value,hr,hu,hq]
    rw [e.sum_comp (fun k : C ↦ mindRelation s (e i) k * mindActivity s k)]
  · change _ = assembledDrift d u q s (.inr (.inl (e i)))
    simp only [assembledDrift,Sum.elim_inr,Sum.elim_inl,activity,hj,normalizedTarget,pool]
    rw [e.sum_comp]
  · change _ = assembledDrift d u q s (.inr (.inr (.inl (e i,b,a))))
    simp only [assembledDrift,Sum.elim_inr,Sum.elim_inl,trace,hr]
  · rfl

end
end MindFormal.ContentPermutation
