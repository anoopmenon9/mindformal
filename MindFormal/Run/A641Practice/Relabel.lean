import MindFormal.Equations.AssembledDrift

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice.Relabel
noncomputable section
open scoped BigOperators
variable {C T Λ : Type*} {n : ℕ}

/-- A change of content encoding transports both indices of each relation
and every activity, value and trace coordinate. -/
def coordinate (e : C ≃ C) : CoordinateIndex C n T Λ ≃ CoordinateIndex C n T Λ :=
  Equiv.sumCongr (e.prodCongr e) (Equiv.sumCongr e
    (Equiv.sumCongr (e.prodCongr (Equiv.refl _)) (e.prodCongr (Equiv.refl _))))

def state (e : C ≃ C) (s : MindState C n T Λ) : MindState C n T Λ := fun c ↦ s (coordinate e c)

@[simp] theorem coordinate_refl (c : CoordinateIndex C n T Λ) : coordinate (Equiv.refl C) c=c := by
  rcases c with c | (c | (c | c)) <;> rfl

@[simp] theorem state_refl (s : MindState C n T Λ) : state (Equiv.refl C) s=s := by
  funext c
  exact congrArg s (coordinate_refl c)

@[simp] theorem activity (e : C ≃ C) (s : MindState C n T Λ) (i : C) :
    mindActivity (state e s) i=mindActivity s (e i) := rfl
@[simp] theorem relation (e : C ≃ C) (s : MindState C n T Λ) (i j : C) :
    mindRelation (state e s) i j=mindRelation s (e i) (e j) := rfl
@[simp] theorem value (e : C ≃ C) (s : MindState C n T Λ) (i : C) :
    mindValue (state e s) i=mindValue s (e i) := rfl
@[simp] theorem trace (e : C ≃ C) (s : MindState C n T Λ) (i : C) :
    mindTrace (state e s) i=mindTrace s (e i) := rfl

theorem physical (e : C ≃ C) (s : MindState C n T Λ) (hs : PhysicalMindState s) :
    PhysicalMindState (state e s) :=
  ⟨fun i ↦ hs.1 (e i),fun i l ↦ hs.2 (e i) l⟩

variable [Fintype Λ]

theorem presenceRate (e : C ≃ C) (d : MindDriftData C n T Λ) (s : MindState C n T Λ) (i : C) :
    assembledPresenceRate d (state e s) i=assembledPresenceRate d s (e i) := rfl

variable [Fintype C]

/-- Shared III surprise is unchanged, rather than merely bounded, when
the physical primary meanings and their deliveries are fixed. -/
theorem residual (e : C ≃ C) (d : MindDriftData C n T Λ) (s : MindState C n T Λ)
    (u : C → ℝ) (hreward : d.reward (u ∘ e)=d.reward u) (a : T) (b : Fin n) :
    assembledResidual d (u ∘ e) (state e s) a b=assembledResidual d u s a b := by
  unfold assembledResidual
  rw [hreward]
  simp only [presenceRate,trace,value]
  rw [e.sum_comp (fun j ↦ (assembledPresenceRate d s j-d.presence (mindTrace s j)/d.τ a)*mindValue s j b a)]

omit [Fintype Λ] in
theorem inputs (e : C ≃ C) (d : MindDriftData C n T Λ) (s : MindState C n T Λ)
    (u q : C → ℝ) (i : C) :
    assembledInputs d (u ∘ e) (q ∘ e) (state e s) i=assembledInputs d u q s (e i) := by
  unfold assembledInputs rawInput
  simp only [Function.comp_apply,value,trace,relation,activity]
  rw [e.sum_comp (fun j ↦ mindRelation s (e i) j*mindActivity s j)]

omit [Fintype Λ] in
theorem target (e : C ≃ C) (d : MindDriftData C n T Λ) (s : MindState C n T Λ)
    (u q : C → ℝ) (i : C) :
    normalizedTarget d.activity.σ d.activity.g
      (assembledInputs d (u ∘ e) (q ∘ e) (state e s)) i=
    normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) (e i) := by
  simp only [normalizedTarget,pool,inputs]
  rw [e.sum_comp]

/-- Full I--III/D4 equivariance. Both II writers, the self-including pool,
all horizons and value kinds, and the complete shared residual are kept. -/
theorem drift (e : C ≃ C) (d : MindDriftData C n T Λ) (s : MindState C n T Λ)
    (u q : C → ℝ) (hreward : d.reward (u ∘ e)=d.reward u) :
    assembledDrift d (u ∘ e) (q ∘ e) (state e s)=state e (assembledDrift d u q s) := by
  have hδ : assembledResidual d (u ∘ e) (state e s)=assembledResidual d u s := by
    funext a b
    exact residual e d s u hreward a b
  funext c
  rcases c with ⟨i,j⟩ | (i | (⟨i,b,a⟩ | ⟨i,l⟩))
  · change ((_ * _ * (_-∑ k,mindRelation (state e s) i k*mindActivity (state e s) k)+
      _*_*(_-_))*_)=_
    simp only [trace,value,relation,activity,Function.comp_apply,hδ]
    rw [e.sum_comp (fun k ↦ mindRelation s (e i) k*mindActivity s k)]
    rfl
  · change d.activity.ν*(normalizedTarget _ _ _ i-mindActivity (state e s) i)=_
    rw [target,activity]
    rfl
  · change d.presence (mindTrace (state e s) i)*d.η b*
      d.response (assembledResidual d (u ∘ e) (state e s) a) b=_
    rw [trace,hδ]
    rfl
  · rfl

end
end MindFormal.A641Practice.Relabel
