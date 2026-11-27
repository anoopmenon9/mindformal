import MindFormal.Equations.AdmittedMind
import MindFormal.Equations.Writing
set_option linter.style.header false

/-! Matched-state partials of the actual coefficients. `J` is unrestricted:
no finite-source solver or finite-source admission wrapper is used. A state
may be the value of any given complete native history at its original sample
and time; none of these pointwise calculations changes its loading. -/
namespace MindFormal.MarketResponseCalculus
noncomputable section
open scoped BigOperators NNReal
open Set
attribute [local instance] Classical.decEq

variable {N n : ℕ} {T Λ J : Type*} [Fintype Λ]

def driveVector (I : EquationInstance N n T Λ J) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) : Fin N → ℝ :=
  fun i ↦ I.drive (u i) (q i) (mindValue s i)

def rowWriter (I : EquationInstance N n T Λ J) (u : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (e : Fin N → ℝ) (i j : Fin N) : ℝ :=
  ((1 - I.β) * I.presence (mindTrace s j) *
      (e i - ∑ k, mindRelation s i k * mindActivity s k) +
    I.β * mindActivity s i * (I.presence (mindTrace s j) - mindRelation s i j)) *
    I.gain (fun a b ↦ |assembledResidual I.drift u s a b|)

theorem actual_row (I : EquationInstance N n T Λ J) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i j : Fin N) :
    assembledDrift I.drift u q s (.inl (i,j)) = rowWriter I u s (driveVector I u q s) i j := rfl

theorem receiver_drive_difference (I : EquationInstance N n T Λ J) (u : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (e : Fin N → ℝ) (i j : Fin N) (de : ℝ) :
    rowWriter I u s (Function.update e i (e i + de)) i j - rowWriter I u s e i j =
      (1 - I.β) * I.gain (fun a b ↦ |assembledResidual I.drift u s a b|) *
        I.presence (mindTrace s j) * de := by
  simp only [rowWriter, Function.update_self]
  ring

theorem rate_difference (I : EquationInstance N n T Λ J) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i : Fin N) (b : Fin n) (a : T) (eta : ℝ) :
    assembledDrift ({I with η := Function.update I.η b eta}).drift u q s
        (.inr (.inr (.inl (i,b,a)))) -
      assembledDrift I.drift u q s (.inr (.inr (.inl (i,b,a)))) =
      I.presence (mindTrace s i) * (eta - I.η b) *
        I.response (assembledResidual I.drift u s a) b := by
  have hres : assembledResidual ({I with η := Function.update I.η b eta}).drift u s a =
      assembledResidual I.drift u s a := by
    funext k
    rfl
  simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl, EquationInstance.drift,
    Function.update_self]
  change I.presence (mindTrace s i) * eta *
      I.response (assembledResidual ({I with η := Function.update I.η b eta}).drift u s a) b -
      I.presence (mindTrace s i) * I.η b * I.response (assembledResidual I.drift u s a) b =
      I.presence (mindTrace s i) * (eta - I.η b) * I.response (assembledResidual I.drift u s a) b
  rw [hres]
  ring

theorem rate_scale (I : EquationInstance N n T Λ J) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i : Fin N) (b : Fin n) (a : T)
    (eta : ℝ) (hold : I.η b ≠ 0) :
    assembledDrift ({I with η := Function.update I.η b eta}).drift u q s
      (.inr (.inr (.inl (i,b,a)))) =
      (eta / I.η b) * assembledDrift I.drift u q s (.inr (.inr (.inl (i,b,a)))) := by
  have hres : assembledResidual ({I with η := Function.update I.η b eta}).drift u s a =
      assembledResidual I.drift u s a := by
    funext k
    rfl
  simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl, EquationInstance.drift,
    Function.update_self]
  change I.presence (mindTrace s i) * eta *
      I.response (assembledResidual ({I with η := Function.update I.η b eta}).drift u s a) b =
      (eta / I.η b) * (I.presence (mindTrace s i) * I.η b *
        I.response (assembledResidual I.drift u s a) b)
  rw [hres]
  field_simp [hold]

omit [Fintype Λ] in
def withBank (s : MindState (Fin N) n T Λ) (i : Fin N) (v : Fin n → T → ℝ) :
    MindState (Fin N) n T Λ :=
  Sum.elim (fun ij ↦ s (.inl ij))
    (Sum.elim (fun j ↦ s (.inr (.inl j)))
      (Sum.elim (fun jba ↦ if jba.1 = i then v jba.2.1 jba.2.2
        else s (.inr (.inr (.inl jba)))) (fun jl ↦ s (.inr (.inr (.inr jl))))))

omit [Fintype Λ] in
theorem bank_projections (s : MindState (Fin N) n T Λ) (i : Fin N) (v : Fin n → T → ℝ) :
    mindActivity (withBank s i v) = mindActivity s ∧
      mindRelation (withBank s i v) = mindRelation s ∧
      mindTrace (withBank s i v) = mindTrace s ∧
      mindValue (withBank s i v) i = v ∧
      ∀ j, j ≠ i → mindValue (withBank s i v) j = mindValue s j := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · funext b a
    simp [withBank, mindValue]
  · intro j hji
    funext b a
    simp [withBank, mindValue, hji]

omit [Fintype Λ] in
def readBank (f : NativeReadState n T → ℝ) (x : ℝ≥0) (v : Fin n → T → ℝ) : ℝ :=
  f ⟨(x,v), x.coe_nonneg⟩

omit [Fintype Λ] in
theorem oriented_read (f : NativeReadState n T → ℝ) (hf : ReadValueMonotone f)
    (b : Fin n) (a : T) :
    (∀ x : ℝ≥0, ∀ v r r', r ≤ r' →
      readBank f x (Function.update v b (Function.update (v b) a r)) ≤
        readBank f x (Function.update v b (Function.update (v b) a r'))) ∨
    (∀ x : ℝ≥0, ∀ v r r', r ≤ r' →
      readBank f x (Function.update v b (Function.update (v b) a r')) ≤
        readBank f x (Function.update v b (Function.update (v b) a r))) := by
  rcases hf b a with h | h
  · exact Or.inl (fun x v _ _ hrr ↦ h x v hrr)
  · exact Or.inr (fun x v _ _ hrr ↦ h x v hrr)

omit [Fintype Λ] in
theorem read_bank_is_actual (f : NativeReadState n T → ℝ)
    (s : MindState (Fin N) n T Λ) (i : Fin N) (v : Fin n → T → ℝ)
    (hx : 0 ≤ mindActivity s i) :
    f ⟨(mindActivity (withBank s i v) i, mindValue (withBank s i v) i), hx⟩ =
      readBank f ⟨mindActivity s i,hx⟩ v := by
  change f ⟨(mindActivity s i, mindValue (withBank s i v) i), hx⟩ = _
  rw [(bank_projections s i v).2.2.2.1]
  rfl

omit [Fintype Λ] in
theorem magnitude_drive (I : EquationInstance N n T Λ J)
    (hD : ∀ u, 0 ≤ u → ∀ q ∈ ({0,1} : Set ℝ), ∀ v w,
      (∀ b a, |v b a| ≤ |w b a|) → I.drive u q v ≤ I.drive u q w)
    (s : MindState (Fin N) n T Λ) (u q : Fin N → ℝ) (i : Fin N)
    (hu : 0 ≤ u i) (hq : q i ∈ ({0,1} : Set ℝ)) (w : Fin n → T → ℝ)
    (hw : ∀ b a, |mindValue s i b a| ≤ |w b a|) :
    driveVector I u q s i ≤ I.drive (u i) (q i) w ∧
      driveVector I u q (withBank s i w) =
        Function.update (driveVector I u q s) i (I.drive (u i) (q i) w) := by
  refine ⟨hD (u i) hu (q i) hq _ _ hw, ?_⟩
  funext j
  by_cases hji : j = i
  · subst j
    simp only [driveVector, (bank_projections s i w).2.2.2.1, Function.update_self]
  · simp only [driveVector, (bank_projections s i w).2.2.2.2 j hji, Function.update_of_ne hji]

end
end MindFormal.MarketResponseCalculus
