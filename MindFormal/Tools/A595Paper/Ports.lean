import MindFormal.Tools.A595Paper.LocalTape

set_option linter.style.header false

/-! A fixed finite repertoire for every local view, plus four reserved
ports. The repertoire depends only on the finite glyph alphabet, never on
the number of registers or instructions placed on the paper. -/
namespace MindFormal.A595Paper
noncomputable section
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Γ : Type*} [Fintype Γ]

def viewCount (Γ : Type*) [Fintype Γ] : ℕ := Fintype.card (View Γ)

def viewPort (v : View Γ) : Fin (viewCount Γ + 4) :=
  ⟨(Fintype.equivFin (View Γ) v).val + 4, by
    have h := (Fintype.equivFin (View Γ) v).isLt
    dsimp only [viewCount]
    omega⟩

def portPattern (i : Fin (viewCount Γ + 4)) : Option (View Γ) :=
  if h : 4 ≤ i.val then
    some ((Fintype.equivFin (View Γ)).symm ⟨i.val - 4, by
      have hi := i.isLt
      dsimp only [viewCount] at hi
      omega⟩)
  else none

@[simp] theorem portPattern_viewPort (v : View Γ) : portPattern (viewPort v) = some v := by
  simp [portPattern, viewPort]

theorem portPattern_eq (i : Fin (viewCount Γ + 4)) (v : View Γ) :
    portPattern i = some v ↔ i = viewPort v := by
  constructor
  · intro h
    unfold portPattern at h
    split_ifs at h with hi
    · have hv := Option.some.inj h
      have he := congrArg (Fintype.equivFin (View Γ)) hv
      simp only [Equiv.apply_symm_apply] at he
      apply Fin.ext
      change i.val = (Fintype.equivFin (View Γ) v).val + 4
      rw [← he]
      dsimp
      omega
  · rintro rfl
    exact portPattern_viewPort v

theorem viewPort_injective : Function.Injective (viewPort (Γ := Γ)) := by
  intro v w h
  have hh := congrArg portPattern h
  simpa only [portPattern_viewPort, Option.some.injEq] using hh

/-- A local transition table belongs to the mind's fixed command projection.
The reserved start command is fixed independently of the paper contents. -/
def portCommand (start : Command Γ) (table : View Γ → Command Γ)
    (i : Fin (viewCount Γ + 4)) : Command Γ :=
  match portPattern i with
  | some v => table v
  | none => start

@[simp] theorem portCommand_viewPort (start : Command Γ) (table : View Γ → Command Γ)
    (v : View Γ) : portCommand start table (viewPort v) = table v := by
  simp [portCommand]

@[simp] theorem portCommand_zero (start : Command Γ) (table : View Γ → Command Γ) :
    portCommand start table 0 = start := by
  simp [portCommand, portPattern]

end
end MindFormal.A595Paper
