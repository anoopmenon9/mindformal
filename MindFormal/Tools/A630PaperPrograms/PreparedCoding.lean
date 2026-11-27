import MindFormal.Tools.A595Paper.Ports

set_option linter.style.header false

namespace MindFormal.A630PaperPrograms
noncomputable section
open A595Paper
attribute [local instance] Classical.decEq

/-- A concrete content carries its prepared percept/motor association.
The ordinal only distinguishes the finitely many reserved start ports. -/
structure PerceptMotor (Γ : Type*) [Fintype Γ] where
  name : Fin (viewCount Γ + 4)
  pattern : Option (View Γ)
  command : Command Γ

/-- These two physical projection rules do not inspect a local table,
program description, remote paper or elapsed step count. -/
def perceptProjection {Γ : Type*} [Fintype Γ] (c : PerceptMotor Γ) : Option (View Γ) := c.pattern
def motorProjection {Γ : Type*} [Fintype Γ] (c : PerceptMotor Γ) : Command Γ := c.command

def PreparedContent {Γ : Type*} [Fintype Γ]
    (start : Command Γ) (table : View Γ → Command Γ) :=
  {c : PerceptMotor Γ // c.pattern = portPattern c.name ∧
    c.command = portCommand start table c.name}

def preparedEquiv {Γ : Type*} [Fintype Γ]
    (start : Command Γ) (table : View Γ → Command Γ) :
    Fin (viewCount Γ + 4) ≃ PreparedContent start table where
  toFun i := ⟨⟨i, portPattern i, portCommand start table i⟩, rfl, rfl⟩
  invFun c := c.val.name
  left_inv _ := rfl
  right_inv c := by
    apply Subtype.ext
    rcases c with ⟨⟨name, pattern, command⟩, hp, hc⟩
    simp only at hp hc
    cases hp
    cases hc
    rfl

instance preparedFintype {Γ : Type*} [Fintype Γ]
    (start : Command Γ) (table : View Γ → Command Γ) : Fintype (PreparedContent start table) :=
  Fintype.ofEquiv _ (preparedEquiv start table)

/-- All recognition/motor association is explicit fixed finite data in
the chosen contents. Changing the interpreted program changes neither
this graph nor either physical projection rule. The four reserved ports
are charged in N, rather than silently omitted from the resource count. -/
theorem prepared_coding {Γ : Type*} [Fintype Γ]
    (start : Command Γ) (table : View Γ → Command Γ) :
    Fintype.card (PreparedContent start table) = viewCount Γ + 4 ∧
    (∀ i, perceptProjection ((preparedEquiv start table i).val) = portPattern i) ∧
    (∀ i, motorProjection ((preparedEquiv start table i).val) = portCommand start table i) := by
  exact ⟨(Fintype.card_congr (preparedEquiv start table)).symm.trans (Fintype.card_fin _),
    fun _ ↦ rfl, fun _ ↦ rfl⟩

end
end MindFormal.A630PaperPrograms
