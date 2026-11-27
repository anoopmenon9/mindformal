import MindFormal.Chapters.Ch13.ProspectFields
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.Prospect
noncomputable section
open scoped BigOperators

/-- An identity-response family with every dimension, including scalar value.
The positive rates, delivery, focus drive and nonconstant gain stay present. -/
def dimensionData (n : ℕ) : RationalMind 1 (n+1) Unit Unit
    (CoordinateIndex (Fin 1) (n+1) Unit Unit) where
  horizons := [()]
  rates := [()]
  ν := 1
  σ := 1
  g := 1/10
  β := 1/2
  η := fun _ ↦ 1
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1
  driveInput := 1
  driveFocus := 1
  residue := fun _ ↦ 0
  presence := fun _ ↦ 1
  delivery := fun _ _ ↦ 1
  response := fun b c ↦ if b=c then 1 else 0
  gainFloor := 1
  gainWeight := fun _ _ ↦ 1
  gainCap := 1
  sensed := Finset.univ
  primary := Finset.univ
  attentionActivity := 1
  attentionValue := fun _ _ ↦ 1
  outputActivity := 1
  outputValue := fun _ _ ↦ 1
  outputs := fun _ ↦ true
  awarenessBar := 0
  attentionBar := 1
  actionBar := 1
  pause := fun _ ↦ 1
  loading := fun c j ↦ match c with
    | .inr (.inr (.inr _)) => 0
    | _ => if c=j then 1 else 0
  start := fun _ ↦ 1
  schedule := []

theorem dimensionData_admissible (n : ℕ) : (dimensionData n).Admissible := by
  constructor <;> norm_num [dimensionData]

/-- In each positive dimension an admitted identity response is odd, and
both signs of any simultaneous III teaching direction are available. -/
theorem dimension_family (n : ℕ) :
    ∃ I : EquationInstance 1 (n+1) Unit Unit
        (CoordinateIndex (Fin 1) (n+1) Unit Unit),
      InstanceAdmission I ∧ (∀ z, I.response z=z) ∧
      (∀ (presence : ℝ) (z : Fin (n+1) → ℝ) (b : Fin (n+1)),
        presence*I.η b*I.response (-z) b = -(presence*I.η b*I.response z b)) := by
  let I := (dimensionData n).toInstance (dimensionData_admissible n) 1
  have hi : ∀ z, I.response z=z := by
    intro z; funext b
    simp only [I,RationalMind.toInstance,dimensionData]
    rw [Finset.sum_eq_single b]
    · simp
    · intro c _ hcb; simp [Ne.symm hcb]
    · simp
  refine ⟨I,(dimensionData n).admission (dimensionData_admissible n) (by norm_num),hi,?_⟩
  intro presence z b
  rw [hi,hi]
  simp only [Pi.neg_apply]
  ring

end
end MindFormal.Prospect
