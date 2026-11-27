import MindFormal.Equations.AssembledDrift
set_option linter.style.header false

namespace MindFormal
noncomputable section
open scoped BigOperators
variable {C T Λ : Type*} [Fintype C] [Fintype Λ] {n : ℕ}

def rowGain (d : MindDriftData C n T Λ) (u : C → ℝ) (s : MindState C n T Λ) : ℝ :=
  d.gain (fun a b ↦ |assembledResidual d u s a b|)

/-- Equation II projected onto a fixed row functional. The common loss
is β M xᵢ; every competing column remains inside the prediction error. -/
theorem projected_writer_drift (d : MindDriftData C n T Λ) (u q b : C → ℝ)
    (s : MindState C n T Λ) (i : C) :
    (∑ j, b j * assembledDrift d u q s (.inl (i,j))) =
      rowGain d u s * ((1-d.β) *
        (d.drive (u i) (q i) (mindValue s i) - ∑ j, mindRelation s i j * mindActivity s j) +
        d.β * mindActivity s i) * (∑ j, b j * d.presence (mindTrace s j)) -
      (d.β * rowGain d u s * mindActivity s i) * (∑ j, b j * mindRelation s i j) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [assembledDrift, Sum.elim_inl, rowGain]
  ring

namespace ProjectedWriter

/-- 23.10: translate only the relation array of a physical state. -/
def shift (s : MindState C n T Λ) (w : C → C → ℝ) : MindState C n T Λ :=
  Sum.elim (fun ij ↦ s (.inl ij) + w ij.1 ij.2) (fun k ↦ s (.inr k))

omit [Fintype C] [Fintype Λ] in
@[simp] theorem shift_relation (s : MindState C n T Λ) (w : C → C → ℝ) (i j : C) :
    mindRelation (shift s w) i j = mindRelation s i j + w i j := rfl

omit [Fintype C] [Fintype Λ] in
@[simp] theorem shift_activity (s : MindState C n T Λ) (w : C → C → ℝ) :
    mindActivity (shift s w) = mindActivity s := rfl

omit [Fintype C] [Fintype Λ] in
@[simp] theorem shift_value (s : MindState C n T Λ) (w : C → C → ℝ) :
    mindValue (shift s w) = mindValue s := rfl

omit [Fintype C] [Fintype Λ] in
@[simp] theorem shift_trace (s : MindState C n T Λ) (w : C → C → ℝ) :
    mindTrace (shift s w) = mindTrace s := rfl

/-- 23.10, PV20.1.7: III's residual is unaffected by any relation translation;
it reads activity, trace, value and input, with no relation-array argument. -/
theorem residual_shift (d : MindDriftData C n T Λ) (u : C → ℝ)
    (s : MindState C n T Λ) (w : C → C → ℝ) :
    assembledResidual d u (shift s w) = assembledResidual d u s := rfl

omit [Fintype Λ] in
/-- 23.10, PV20.1.7: a row translation orthogonal to current activity
leaves every transformed raw input, and therefore the whole pool, unchanged. -/
theorem inputs_shift (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (w : C → C → ℝ)
    (hw : ∀ i, ∑ j, w i j * mindActivity s j = 0) :
    assembledInputs d u q (shift s w) = assembledInputs d u q s := by
  funext i
  simp only [assembledInputs, rawInput, shift_value, shift_trace, shift_activity,
    shift_relation, add_mul, Finset.sum_add_distrib, hw, add_zero]

/-- 23.10, PV20.1.7: the complete drift under a silent relation translation.
Orthogonality to current activity is the only hold. All other coordinates
have the same drift; each translated row changes by minus β M xᵢ times itself. -/
theorem drift_shift (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (w : C → C → ℝ)
    (hw : ∀ i, ∑ j, w i j * mindActivity s j = 0) :
    assembledDrift d u q (shift s w) =
      shift (assembledDrift d u q s)
        (fun i j ↦ -(rowGain d u s * (d.β * mindActivity s i)) * w i j) := by
  funext c
  rcases c with ⟨i,j⟩ | (i | (iba | il))
  · change assembledDrift d u q (shift s w) (.inl (i,j)) =
      assembledDrift d u q s (.inl (i,j)) + _
    simp only [assembledDrift, Sum.elim_inl, shift_relation, shift_activity,
      shift_trace, shift_value, residual_shift, add_mul, Finset.sum_add_distrib,
      hw, add_zero, rowGain]
    ring
  · change assembledDrift d u q (shift s w) (.inr (.inl i)) =
      assembledDrift d u q s (.inr (.inl i))
    simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl, inputs_shift d u q s w hw,
      shift_activity]
  · change assembledDrift d u q (shift s w) (.inr (.inr (.inl iba))) =
      assembledDrift d u q s (.inr (.inr (.inl iba)))
    simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl, shift_trace,
      residual_shift]
  · rfl

end ProjectedWriter

end
end MindFormal
