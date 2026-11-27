import MindFormal.Equations.AdmittedMind
import MindFormal.Equations.ProjectedWriter
set_option linter.style.header false

/-! The complete II/III/D4 coefficients. All comparisons in this file are held-state
comparisons, not assertions that a native trajectory is clamped to that state. -/
namespace MindFormal.CompanionFoundations
noncomputable section
open scoped BigOperators
variable {C T Λ : Type*} {n : ℕ} [Fintype C] [Fintype Λ]

def drive (d : MindDriftData C n T Λ) (u q : C → ℝ) (s : MindState C n T Λ)
    (i : C) := d.drive (u i) (q i) (mindValue s i)
def prediction (s : MindState C n T Λ) (i : C) :=
  ∑ j, mindRelation s i j * mindActivity s j
def gain (d : MindDriftData C n T Λ) (u : C → ℝ) (s : MindState C n T Λ) :=
  d.gain (fun a b ↦ |assembledResidual d u s a b|)

theorem relation_drift (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (i j : C) :
    assembledDrift d u q s (.inl (i,j)) = gain d u s *
      ((1-d.β) * d.presence (mindTrace s j) * (drive d u q s i - prediction s i) +
        d.β * mindActivity s i * (d.presence (mindTrace s j) - mindRelation s i j)) := by
  change _ * _ = _ * _
  exact mul_comm _ _

theorem value_drift (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (i : C) (b : Fin n) (a : T) :
    assembledDrift d u q s (.inr (.inr (.inl (i,b,a)))) =
      d.presence (mindTrace s i) * d.η b * d.response (assembledResidual d u s a) b := rfl

theorem trace_drift (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (i : C) (l : Λ) :
    assembledDrift d u q s (.inr (.inr (.inr (i,l)))) =
      d.rate l * (mindActivity s i - mindTrace s i l) := rfl

theorem zero_receiver_error (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (i j : C) (he : drive d u q s i = prediction s i) :
    assembledDrift d u q s (.inl (i,j)) =
      gain d u s * d.β * mindActivity s i *
        (d.presence (mindTrace s j) - mindRelation s i j) := by
  rw [relation_drift, he]
  ring

theorem attention_relation_difference (d : MindDriftData C n T Λ) (u q₀ q₁ : C → ℝ)
    (s : MindState C n T Λ) (i j : C) :
    assembledDrift d u q₁ s (.inl (i,j)) - assembledDrift d u q₀ s (.inl (i,j)) =
      (1-d.β) * d.presence (mindTrace s j) * gain d u s *
        (drive d u q₁ s i - drive d u q₀ s i) := by
  rw [relation_drift, relation_drift]
  ring

theorem attention_value_difference (d : MindDriftData C n T Λ) (u q₀ q₁ : C → ℝ)
    (s : MindState C n T Λ) (i : C) (b : Fin n) (a : T) :
    assembledDrift d u q₁ s (.inr (.inr (.inl (i,b,a)))) -
      assembledDrift d u q₀ s (.inr (.inr (.inl (i,b,a)))) = 0 := sub_self _

theorem source_residual_difference (d : MindDriftData C n T Λ) (u₀ u₁ : C → ℝ)
    (s : MindState C n T Λ) (a : T) (b : Fin n) :
    assembledResidual d u₁ s a b - assembledResidual d u₀ s a b =
      d.reward u₁ b - d.reward u₀ b := by
  simp only [assembledResidual]
  ring

theorem source_relation_difference (d : MindDriftData C n T Λ) (u₀ u₁ q₀ q₁ : C → ℝ)
    (s : MindState C n T Λ) (i j : C) :
    assembledDrift d u₁ q₁ s (.inl (i,j)) - assembledDrift d u₀ q₀ s (.inl (i,j)) =
      (gain d u₁ s - gain d u₀ s) *
        ((1-d.β) * d.presence (mindTrace s j) * (drive d u₀ q₀ s i - prediction s i) +
          d.β * mindActivity s i * (d.presence (mindTrace s j) - mindRelation s i j)) +
      gain d u₁ s * (1-d.β) * d.presence (mindTrace s j) *
        (drive d u₁ q₁ s i - drive d u₀ q₀ s i) := by
  rw [relation_drift, relation_drift]
  ring

theorem source_value_difference (d : MindDriftData C n T Λ) (u₀ u₁ q₀ q₁ : C → ℝ)
    (s : MindState C n T Λ) (i : C) (a : T) (b : Fin n) :
    assembledDrift d u₁ q₁ s (.inr (.inr (.inl (i,b,a)))) -
      assembledDrift d u₀ q₀ s (.inr (.inr (.inl (i,b,a)))) =
      d.presence (mindTrace s i) * d.η b *
        (d.response (fun b ↦ assembledResidual d u₀ s a b +
            (d.reward u₁ b - d.reward u₀ b)) b - d.response (assembledResidual d u₀ s a) b) := by
  have he : (fun b ↦ assembledResidual d u₀ s a b + (d.reward u₁ b - d.reward u₀ b)) =
      assembledResidual d u₁ s a := by
    funext b
    have := source_residual_difference d u₀ u₁ s a b
    linarith
  rw [he, value_drift, value_drift]
  ring

theorem drive_from_relation (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (i j : C) (hm : gain d u s ≠ 0)
    (hβ : 1 - d.β ≠ 0) (hp : d.presence (mindTrace s j) ≠ 0) :
    drive d u q s i = prediction s i +
      (assembledDrift d u q s (.inl (i,j)) / gain d u s -
        d.β * mindActivity s i * (d.presence (mindTrace s j) - mindRelation s i j)) /
        ((1-d.β) * d.presence (mindTrace s j)) := by
  rw [relation_drift]
  field_simp
  ring

theorem zero_presence_relation (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (i j : C) (hp : d.presence (mindTrace s j) = 0) :
    assembledDrift d u q s (.inl (i,j)) =
      -gain d u s * d.β * mindActivity s i * mindRelation s i j := by
  rw [relation_drift, hp]
  ring

/-- S4 is an identity of coefficients at a freely quantified state, before either
solution is selected. The pool, every horizon and the self-relation are retained. -/
theorem drift_of_source_matching (d : MindDriftData C n T Λ) (u₀ u₁ q₀ q₁ : C → ℝ)
    (s : MindState C n T Λ) (he : ∀ i, drive d u₀ q₀ s i = drive d u₁ q₁ s i)
    (hk : d.reward u₀ = d.reward u₁) :
    assembledDrift d u₀ q₀ s = assembledDrift d u₁ q₁ s := by
  have hr : assembledResidual d u₀ s = assembledResidual d u₁ s := by
    funext a b
    simp only [assembledResidual, hk]
  have hi : assembledInputs d u₀ q₀ s = assembledInputs d u₁ q₁ s := by
    unfold assembledInputs
    have h : (fun i ↦ d.drive (u₀ i) (q₀ i) (mindValue s i)) =
        fun i ↦ d.drive (u₁ i) (q₁ i) (mindValue s i) := funext he
    rw [h]
  funext c
  rcases c with ij | (i | (iba | il))
  · rcases ij with ⟨i,j⟩
    simp only [relation_drift, gain, hr, he]
  · change d.activity.ν * (_ - mindActivity s i) = d.activity.ν * (_ - mindActivity s i)
    rw [hi]
  · rcases iba with ⟨i,b,a⟩
    simp only [value_drift, hr]
  · rfl

end
end MindFormal.CompanionFoundations
