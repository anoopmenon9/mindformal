import MindFormal.Chapters.Ch12.Writers
import MindFormal.Equations.RationalMind
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

/-! The pointwise vector reference and scalar projection in PT1.1--2.
These are coefficients of the existing equations, with no second process. -/
namespace MindFormal.Prospect
noncomputable section
open scoped BigOperators
variable {N n : ℕ} {T Λ J : Type*} [Fintype Λ]

/-- PT1.1's vector reference, retaining the D4 presence velocity. -/
def predictionReference (d : MindDriftData (Fin N) n T Λ)
    (s : MindState (Fin N) n T Λ) (a : T) (b : Fin n) : ℝ :=
  ∑ j, (d.presence (mindTrace s j) / d.τ a - assembledPresenceRate d s j) *
    mindValue s j b a

theorem vector_reference (I : EquationInstance N n T Λ J) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i : Fin N) (a : T) (b : Fin n) :
    assembledResidual I.drift u s a b = I.drift.reward u b -
      predictionReference I.drift s a b ∧
    assembledDrift I.drift u q s (.inr (.inr (.inl (i,b,a)))) =
      I.presence (mindTrace s i) * I.η b *
        I.response (fun b' ↦ I.drift.reward u b' - predictionReference I.drift s a b') b := by
  have hr : assembledResidual I.drift u s a =
      fun b' ↦ I.drift.reward u b' - predictionReference I.drift s a b' := by
    funext b'
    simp only [assembledResidual, predictionReference, sub_eq_add_neg]
    rw [← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  exact ⟨congrFun hr b, by rw [valueDrift_eq, hr]; rfl⟩

theorem shared_value_directions (I : EquationInstance N n T Λ J) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (a : T) :
    (∃ teaching : Fin n → ℝ, ∀ i b,
      assembledDrift I.drift u q s (.inr (.inr (.inl (i,b,a)))) =
        I.presence (mindTrace s i) * teaching b) ∧
    (∀ i j b, I.presence (mindTrace s j) *
        assembledDrift I.drift u q s (.inr (.inr (.inl (i,b,a)))) -
      I.presence (mindTrace s i) *
        assembledDrift I.drift u q s (.inr (.inr (.inl (j,b,a)))) = 0) := by
  exact ⟨⟨fun b ↦ I.η b * I.response (assembledResidual I.drift u s a) b,
    fun i b ↦ by rw [valueDrift_eq]; exact mul_assoc _ _ _⟩,
    fun i j b ↦ valueDrift_ratio I.drift u q s i j b a⟩

theorem scalar_reduction [Fintype T] (I : EquationInstance N n T Λ J)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ)
    (γ : T → Fin n → ℝ) (offset slope ζ : Fin n → ℝ) (outcome reference : ℝ)
    (h_delivery : ∀ b, I.drift.reward u b = offset b + slope b * outcome)
    (h_reference : ∀ a b, predictionReference I.drift s a b = offset b + slope b * reference)
    (h_response : ∀ z b, I.response z b = ζ b * z b) (i : Fin N) :
    (∑ a, ∑ b, γ a b * assembledDrift I.drift u q s (.inr (.inr (.inl (i,b,a))))) =
      I.presence (mindTrace s i) *
        (∑ a, ∑ b, γ a b * I.η b * ζ b * slope b) * (outcome-reference) := by
  have hd (a : T) (b : Fin n) := (vector_reference I u q s i a b).2
  simp_rw [hd, h_response, h_delivery, h_reference]
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- All admitted rational linear responses, in any allowed dimension, are
odd. Admission is derived from the builder's primitive data inequalities. -/
theorem dimension_no_sign_preference {T Λ J : Type} [Fintype T] [Fintype Λ] [Fintype J]
    (D : RationalMind N n T Λ J) (hD : D.Admissible) {e : ℝ} (he : 0 < e) :
    InstanceAdmission (D.toInstance hD e) ∧
    ∀ (presence : ℝ) (z : Fin n → ℝ) (b : Fin n),
      presence * (D.toInstance hD e).η b * (D.toInstance hD e).response (-z) b =
        -(presence * (D.toInstance hD e).η b * (D.toInstance hD e).response z b) := by
  refine ⟨D.admission hD he, ?_⟩
  intro presence z b
  rw [D.response_eq hD e]
  simp only [map_neg, Pi.neg_apply]
  ring

end
end MindFormal.Prospect
