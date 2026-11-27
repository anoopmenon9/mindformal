import MindFormal.Chapters.Ch13.DescriptionWeightsAlgebra.Fields
import MindTag

set_option linter.style.header false

namespace MindFormal.A617Choice
noncomputable section
open DescriptionWeights Set
open scoped BigOperators

/-- Two tested outcomes and an explicitly retained outside content. -/
def questionField (q P : ℝ) (hq : q ∈ Icc (0 : ℝ) 2) (hP : 1 ≤ P) :
    Field (Fin 3) (1 / 10 : ℝ) where
  z := ![P * (1 / 10 + q / 20), P * (1 / 10 + q / 20), P - 1 / 10 - 2 * P * (1 / 10 + q / 20)]
  nonneg i := by
    have h0 := hq.1
    have h2 := hq.2
    have hp : 0 ≤ P := by linarith
    fin_cases i <;> dsimp
    · positivity
    · positivity
    · nlinarith [mul_le_mul_of_nonneg_left h2 hp]

theorem questionField_total {q P : ℝ} (hq : q ∈ Icc (0 : ℝ) 2) (hP : 1 ≤ P) :
    (questionField q P hq hP).total = P := by
  simp [Field.total, pool, questionField, Fin.sum_univ_succ]
  ring

theorem questionField_read {q P : ℝ} (hq : q ∈ Icc (0 : ℝ) 2) (hP : 1 ≤ P)
    (i : Fin 3) (hi : i = 0 ∨ i = 1) :
    (questionField q P hq hP).weight (1 / 10) (1 / 10) i = q / 2 := by
  have hp : P ≠ 0 := by linarith
  rw [Field.weight_eq, questionField_total]
  rcases hi with rfl | rfl <;>
    simp only [questionField, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    unfold DescriptionWeightsAlgebra.read <;>
    rw [mul_div_cancel_left₀ _ hp] <;>
    rw [max_eq_left (by linarith [hq.1])] <;> ring

/-- 16.22.10: the separate-question sum uses two complete fields and
their respective denominators. It is not the complement sum in a third
shared field. Constructively, any two totals in [0,2] can be prescribed
independently, with one fixed positive floor and read unit, nonnegative
supports, retained outside load and three different complete pools.
Choosing either total on either side of one gives all four combinations
of subadditivity/deficit signs. These are description calibrations; no
claim of acquisition or automatic transfer between preparations is made. -/
@[clause "16.22" 10]
theorem result_16_22_10_L621 :
    (∀ {C : Type} [Fintype C] {σ : ℝ} (F₁ F₂ : Field C σ)
      (i j : C) (χ g : ℝ),
      F₁.weight χ g i + F₂.weight χ g j =
        max (F₁.z i / F₁.total - g) 0 / χ + max (F₂.z j / F₂.total - g) 0 / χ) ∧
    (∀ r s : ℝ, r ∈ Icc (0 : ℝ) 2 → s ∈ Icc (0 : ℝ) 2 →
      ∃ F₁ F₂ G : Field (Fin 3) (1 / 10 : ℝ),
        F₁.total = 10 ∧ F₂.total = 20 ∧ G.total = 30 ∧
        F₁.weight (1 / 10) (1 / 10) 0 + F₂.weight (1 / 10) (1 / 10) 1 = r ∧
        G.weight (1 / 10) (1 / 10) 0 + G.weight (1 / 10) (1 / 10) 1 = s) := by
  refine ⟨fun _ _ _ _ _ _ ↦ rfl, ?_⟩
  intro r s hr hs
  refine ⟨questionField r 10 hr (by norm_num), questionField r 20 hr (by norm_num),
    questionField s 30 hs (by norm_num), questionField_total hr _,
    questionField_total hr _, questionField_total hs _, ?_, ?_⟩
  · rw [questionField_read hr _ 0 (Or.inl rfl),
      questionField_read hr _ 1 (Or.inr rfl)]
    ring
  · rw [questionField_read hs _ 0 (Or.inl rfl),
      questionField_read hs _ 1 (Or.inr rfl)]
    ring

end
end MindFormal.A617Choice
