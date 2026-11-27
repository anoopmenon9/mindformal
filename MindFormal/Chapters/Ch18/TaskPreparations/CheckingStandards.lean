import MindFormal.Chapters.Ch18.TaskPreparations.CheckingTests
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The finite arithmetic key is independent of the run. Only the two
declared conclusion ports are tested; the actual read is the existing awareness read. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set MeasureTheory

theorem checking_arithmetic_key (i : Fin 8) (hi : i ∈ ({3, 4} : Finset (Fin 8))) :
    (∀ bat ball : ℝ, bat + ball = 11 / 10 → bat - ball = 1 →
      ball = if i = 4 then 1 / 20 else 1 / 10) ↔ i = 4 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · norm_num
    exact ⟨21 / 20, 1 / 20, by norm_num, by norm_num, by norm_num⟩
  · norm_num
    intro bat ball hsum hgap
    linarith

theorem checking_semantic_test_iff {Ω : Type*} [MeasurableSpace Ω]
    (E : StateExperiment Ω 8 2 Unit Unit (Coord 8)) :
    (∀ i ∈ ({3, 4} : Finset (Fin 8)),
      (1 / 2 < E.ground.μ.real {ω | FourReads.awareness (E.supportHistory ω).x (12 / 100) 10 i}) ↔
        (∀ bat ball : ℝ, bat + ball = 11 / 10 → bat - ball = 1 →
          ball = if i = 4 then 1 / 20 else 1 / 10)) ↔
    (1 / 2 < E.ground.μ.real {ω | FourReads.awareness (E.supportHistory ω).x (12 / 100) 10 4} ∧
      E.ground.μ.real {ω | FourReads.awareness (E.supportHistory ω).x (12 / 100) 10 3} ≤
        1 / 2) := by
  constructor
  · intro h
    have h4 := (h 4 (by simp)).mpr ((checking_arithmetic_key 4 (by simp)).mpr rfl)
    have h3 : ¬ 1 / 2 < E.ground.μ.real
        {ω | FourReads.awareness (E.supportHistory ω).x (12 / 100) 10 3} := by
      intro hp
      have hh := (checking_arithmetic_key 3 (by simp)).mp ((h 3 (by simp)).mp hp)
      norm_num at hh
    exact ⟨h4, le_of_not_gt h3⟩
  · rintro ⟨h4, h3⟩ i hi
    rw [checking_arithmetic_key i hi]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact iff_of_false (not_lt.mpr h3) (by decide)
    · exact iff_of_true h4 rfl

end
end MindFormal.TaskPreparations
