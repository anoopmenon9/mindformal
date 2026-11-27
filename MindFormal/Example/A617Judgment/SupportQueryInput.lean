import MindFormal.Example.A617Judgment.SupportTrainingBounds
set_option linter.style.header false

namespace MindFormal.A617Judgment.SupportLearning
noncomputable section
open Set MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} [NeZero d]

omit [NeZero d]

theorem optionPort_injective : Function.Injective (@optionPort d) := by
  intro i j h
  have hv := congrArg (fun k : Port d ↦ k.val) h
  exact Fin.ext hv

theorem option_ne_background (i : Fin d) : optionPort i ≠ backgroundPort d := by
  intro h
  have hh := congrArg Fin.val h
  change i.val=d+2 at hh
  omega

theorem primary_ne_background (b : Fin 2) : primaryPort d b ≠ backgroundPort d := by
  intro h
  have hh := congrArg Fin.val h
  change d+b.val=d+2 at hh
  omega

namespace Parameters
variable (P : Parameters d)

theorem queryInput_option (M : Finset (Fin d)) (B : ℝ) (i : Fin d) :
    P.queryInput M B (optionPort i)=if i ∈ M then P.R else 0 := by
  simp [queryInput,Finset.sum_apply,Pi.single_apply,optionPort_injective.eq_iff,
    option_ne_background]

theorem queryInput_primary (M : Finset (Fin d)) (B : ℝ) (b : Fin 2) :
    P.queryInput M B (primaryPort d b)=0 := by
  simp [queryInput,Finset.sum_apply,
    fun i : Fin d ↦ (option_ne_primary i b).symm,primary_ne_background]

theorem queryInput_background (M : Finset (Fin d)) (B : ℝ) :
    P.queryInput M B (backgroundPort d)=P.R*B/P.ε := by
  simp [queryInput,Finset.sum_apply,
    fun i : Fin d ↦ (option_ne_background i).symm]

theorem queryInput_bound (M : Finset (Fin d)) {B Qu : ℝ} (hB : 0 ≤ B)
    (h1 : 1 ≤ Qu) (hQu : B / P.ε ≤ Qu) :
    ∀ i,0 ≤ P.queryInput M B i ∧ P.queryInput M B i ≤ P.R*Qu := by
  intro i
  refine ⟨P.queryInput_nonneg M hB i,?_⟩
  by_cases hi : i.val<d
  · let j : Fin d := ⟨i.val,hi⟩
    have he : i=optionPort j := Fin.ext rfl
    rw [he,P.queryInput_option]
    split_ifs
    · nlinarith [P.R_pos]
    · exact mul_nonneg P.R_pos.le (by linarith)
  · by_cases hb : i=backgroundPort d
    · rw [hb,P.queryInput_background]
      exact (by ring : P.R*B/P.ε=P.R*(B/P.ε)) ▸
        mul_le_mul_of_nonneg_left hQu P.R_pos.le
    · have hp : ∃ b : Fin 2,i=primaryPort d b := by
        have hival : i.val<d+2 := by
          have hne : i.val ≠ d+2 := fun he ↦ hb (Fin.ext he)
          have hv := i.isLt
          omega
        refine ⟨⟨i.val-d,by omega⟩,Fin.ext ?_⟩
        change i.val=d+(i.val-d)
        omega
      obtain ⟨b,rfl⟩ := hp
      rw [P.queryInput_primary]
      exact mul_nonneg P.R_pos.le (by linarith)

end Parameters
end
end MindFormal.A617Judgment.SupportLearning
