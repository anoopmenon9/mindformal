import Mathlib
set_option linter.style.header false

namespace MindFormal.A617Judgment
noncomputable section
open Set MeasureTheory
open scoped BigOperators
variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]

theorem finite_intersection_probability (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : J → Set Ω) (hS : ∀ j, MeasurableSet (S j)) (q : J → ℝ)
    (hp : ∀ j, 1 - q j ≤ μ.real (S j)) :
    MeasurableSet (⋂ j, S j) ∧ 1-(∑ j, q j) ≤ μ.real (⋂ j, S j) := by
  have hm := MeasurableSet.iInter hS
  have hu : μ.real ((⋂ j, S j)ᶜ) ≤ ∑ j, q j := by
    calc
      _ = μ.real (⋃ j, (S j)ᶜ) := by rw [compl_iInter]
      _ ≤ ∑ j, μ.real ((S j)ᶜ) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ j, q j := by
        apply Finset.sum_le_sum
        intro j _
        have hh := measureReal_add_measureReal_compl (μ := μ) (hS j)
        rw [probReal_univ] at hh
        linarith [hp j]
  have ht := measureReal_add_measureReal_compl (μ := μ) hm
  rw [probReal_univ] at ht
  exact ⟨hm,by linarith⟩

end
end MindFormal.A617Judgment
