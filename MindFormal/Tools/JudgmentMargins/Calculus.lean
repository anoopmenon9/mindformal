import MindFormal.Tools.FiniteMargins
set_option linter.style.header false

namespace MindFormal.JudgmentMargins
noncomputable section
open Set MeasureTheory
open scoped BigOperators

/-- A finite common coupling pays every marginal failure, without independence. -/
theorem intersection_mass {A Ω : Type*} [Fintype A] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (good : A → Set Ω) (ε : A → ℝ)
    (hm : ∀ a, MeasurableSet (good a)) (hp : ∀ a, 1 - ε a ≤ μ.real (good a)) :
    MeasurableSet (⋂ a, good a) ∧
      1 - min 1 (∑ a, ε a) ≤ μ.real (⋂ a, good a) := by
  have hmeas := MeasurableSet.iInter hm
  refine ⟨hmeas, ?_⟩
  have hb : ∀ a, μ.real (good a)ᶜ ≤ ε a := by
    intro a
    have hc := probReal_add_probReal_compl (μ := μ) (hm a)
    linarith [hp a]
  have hu : μ.real (⋃ a, (good a)ᶜ) ≤ ∑ a, ε a :=
    (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun a _ ↦ hb a)
  have hc := probReal_add_probReal_compl (μ := μ) hmeas
  rw [compl_iInter] at hc
  by_cases h : (∑ a, ε a) ≤ 1
  · rw [min_eq_right h]
    linarith
  · rw [min_eq_left (le_of_not_ge h), sub_self]
    exact measureReal_nonneg

theorem calibration_accuracy {x y e p ε : ℝ} (he : |x - y| ≤ e)
    (hm : |y - p| + e ≤ ε) : |x - p| ≤ ε := by
  linarith [abs_sub_le x y p]

theorem calibration_inaccuracy {x y e p ε : ℝ} (he : |x - y| ≤ e)
    (hm : ε < |y - p| - e) : ε < |x - p| := by
  have hr : |y - x| ≤ e := by simpa only [abs_sub_comm] using he
  linarith [abs_sub_le y x p]

end
end MindFormal.JudgmentMargins
