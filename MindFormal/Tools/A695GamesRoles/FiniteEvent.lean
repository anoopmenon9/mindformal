import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.ProbabilityMassFunction.Constructions

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- Remove the actual null exceptional set and take a measurable inner
event. This does not require measurability of an uncountable path test. -/
theorem finite_inner_event (g : Set Ω) (P : Ω→Prop)
    (hae : ∀ᵐ ω∂μ,ω∈g→P ω) :
    ∃ good : Set Ω,MeasurableSet good ∧
      (∀ ω∈good,ω∈g ∧ P ω) ∧ μ.real goodᶜ ≤ μ.real gᶜ := by
  let n : Set Ω := {ω | ¬(ω∈g→P ω)}
  have hn : μ n=0 := ae_iff.mp hae
  let bad := toMeasurable μ (gᶜ∪n)
  refine ⟨badᶜ,(measurableSet_toMeasurable _ _).compl,?_,?_⟩
  · intro ω hω
    have hh : ω∉gᶜ∪n := fun h ↦ hω (subset_toMeasurable μ _ h)
    have hg : ω∈g := by simpa using (not_or.mp hh).1
    exact ⟨hg,not_not.mp (not_or.mp hh).2 hg⟩
  · rw [compl_compl]
    change (μ (toMeasurable μ (gᶜ∪n))).toReal ≤ _
    rw [measure_toMeasurable]
    calc
      μ.real (gᶜ∪n) ≤ μ.real gᶜ+μ.real n := measureReal_union_le _ _
      _ = μ.real gᶜ := by simp [measureReal_def,hn]

/-- All outcomes outside the good event are paid at their complete
bounded range. No independence or vanishing innovation mean is used. -/
theorem finite_mean_error {f : Ω→ℝ} {good : Set Ω} {c R : ℝ}
    (hf : Integrable f μ) (hg : MeasurableSet good)
    (hs : ∀ ω∈good,f ω=c) (hb : ∀ ω,|f ω-c|≤R) :
    |(∫ ω,f ω∂μ)-c| ≤ μ.real goodᶜ*R := by
  have hi := hf.sub (integrable_const c)
  have hind : Integrable (goodᶜ.indicator (fun _ : Ω ↦ R)) μ :=
    (integrable_const R).indicator hg.compl
  have heq : (∫ ω,f ω∂μ)-c=∫ ω,f ω-c∂μ := by
    rw [integral_sub hf (integrable_const c)]
    simp
  rw [heq]
  calc
    |∫ ω,f ω-c∂μ| ≤ ∫ ω,|f ω-c|∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun ω ↦ f ω-c)
    _ ≤ ∫ ω,goodᶜ.indicator (fun _ : Ω ↦ R) ω∂μ := by
      apply integral_mono_ae hi.norm hind
      exact .of_forall fun ω ↦ by
        by_cases hω : ω∈good
        · simp [hω,hs ω hω]
        · simpa [hω] using hb ω
    _ = μ.real goodᶜ*R := by rw [integral_indicator_const R hg.compl]; rfl

end
end MindFormal.A695GamesRoles
