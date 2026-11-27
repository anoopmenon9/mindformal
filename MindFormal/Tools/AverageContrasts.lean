import Mathlib
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal
noncomputable section
open MeasureTheory

/-- Pointwise contrast error bounds give both strict directions and the
corresponding contrast after integration over any declared preparation measure. -/
theorem average_contrasts {A : Type*} (p : A → ℝ) (g c : A → A → ℝ)
    (hc : ∀ base changed,|p changed-p base-g base changed| ≤ c base changed) :
    (∀ base changed,|p changed-p base-g base changed| ≤ c base changed ∧
      (c base changed < g base changed → p base < p changed)) ∧
    (∀ {P : Type*} [MeasurableSpace P] (ν : Measure P) (base changed : P → A),
      let gain := fun s ↦ g (base s) (changed s)
      let cost := fun s ↦ c (base s) (changed s)
      Integrable (fun s ↦ p (base s)) ν → Integrable (fun s ↦ p (changed s)) ν →
      Integrable gain ν → Integrable cost ν →
      |((∫ s,p (changed s) ∂ν)-(∫ s,p (base s) ∂ν))-(∫ s,gain s ∂ν)| ≤ ∫ s,cost s ∂ν ∧
      ((∫ s,cost s ∂ν) < (∫ s,gain s ∂ν) → (∫ s,p (base s) ∂ν) < (∫ s,p (changed s) ∂ν))) := by
  constructor
  · intro base changed
    have hh := hc base changed
    refine ⟨hh,?_⟩
    intro hgap
    have hlo := (abs_le.mp hh).1
    change -c base changed ≤ p changed-p base-
      g base changed at hlo
    linarith
  · intro P _ ν base changed gain cost hb hc' hg he
    have hi := (hc'.sub hb).sub hg
    have hm : (∫ s,|p (changed s)-p (base s)-gain s| ∂ν) ≤ ∫ s,cost s ∂ν := by
      apply integral_mono_ae hi.abs he
      exact Filter.Eventually.of_forall fun s ↦ hc (base s) (changed s)
    have ht := (abs_integral_le_integral_abs (f := fun s ↦ p (changed s)-p (base s)-gain s)).trans hm
    have heq : (∫ s,p (changed s)-p (base s)-gain s ∂ν) =
        (∫ s,p (changed s) ∂ν)-(∫ s,p (base s) ∂ν)-(∫ s,gain s ∂ν) :=
      (integral_sub (hc'.sub hb) hg).trans
        (congrArg (fun v ↦ v-(∫ s,gain s ∂ν)) (integral_sub hc' hb))
    rw [heq] at ht
    refine ⟨ht,?_⟩
    intro hgap
    have hl := (abs_le.mp ht).1
    linarith


end
end MindFormal
