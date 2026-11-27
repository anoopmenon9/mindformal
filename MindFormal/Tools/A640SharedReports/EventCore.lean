import Mathlib.MeasureTheory.Measure.Real

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports
noncomputable section
open Set MeasureTheory

/-- Null identifications of original stochastic integrals can be removed
without spending the finite source bill again. No independence is used. -/
theorem measurable_success_core {Ω:Type*} [MeasurableSpace Ω]
    {μ:Measure Ω} [IsProbabilityMeasure μ] (G:Set Ω) (P:Ω→Prop) {e:ℝ}
    (h:∀ᵐ ω ∂μ,ω∈G→P ω) (hp:μ.real Gᶜ≤e):
    ∃ good:Set Ω,MeasurableSet good ∧ 1-e≤μ.real good ∧ ∀ ω∈good,P ω:=by
  let bad:Set Ω:={ω | ¬P ω}
  have hi:bad≤ᵐ[μ] Gᶜ:=by
    filter_upwards [h] with ω hh hb hg
    exact hb (hh hg)
  have hm:μ.real bad≤e:=(ENNReal.toReal_mono (by finiteness) (measure_mono_ae hi)).trans hp
  refine ⟨(toMeasurable μ bad)ᶜ,(measurableSet_toMeasurable μ bad).compl,?_,?_⟩
  · rw [measureReal_compl (measurableSet_toMeasurable μ bad),probReal_univ]
    have heq:μ.real (toMeasurable μ bad)=μ.real bad:=by
      simp only [measureReal_def,measure_toMeasurable]
    rw [heq]
    linarith
  · intro ω hω
    by_contra hn
    exact hω (subset_toMeasurable μ bad hn)

end
end MindFormal.A640SharedReports
