import MindFormal.Run.A617Market.Marks

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A617Market
noncomputable section
open MeasureTheory Set
open scoped BigOperators symmDiff
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω R : Type*} [MeasurableSpace Ω] [Fintype R]
  [MeasurableSpace R] [MeasurableSingletonClass R]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem finite_event_mass (mark : Ω → R) (hm : Measurable mark) (A : Set R) :
    (∑ k, if k ∈ A then (MarkedMass.ofLaw μ mark hm).mass k else 0)=
      μ.real (mark ⁻¹' A) := by
  have hA : MeasurableSet A := (Set.toFinite A).measurableSet
  calc
    _ = ∫ ω, if mark ω ∈ A then (1:ℝ) else 0 ∂μ := by
      simpa only [mul_ite,mul_one,mul_zero] using
        (MarkedMass.ofLaw_integral μ mark hm (fun k ↦ if k ∈ A then 1 else 0)).symm
    _ = _ := by
      simpa only [Set.indicator,Set.mem_preimage,Pi.one_apply] using
        (integral_indicator_one (μ := μ) (hm hA))

/-- A single coupling pays once for the entire finite mark, including
failure, rather than once for each quoted price. -/
theorem finite_mark_tv (mark reference : Ω → R)
    (hm : Measurable mark) (hr : Measurable reference) :
    tv (MarkedMass.ofLaw μ mark hm).mass (MarkedMass.ofLaw μ reference hr).mass ≤
      μ.real {ω | mark ω≠reference ω} := by
  let P := MarkedMass.ofLaw μ mark hm
  let Q := MarkedMass.ofLaw μ reference hr
  let A : Set R := {k | Q.mass k ≤ P.mass k}
  have hs : (∑ k, P.mass k)=(∑ k, Q.mass k) := P.total.trans Q.total.symm
  have he : tv P.mass Q.mass=
      (∑ k, if k ∈ A then P.mass k else 0)-(∑ k, if k ∈ A then Q.mass k else 0) := by
    rw [tv_positive_part _ _ hs,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    change (if Q.mass k ≤ P.mass k then _ else _)=(if Q.mass k ≤ P.mass k then _ else _)-
      (if Q.mass k ≤ P.mass k then _ else _)
    split_ifs <;> ring
  rw [he,finite_event_mass mark hm A,finite_event_mass reference hr A]
  have hA : MeasurableSet A := (Set.toFinite A).measurableSet
  calc
    _ ≤ |μ.real (mark ⁻¹' A)-μ.real (reference ⁻¹' A)| := le_abs_self _
    _ ≤ μ.real ((mark ⁻¹' A) ∆ (reference ⁻¹' A)) :=
      abs_measureReal_sub_le_measureReal_symmDiff (hm hA).nullMeasurableSet
        (hr hA).nullMeasurableSet
    _ ≤ _ := by
      apply measureReal_mono _ (measure_ne_top μ _)
      intro ω hω
      change mark ω≠reference ω
      intro heq
      simp [Set.mem_symmDiff,Set.mem_preimage,heq] at hω

theorem finite_mark_tv_enclosure (mark reference : Ω → R)
    (hm : Measurable mark) (hr : Measurable reference) (good : Set Ω)
    (hmatch : ∀ ω ∈ good, mark ω=reference ω) (eps : ℝ)
    (hbad : μ.real goodᶜ ≤ eps) :
    tv (MarkedMass.ofLaw μ mark hm).mass (MarkedMass.ofLaw μ reference hr).mass ≤ eps := by
  have hsub : {ω | mark ω≠reference ω} ⊆ goodᶜ :=
    fun ω hω hg ↦ hω (hmatch ω hg)
  exact (finite_mark_tv mark reference hm hr).trans ((measureReal_mono hsub).trans hbad)

end
end MindFormal.A617Market
