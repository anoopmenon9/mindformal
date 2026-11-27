import MindFormal.Run.EncounterKernel
import MindFormal.Tools.KernelResponse
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory

namespace MarkedMass
variable {Ω R : Type*} [MeasurableSpace Ω] [Fintype R]
  [MeasurableSpace R] [MeasurableSingletonClass R]

/-- Integrating any finite mark read agrees with summing its constructed
joint masses. No acceptance or player independence is assumed. -/
theorem ofLaw_integral (μ : Measure Ω) [IsProbabilityMeasure μ]
    (mark : Ω → R) (hm : Measurable mark) (f : R → ℝ) :
    (∫ ω, f (mark ω) ∂μ) = ∑ r, (ofLaw μ mark hm).mass r * f r := by
  have hf : Measurable f := measurable_of_countable f
  have hi : Integrable f (μ.map mark) :=
    Integrable.of_finite
  rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable, integral_fintype hi]
  apply Finset.sum_congr rfl
  intro r _
  rw [smul_eq_mul, map_measureReal_apply hm (measurableSet_singleton r)]
  rfl

/-- Accepted mass is exactly the expectation of the finite flag. -/
theorem ofLaw_accepted (μ : Measure Ω) [IsProbabilityMeasure μ]
    (mark : Ω → R) (hm : Measurable mark) (ok : R → Bool) :
    (ofLaw μ mark hm).accepted ok = ∫ ω, if ok (mark ω) then (1 : ℝ) else 0 ∂μ := by
  rw [ofLaw_integral μ mark hm (fun r ↦ if ok r then (1 : ℝ) else 0)]
  unfold accepted
  apply Finset.sum_congr rfl
  intro r _
  cases ok r <;> simp

end MarkedMass

namespace MarkedRows
variable {X S R : Type*} [MeasurableSpace X] [MeasurableSpace S]
  [MeasurableSpace R] [MeasurableSingletonClass R]

/-- Conditional event mass, computed by averaging the actual record
constructor over fresh source. The state is left intact. -/
def row (ν : Measure S) (mark : X × S → R) (ok : R → Bool) (x : X) : ℝ :=
  ∫ s, if ok (mark (x,s)) then (1 : ℝ) else 0 ∂ν

theorem indicator_measurable [Finite R] {mark : X × S → R}
    (hm : Measurable mark) (ok : R → Bool) :
    Measurable (fun p ↦ if ok (mark p) then (1 : ℝ) else 0) :=
  (measurable_of_countable (fun r ↦ if ok r then (1 : ℝ) else 0)).comp hm

theorem row_measurable [Finite R] (ν : Measure S) [SFinite ν]
    {mark : X × S → R} (hm : Measurable mark) (ok : R → Bool) :
    Measurable (row ν mark ok) :=
  (indicator_measurable hm ok).stronglyMeasurable.integral_prod_right.measurable

omit [MeasurableSpace X] [MeasurableSpace R] [MeasurableSingletonClass R] in
theorem row_bound (ν : Measure S) [IsProbabilityMeasure ν]
    (mark : X × S → R) (ok : R → Bool) (x : X) : ‖row ν mark ok x‖ ≤ 1 := by
  have hb : ∀ s, ‖(if ok (mark (x,s)) then (1 : ℝ) else 0)‖ ≤ 1 :=
    fun s ↦ by split_ifs <;> norm_num
  simpa [row, measureReal_def] using norm_integral_le_of_norm_le_const
    (μ := ν) (Filter.Eventually.of_forall hb)

/-- The completed marked flag mass equals the integral of its conditional
state row, by product integration on the very same source space. -/
theorem accepted_eq_integral [Fintype R] (ν : Measure S) [IsProbabilityMeasure ν]
    (π : Measure X) [IsProbabilityMeasure π] {mark : X × S → R}
    (hm : Measurable mark) (ok : R → Bool) :
    (MarkedMass.ofLaw (π.prod ν) mark hm).accepted ok = ∫ x, row ν mark ok x ∂π := by
  rw [MarkedMass.ofLaw_accepted]
  exact integral_prod _ (MinorizedInvariant.bounded_integrable _
    (indicator_measurable hm ok) (C := 1) fun p ↦ by split_ifs <;> norm_num)

/-- Native free-mark normalization is the ratio of its two conditional
state-row integrals, including correlated outcomes and no-act marks. -/
theorem price_eq_ratio [Fintype R] (ν : Measure S) [IsProbabilityMeasure ν]
    (π : Measure X) [IsProbabilityMeasure π] {mark : X × S → R}
    (hm : Measurable mark) (ok : R → Bool) {C : Type*} [DecidableEq C]
    (read : R → C) (c : C) :
    (MarkedMass.ofLaw (π.prod ν) mark hm).price ok read c =
      KernelPoisson.freeRatio π (row ν mark (fun r ↦ ok r && decide (read r = c)))
        (row ν mark ok) := by
  have he : (∑ r, if ok r ∧ read r = c then
      (MarkedMass.ofLaw (π.prod ν) mark hm).mass r else 0) =
      (MarkedMass.ofLaw (π.prod ν) mark hm).accepted
        (fun r ↦ ok r && decide (read r = c)) := by
    simp [MarkedMass.accepted]
  unfold MarkedMass.price KernelPoisson.freeRatio
  rw [he, accepted_eq_integral, accepted_eq_integral]

end MarkedRows
end
end MindFormal
