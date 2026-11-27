import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

set_option linter.style.header false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- A conditional future-noise bill transfers to a read established on
its complement. The preparation mass is not substituted into that bill. -/
theorem conditional_accept {A bad S : Set Ω} {ε : ℝ}
    (hA : 0 < μ.real A) (hbad : μ.real (A ∩ bad) / μ.real A ≤ ε)
    (hread : ∀ᵐ ω ∂μ, ω ∈ A → ω ∉ bad → ω ∈ S) :
    1 - ε ≤ μ.real (A ∩ S) / μ.real A := by
  have hcover : A ≤ᵐ[μ] (A ∩ bad) ∪ (A ∩ S) := by
    filter_upwards [hread] with ω hω h
    by_cases hb : ω ∈ bad
    · exact Or.inl ⟨h, hb⟩
    · exact Or.inr ⟨h, hω h hb⟩
  have hb := (div_le_iff₀ hA).mp hbad
  have hm := (ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono_ae hcover)).trans (measureReal_union_le _ _)
  change μ.real A ≤ μ.real (A ∩ bad) + μ.real (A ∩ S) at hm
  apply (le_div_iff₀ hA).mpr
  nlinarith

theorem conditional_reject {A bad S : Set Ω} {ε : ℝ}
    (hA : 0 < μ.real A) (hbad : μ.real (A ∩ bad) / μ.real A ≤ ε)
    (hread : ∀ᵐ ω ∂μ, ω ∈ A → ω ∉ bad → ω ∉ S) :
    μ.real (A ∩ S) / μ.real A ≤ ε := by
  have hsub : A ∩ S ≤ᵐ[μ] A ∩ bad := by
    filter_upwards [hread] with ω hω h
    refine ⟨h.1, ?_⟩
    by_contra hb
    exact hω h.1 hb h.2
  exact (div_le_div_of_nonneg_right
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)) hA.le).trans hbad

end
end MindFormal.AstraCarried
