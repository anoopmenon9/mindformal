import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.ProbabilityMassFunction.Basic
set_option linter.style.header false

namespace MindFormal.CompanionNativeSupport
noncomputable section
open Set MeasureTheory

/-- Countability, not an atomicity assumption, supplies a positive terminal
record cell. No measurability of the countable record map is needed. -/
theorem ae_positive_record_fiber {Ω D : Type*} [MeasurableSpace Ω] [Countable D]
    (μ : Measure Ω) (R : Ω → D) :
    ∀ᵐ ω ∂μ, 0 < μ {z | R z = R ω} := by
  have hd (d : D) : ∀ᵐ ω ∂μ, R ω = d → 0 < μ {z | R z = d} := by
    by_cases hp : 0 < μ {z | R z = d}
    · exact .of_forall fun _ _ ↦ hp
    · have hz : μ {z | R z = d} = 0 := le_zero_iff.mp (not_lt.mp hp)
      have hn : ∀ᵐ ω ∂μ, R ω ≠ d := ae_iff.mpr (by simpa only [not_not] using hz)
      filter_upwards [hn] with ω hω he
      exact (hω he).elim
  filter_upwards [ae_all_iff.mpr hd] with ω hω
  exact hω (R ω) rfl

/-- Abstract consequence for the stated countable finite-record instrument.
Only equality of the two record supports is needed: positivity in one
answer world transfers to the other. Native support itself is a separate
construction, not supplied by this mathematical lemma. -/
theorem countable_records_preclude_exact_decoder
    {Ω₀ Ω₁ D : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω₁] [Countable D]
    (μ : Measure Ω₀) (ν : Measure Ω₁) [IsProbabilityMeasure μ]
    (R₀ : Ω₀ → D) (R₁ : Ω₁ → D) (decode : D → Option Bool)
    (hs : ∀ d, 0 < μ {ω | R₀ ω = d} ↔ 0 < ν {ω | R₁ ω = d})
    (hterm : ∀ᵐ ω ∂μ, decode (R₀ ω) ≠ none) :
    0 < μ {ω | decode (R₀ ω) = some true} ∨
      0 < ν {ω | decode (R₁ ω) = some false} := by
  obtain ⟨ω,hp,ht⟩ := ((ae_positive_record_fiber μ R₀).and hterm).exists
  obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp ht
  cases b with
  | false =>
    right
    apply lt_of_lt_of_le ((hs (R₀ ω)).mp hp)
    apply measure_mono
    intro z hz
    change decode (R₁ z) = some false
    change R₁ z = R₀ ω at hz
    rw [hz]
    exact hb
  | true =>
    left
    apply lt_of_lt_of_le hp
    apply measure_mono
    intro z hz
    change decode (R₀ z) = some true
    change R₀ z = R₀ ω at hz
    rw [hz]
    exact hb

/-- The unit third-order effect contradicts the printed positive-base
hypothesis and the probability cap once all proper effects vanish. A native
consumer binds these numbers to its actual record probabilities. -/
theorem positive_base_excludes_unit_cube (p : Fin 8 → ℝ)
    (hbase : 0 < p 0) (hcap : p 7 ≤ 1)
    (h1 : p 1 - p 0 = 0) (h2 : p 2 - p 0 = 0) (h4 : p 4 - p 0 = 0)
    (h3 : p 3 - p 1 - p 2 + p 0 = 0) (h5 : p 5 - p 1 - p 4 + p 0 = 0)
    (h6 : p 6 - p 2 - p 4 + p 0 = 0) :
    p 7 - p 3 - p 5 - p 6 + p 1 + p 2 + p 4 - p 0 ≠ 1 := by
  intro h
  linarith

end
end MindFormal.CompanionNativeSupport
