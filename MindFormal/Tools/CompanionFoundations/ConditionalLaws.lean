import MindFormal.Tools.CompanionFoundations.ReadLaws
set_option linter.style.header false

namespace MindFormal.CompanionFoundations
noncomputable section
open MeasureTheory Set

/-- The law of a read conditional on an event of positive probability. -/
def conditionalReadLaw {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (μ : Measure Ω) (C : Set Ω) (R : Ω → Y) : Measure Y :=
  (μ C)⁻¹ • (μ.restrict C).map R

/-- A read constant on a nonnull event has the corresponding Dirac
conditional law; the event, rather than a desired law, is supplied. -/
theorem conditionalReadLaw_of_const {Ω Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {C : Set Ω} (hC : MeasurableSet C) (hμC : μ C ≠ 0)
    (R : Ω → Y) (y : Y) (hy : ∀ ω ∈ C, R ω = y) :
    conditionalReadLaw μ C R = Measure.dirac y := by
  have he : R =ᵐ[μ.restrict C] fun _ ↦ y := by
    filter_upwards [ae_restrict_mem hC] with ω hω
    exact hy ω hω
  unfold conditionalReadLaw
  rw [Measure.map_congr he, Measure.map_const, Measure.restrict_apply_univ,
    smul_smul, ENNReal.inv_mul_cancel hμC (measure_ne_top μ C), one_smul]

end
end MindFormal.CompanionFoundations
