import MindFormal.Equations.AssembledDrift
import MindFormal.Run.ActualScalarPassage
import MindFormal.Run.FrozenRun
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- SE1, SI1: primitive data, verified reference/control,
complete stopped target enclosure, and identification of the primitive scalar
innovation. No solved run, passage distribution or event probability is supplied. -/
structure LiveSearchData where
  C : LiveData Ω N n T Λ J 𝒩
  item : Fin N
  need : ℝ
  lo : ℝ
  hi : ℝ
  start : ℝ
  sigma : ℝ
  enclosure : ScalarTargetEnclosure C.control item need lo hi
  horizon_pos : 0 < C.horizon
  lower_nonneg : 0 ≤ lo
  upper_nonneg : 0 ≤ hi
  start_nonneg : 0 ≤ start
  noise_pos : 0 < sigma
  initial : ∀ z, mindActivity (C.data.toPhysicalNoiseData.start z).val item = start
  brownian : ℝ≥0 → Ω → ℝ
  brownian_spec : IsBrownianReal brownian C.data.toPhysicalNoiseData.μ
  noise_identity : ∀ᵐ z ∂C.data.toPhysicalNoiseData.μ,
    ∀ t : HorizonTime (C.horizon : ℝ),
    actualScalarDriver C.data.toPhysicalNoiseData C.horizon item z t -
      actualScalarDriver C.data.toPhysicalNoiseData C.horizon item z
        ⟨0,le_rfl,C.horizon.coe_nonneg⟩ = sigma*brownian ⟨t,t.property.1⟩ z

end
end MindFormal
