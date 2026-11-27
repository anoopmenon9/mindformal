import MindFormal.Example.PageOrder
set_option linter.style.header false

/-! Six original innovation rows, with a derived twelve-tail failure bill. -/
namespace MindFormal.PageOrder
noncomputable section
open Set MeasureTheory PageFamily
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω (Coord 2))
  (hB : CompletedEquationGround B) (forward : Bool)
local notation "E" => experimentWorld parameters B hB horizon (world forward B)

theorem noise_price : B.μ.real ((E).ownExcursion billedRow (fun _ ↦ noiseLevel)
    (fun _ ↦ 0) horizon) ≤ 12 * Real.exp (-125000) := by
  have h := billed_excursion_price parameters B hB horizon (world forward B)
    (by norm_num [noiseLevel] : 0 < noiseLevel) (by norm_num [horizon, trainEnd, queryLength])
  norm_num only [Nat.cast_ofNat] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  norm_num [noiseLevel, parameters, PageRole.parameters, horizon, trainEnd, queryLength]

end
end MindFormal.PageOrder
