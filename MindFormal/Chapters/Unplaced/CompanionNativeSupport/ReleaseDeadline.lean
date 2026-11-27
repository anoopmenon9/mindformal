import MindFormal.Example.CompanionNativeSupport.ReleaseDeadline
import MindTag
set_option linter.style.header false

namespace MindFormal.CompanionNativeSupport
noncomputable section
open Set MeasureTheory
open ReleaseDeadline
open A617PaperConsumers.Formation (Billed billedRow)

/-- 08.20.3. For the original shared-start C=600 cue experiments with gain
.01, no primary input, all 54 innovations per copy and H=.21, one measurable
good event bounds all 108 native innovation paths by 10⁻⁵. Its escape price
is at most .000567. The bound holds for any joint coupling with the declared
Brownian marginals; no native event, margin or successful pattern is assumed. -/
@[clause "08.20" 3]
theorem result_08_20_3 {Ω : Type*} [MeasurableSpace Ω]
    (B₀ B₁ : EquationGround Ω ReleaseDeadline.Coord)
    (h₀ : CompletedEquationGround B₀) (h₁ : CompletedEquationGround B₁)
    (hμ : B₁.μ = B₀.μ) :
    ∃ E : Set Ω, MeasurableSet E ∧ B₀.μ.real Eᶜ ≤ 567 / 10 ^ 6 ∧
      ∀ ω ∈ E,
        (experiment B₀ h₀).own.data.toPhysicalNoiseData.Good ω ∧
        (experiment B₁ h₁).own.data.toPhysicalNoiseData.Good ω ∧
        ∀ t ∈ Icc (0 : ℝ) horizon, ∀ d : Billed,
          |((experiment B₀ h₀).supportHistory ω).driver t.toNNReal (billedRow d)| ≤ radius ∧
          |((experiment B₁ h₁).supportHistory ω).driver t.toNNReal (billedRow d)| ≤ radius :=
  native_pair_escape B₀ B₁ h₀ h₁ hμ

/-- 08.20.4. At identical coupling of the original Brownian data, the
constructed original shared mind, cue, start and both complete native records
agree at every observation. Equality of native records is derived from the
identical source data; no successful C path, event schedule or margin is supplied. -/
@[clause "08.20" 4]
theorem result_08_20_4 {Ω : Type*} [MeasurableSpace Ω]
    (B₀ B₁ : EquationGround Ω ReleaseDeadline.Coord)
    (h₀ : CompletedEquationGround B₀) (h₁ : CompletedEquationGround B₁)
    (hμ : B₁.μ = B₀.μ) (hℱ : B₁.filtration = B₀.filtration)
    (hb : B₁.brownian = B₀.brownian) :
    ∀ ω, (experiment B₁ h₁).supportHistory ω = (experiment B₀ h₀).supportHistory ω :=
  identical_native_records B₀ B₁ h₀ h₁ hμ hℱ hb

end
end MindFormal.CompanionNativeSupport
