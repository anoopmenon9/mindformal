import MindFormal.Run.OwnNoiseToolkit.NativeAdaptation
import MindFormal.Chapters.Ch05.RetellingHistory
set_option linter.style.header false

/-! Progressiveness of the actual F2 loss, derived through the native
input/state/gain construction on the original full filtration. -/
namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- The actual F2 loss retains the changing common gain. Progressiveness
is derived from the native construction, rather than a hypothesis on it. -/
theorem constructed_detailLoss_progressive (S : PhysicalNoiseData Ω N n T Λ J 𝒩)
    (d c : Fin N) :
    Progressive S.filtration (fun t ω ↦ Retelling.detailLoss (S.globalData ω) d c t) := by
  intro H
  have hg := constructed_gain_progressive S H
  have hp := constructed_presence_progressive S c H
  have hxc := constructed_activity_progressive S c H
  have hxd := constructed_activity_progressive S d H
  let beta := S.data.β
  have hm := by
    let : MeasurableSpace Ω := S.filtration H
    exact hg.mul (((stronglyMeasurable_const (b := 1-beta)).mul hp).mul hxc |>.add
      ((stronglyMeasurable_const (b := beta)).mul hxd))
  exact hm


end
end MindFormal
