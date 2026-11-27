import MindFormal.Tools.A617Settling.GainDensity
set_option linter.style.header false

namespace MindFormal.A617Settling
noncomputable section
open MeasureTheory
variable {X : Type*} [MeasurableSpace X] {u f v w : X → ℝ}

theorem measurable_gainPair (hu : Measurable u) (hf : Measurable f)
    (hv : Measurable v) (hw : Measurable w) :
    Measurable (fun x ↦ gainPair (u x) (f x) (v x) (w x)) := by
  unfold gainPair Saturation.ratio
  have h1 := (hu.add (hf.mul hv)).pow_const 2
  have h2 := (hu.add (hf.mul hw)).pow_const 2
  exact measurable_const.add
    (((h1.div (measurable_const.add h1)).add (h2.div (measurable_const.add h2))).div_const 4)

end
end MindFormal.A617Settling
