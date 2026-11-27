import MindFormal.Tools.IntegralRestart

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory

/-- Values at the two endpoint instants do not change a reflected integral
path. This keeps strict-past pulse conventions in piecewise comparisons. -/
theorem reflectedForcing_congr_Ioo {H : ℝ} {I : Type*} [Fintype I]
    (hH : 0 ≤ H) (reflect : I → Bool) (f g : ℝ → I → ℝ)
    (hf : IntervalIntegrable f volume 0 H) (hg : IntervalIntegrable g volume 0 H)
    (start : I → ℝ) (w : C(HorizonTime H, I → ℝ))
    (he : EqOn f g (Ioo 0 H)) :
    reflectedForcing hH reflect f hf start w = reflectedForcing hH reflect g hg start w := by
  unfold reflectedForcing
  apply congrArg (productReflection reflect)
  ext t i
  change (start + (∫ s in (0 : ℝ)..(t : ℝ), f s) + w t) i =
    (start + (∫ s in (0 : ℝ)..(t : ℝ), g s) + w t) i
  rw [intervalIntegral.integral_congr_Ioo_of_le t.property.1
    (fun s hs ↦ he ⟨hs.1, hs.2.trans_le t.property.2⟩)]

end
end MindFormal.A695LearningValue
