import MindFormal.Tools.ReflectedRestart
set_option linter.style.header false

/-!
02.12: exact restart and restriction of reflected ordinary integral equations.
All coordinates, including signed learning coordinates, are retained. These
are identities for continuous additive drivers, hence the constant-amplitude
stochastic class. Coupling to native events remains a separate construction.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory

/-- 02.12: an integrable finite-dimensional real vector forcing remains
integrable on every prefix of its nonnegative horizon. No global growth or
continuity of the forcing is needed. -/
theorem forcing_prefix_integrable {H : ℝ} {I : Type*} [Fintype I]
    (hH : 0 ≤ H) (a : HorizonTime H) (f : ℝ → I → ℝ)
    (hf : IntervalIntegrable f volume 0 H) : IntervalIntegrable f volume 0 (a : ℝ) := by
  apply hf.mono_set
  rw [uIcc_of_le a.property.1, uIcc_of_le hH]
  exact Icc_subset_Icc le_rfl a.property.2

/-- 02.12: reflected start-plus-integral-plus-driver paths restrict exactly
to the corresponding equation on a shorter horizon. The forcing is merely
interval integrable on H>=0, coordinates finite, the driver continuous, and
the floor mask and start arbitrary; the chosen prefix endpoint lies in [0,H]. -/
theorem reflectedForcing_prefix {H : ℝ} {I : Type*} [Fintype I]
    (hH : 0 ≤ H) (a : HorizonTime H) (reflect : I → Bool)
    (f : ℝ → I → ℝ) (hf : IntervalIntegrable f volume 0 H)
    (start : I → ℝ) (w : C(HorizonTime H, I → ℝ)) :
    reflectedForcing a.property.1 reflect f (forcing_prefix_integrable hH a f hf)
      start (prefixPath a w) = prefixPath a (reflectedForcing hH reflect f hf start w) := by
  unfold reflectedForcing
  rw [← productReflection_prefix]
  apply congrArg (productReflection reflect)
  ext t i
  rfl

end
end MindFormal
