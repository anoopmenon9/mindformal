import MindFormal.Example.AstraCarried.Coefficients
import MindFormal.Tools.PairedReflection
import MindFormal.Tools.AstraCarried.TraceBudget

set_option linter.style.header false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
variable {N : ℕ}

/-- D4 is solved once over the entire calendar, including every switch. -/
def calendarTrace (P : Parameters) (x : ℝ → Fin N → ℝ) (t : ℝ) (i : Fin N) : ℝ :=
  expConv P.rate 0 (fun s ↦ x s i) t

theorem calendarTrace_zero (P : Parameters) (x : ℝ → Fin N → ℝ) :
    calendarTrace P x 0 = 0 := by
  ext i
  exact expConv_zero _ _ _

theorem calendarTrace_hasDerivAt (P : Parameters) {x : ℝ → Fin N → ℝ}
    (hx : Continuous x) (i : Fin N) (t : ℝ) :
    HasDerivAt (fun t ↦ calendarTrace P x t i)
      ((P.rate : ℝ) * (x t i - calendarTrace P x t i)) t :=
  expConv_hasDerivAt_continuous ((continuous_apply i).comp hx) _ _ _

theorem calendarTrace_continuous (P : Parameters) {x : ℝ → Fin N → ℝ}
    (hx : Continuous x) : Continuous (calendarTrace P x) := by
  apply continuous_pi
  intro i
  exact continuous_iff_continuousAt.mpr fun t ↦
    (calendarTrace_hasDerivAt P hx i t).continuousAt

theorem calendarTrace_ac (P : Parameters) {x : ℝ → Fin N → ℝ}
    (hx : Continuous x) {H : ℝ} (hH : 0 ≤ H) (i : Fin N) :
    AbsolutelyContinuousOnInterval (fun t ↦ calendarTrace P x t i) 0 H :=
  (expConv_integral hH (((continuous_apply i).comp hx).intervalIntegrable 0 H)).1

theorem calendarTrace_bounds (P : Parameters) {x : ℝ → Fin N → ℝ}
    (hx : Continuous x) {H X t : ℝ} (hX : 0 ≤ X) (ht : t ∈ Icc 0 H)
    (hxB : ∀ s ∈ Icc 0 H, ∀ i, x s i ∈ Icc 0 X) (i : Fin N) :
    calendarTrace P x t i ∈ Icc 0 X := by
  have hlam : 0 < (P.rate : ℝ) := by exact_mod_cast P.rate_pos
  simpa only [calendarTrace, max_eq_right hX, mem_Icc, Function.comp_apply] using
    expConv_bounds (T := fun s ↦ x s i) hlam ht.1 (le_refl (0 : ℝ))
    (((continuous_apply i).comp hx).intervalIntegrable 0 t)
    (fun s hs ↦ (hxB s ⟨hs.1, hs.2.trans ht.2⟩ i).1)
    (fun s hs ↦ (hxB s ⟨hs.1, hs.2.trans ht.2⟩ i).2)

theorem calendarTrace_integral (P : Parameters) {x : ℝ → Fin N → ℝ}
    (hx : Continuous x) (i : Fin N) (t : ℝ) :
    calendarTrace P x t i = ∫ s in (0 : ℝ)..t,
      (P.rate : ℝ) * (x s i - calendarTrace P x s i) := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ calendarTrace_hasDerivAt P hx i s)
    ((continuous_const.mul (((continuous_apply i).comp hx).sub
      ((continuous_apply i).comp (calendarTrace_continuous P hx)))).intervalIntegrable 0 t)
  simpa only [calendarTrace_zero, Pi.zero_apply, sub_zero] using hi.symm

end
end MindFormal.AstraCarried
