import MindFormal.Chapters.Ch07Concepts.CoholdingRamp
import MindFormal.Example.Coholding.Primitives
set_option linter.style.header false

namespace MindFormal.ConceptPreparation
noncomputable section
open Set MeasureTheory
open CoholdingExample

variable {N : ℕ}

/-- D4 is solved once across the whole calendar. In particular, a
switch of coheld group does not reset any trace coordinate. -/
def calendarTrace (P : Parameters) (x : ℝ → Fin N → ℝ) (t : ℝ) (i : Fin N) : ℝ :=
  rowScalar (fun _ ↦ (P.rate : ℝ)) (fun s ↦ (P.rate : ℝ) * x s i) t

theorem calendarTrace_zero (P : Parameters) (x : ℝ → Fin N → ℝ) :
    calendarTrace P x 0 = 0 := by
  ext i
  exact rowScalar_zero _ _

theorem calendarTrace_continuous (P : Parameters) {x : ℝ → Fin N → ℝ}
    (hx : Continuous x) : Continuous (calendarTrace P x) := by
  apply continuous_pi
  intro i
  exact rowScalar_continuous continuous_const
    (continuous_const.mul ((continuous_apply i).comp hx))

theorem calendarTrace_hasDerivAt (P : Parameters) {x : ℝ → Fin N → ℝ}
    (hx : Continuous x) (i : Fin N) (t : ℝ) :
    HasDerivAt (fun t ↦ calendarTrace P x t i)
      ((P.rate : ℝ) * (x t i - calendarTrace P x t i)) t := by
  apply (rowScalar_hasDerivAt (γ := fun _ ↦ (P.rate : ℝ))
    (F := fun s ↦ (P.rate : ℝ) * x s i) continuous_const
    (by fun_prop) t).congr_deriv
  dsimp only [calendarTrace, Pi.mul_apply, Function.comp_apply]
  ring

theorem calendarTrace_ac (P : Parameters) {x : ℝ → Fin N → ℝ}
    (hx : Continuous x) (H : ℝ) (i : Fin N) :
    AbsolutelyContinuousOnInterval (fun t ↦ calendarTrace P x t i) 0 H :=
  rowScalar_ac continuous_const (continuous_const.mul ((continuous_apply i).comp hx)) H

theorem calendarTrace_eq_expConv (P : Parameters) (x : ℝ → Fin N → ℝ)
    (i : Fin N) (t : ℝ) :
    calendarTrace P x t i = expConv P.rate 0 (fun s ↦ x s i) t := by
  simp only [calendarTrace, rowScalar, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, expConv, zero_add]
  have hi : (∫ s in (0 : ℝ)..t, Real.exp (s * P.rate) * ((P.rate : ℝ) * x s i)) =
      (P.rate : ℝ) * ∫ s in (0 : ℝ)..t, Real.exp ((P.rate : ℝ) * s) * x s i := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    dsimp only
    rw [mul_comm s (P.rate : ℝ)]
    ring
  rw [hi, show -(t * (P.rate : ℝ)) = -(P.rate : ℝ) * t by ring]

/-- The full carried D4 calendar stays physical and pays only the
activity ceiling, even when many ramp and gap phases occur. -/
theorem calendarTrace_bounds (P : Parameters) {x : ℝ → Fin N → ℝ}
    (hx : Continuous x) {H X t : ℝ} (hX : 0 ≤ X) (ht : t ∈ Icc 0 H)
    (hxB : ∀ s ∈ Icc 0 H, ∀ i, x s i ∈ Icc 0 X) (i : Fin N) :
    calendarTrace P x t i ∈ Icc 0 X := by
  have hlam : 0 < (P.rate : ℝ) := by exact_mod_cast P.rate_pos
  rw [calendarTrace_eq_expConv]
  simpa only [max_eq_right hX, mem_Icc, Function.comp_apply] using
    expConv_bounds (T := fun s ↦ x s i) hlam ht.1 (le_refl (0 : ℝ))
    (((continuous_apply i).comp hx).intervalIntegrable 0 t)
    (fun s hs ↦ (hxB s ⟨hs.1, hs.2.trans ht.2⟩ i).1)
    (fun s hs ↦ (hxB s ⟨hs.1, hs.2.trans ht.2⟩ i).2)

/-- The calendar's D4 integral equation is proved from its explicit
quadrature, with the trace carried through every intermediate phase. -/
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
end MindFormal.ConceptPreparation
