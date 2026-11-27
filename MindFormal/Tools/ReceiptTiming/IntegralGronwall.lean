import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory

/-- The perturbation estimate depends on the integral of the coefficient,
so a small tail in L1 stays small on an arbitrarily long subsequent block. -/
theorem integral_gronwall {H A : ℝ} (hH : 0 ≤ H)
    (k D : ℝ → ℝ) (hk : Continuous k) (hD : Continuous D)
    (hk0 : ∀ t ∈ Icc 0 H, 0 ≤ k t)
    (hineq : ∀ t ∈ Icc 0 H, D t ≤ A+∫ s in (0:ℝ)..t,k s*D s) :
    ∀ t ∈ Icc 0 H, D t ≤ A*Real.exp (∫ s in (0:ℝ)..t,k s) := by
  let K := fun t : ℝ ↦ ∫ s in (0:ℝ)..t,k s
  let F := fun t : ℝ ↦ A+∫ s in (0:ℝ)..t,k s*D s
  have hdK (t : ℝ) : HasDerivAt K (k t) t :=
    intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable _ _)
      hk.stronglyMeasurable.stronglyMeasurableAtFilter hk.continuousAt
  have hdF (t : ℝ) : HasDerivAt F (k t*D t) t :=
    (intervalIntegral.integral_hasDerivAt_right ((hk.mul hD).intervalIntegrable _ _)
      (hk.mul hD).stronglyMeasurable.stronglyMeasurableAtFilter
      (hk.mul hD).continuousAt).const_add A
  let G := fun t : ℝ ↦ Real.exp (-K t)*F t
  have hdG (t : ℝ) :
      HasDerivAt G (Real.exp (-K t)*k t*(D t-F t)) t := by
    convert ((hdK t).neg.exp.mul (hdF t)) using 1
    dsimp only [Pi.neg_apply]
    ring
  have hanti : AntitoneOn G (Icc 0 H) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 H)
      (fun t _ ↦ (hdG t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hdG t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(hdG t).deriv]
    have ht' : t ∈ Icc 0 H := interior_subset ht
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (Real.exp_pos _).le (hk0 t ht')) (sub_nonpos.mpr (hineq t ht'))
  intro t ht
  have hb := hanti ⟨le_rfl,hH⟩ ht ht.1
  have hG0 : G 0=A := by simp [G,F,K]
  rw [hG0] at hb
  have hm := mul_le_mul_of_nonneg_left hb (Real.exp_pos (K t)).le
  have he : Real.exp (K t)*G t=F t := by
    simp [G,← mul_assoc,← Real.exp_add]
  rw [he] at hm
  exact (hineq t ht).trans (by simpa only [F,K,mul_comm] using hm)

end
end MindFormal.ReceiptTiming
