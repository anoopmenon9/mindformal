import MindFormal.Run.ActualWriting
import MindFormal.Tools.ExponentialDose
import Mathlib.Analysis.Calculus.MeanValue
set_option linter.style.header false

/-! Pathwise scalar contrast calculation for the source's shared-noise examples. -/
namespace MindFormal.PageReductions
noncomputable section
open Set MeasureTheory

/-- Subtracting two equal innovations leaves an ordinary linear equation.
This lemma solves that equation; it does not assume the retained contrast. -/
theorem contrast_integral_solution {w a : ℝ → ℝ} {H : ℝ}
    (hH : 0 ≤ H) (hw : Continuous w) (ha : Continuous a)
    (he : ∀ t ∈ Icc 0 H, w t = w 0 + ∫ s in (0 : ℝ)..t, a s * w s) :
    w H = w 0 * Real.exp (∫ s in (0 : ℝ)..H, a s) := by
  let A := fun t ↦ ∫ s in (0 : ℝ)..t, a s
  have hdA (t : ℝ) : HasDerivAt A (a t) t :=
    intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable _ _)
      ha.aestronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt
  have hAw : Continuous A := (intervalIntegral.differentiable_integral_of_continuous ha).continuous
  have hprod : Continuous (fun t ↦ a t * w t) := ha.mul hw
  have hdw (t : ℝ) (ht : t ∈ Icc 0 H) :
      HasDerivWithinAt w (a t * w t) (Icc 0 H) t := by
    have hd := (intervalIntegral.integral_hasDerivAt_right (hprod.intervalIntegrable 0 t)
      hprod.aestronglyMeasurable.stronglyMeasurableAtFilter hprod.continuousAt).const_add (w 0)
    exact hd.hasDerivWithinAt.congr_of_mem (fun u hu ↦ he u hu) ht
  have hc : Continuous (fun t ↦ w t * Real.exp (-A t)) := hw.mul (Real.continuous_exp.comp hAw.neg)
  have hz := constant_of_has_deriv_right_zero (a := 0) (b := H) hc.continuousOn
    (fun t ht ↦ show HasDerivWithinAt (fun u ↦ w u * Real.exp (-A u)) 0 (Ici t) t from by
      have hd := ((hdw t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht)).mul ((hdA t).neg.exp.hasDerivWithinAt)
      convert hd using 1
      ring)
  have hh := hz H ⟨hH, le_rfl⟩
  have hm := congrArg (fun z : ℝ ↦ z * Real.exp (A H)) hh
  have hinv : Real.exp (-A H) * Real.exp (A H) = 1 := by rw [← Real.exp_add]; simp
  simpa [A, mul_assoc, hinv] using hm

/-- The exponent printed in 25.1 part 6 is the integral of C(C'-C). -/
theorem contrast_exponent {C D : ℝ → ℝ} {H : ℝ} (hH : 0 ≤ H)
    (hC : Continuous C) (hD : Continuous D)
    (hd : ∀ t ∈ Ici 0, HasDerivWithinAt C (D t) (Ici 0) t) :
    (∫ t in (0 : ℝ)..H, C t * (D t - C t)) =
      (C H ^ 2 - C 0 ^ 2) / 2 - ∫ t in (0 : ℝ)..H, C t ^ 2 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hH
    ((hC.pow 2).div_const 2).continuousOn
    (fun t ht ↦ show HasDerivWithinAt (fun u ↦ C u ^ 2 / 2)
      (C t * D t) (Ioi t) t from by
        convert (((hd t ht.1.le).pow 2).div_const 2).mono
          (show Ioi t ⊆ Ici 0 from fun u hu ↦ ht.1.le.trans (le_of_lt hu)) using 1; ring)
    ((hC.mul hD).intervalIntegrable _ _)
  calc
    _ = (∫ t in (0 : ℝ)..H, C t * D t) - ∫ t in (0 : ℝ)..H, C t ^ 2 := by
      have hs := intervalIntegral.integral_sub (μ := volume)
        (a := (0 : ℝ)) (b := H) ((hC.mul hD).intervalIntegrable 0 H)
        ((hC.pow 2).intervalIntegrable 0 H)
      change (∫ t in (0 : ℝ)..H, C t * D t - C t ^ 2) =
        (∫ t in (0 : ℝ)..H, C t * D t) - ∫ t in (0 : ℝ)..H, C t ^ 2 at hs
      rw [← hs]
      apply intervalIntegral.integral_congr
      intro t _
      ring
    _ = _ := by rw [h]; simp only [Pi.pow_apply]; ring

end
end MindFormal.PageReductions
