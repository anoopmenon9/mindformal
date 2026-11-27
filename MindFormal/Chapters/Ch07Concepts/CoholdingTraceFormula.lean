import MindFormal.Chapters.Ch07Concepts.CoholdingRamp
set_option linter.style.header false

namespace MindFormal.ConceptPreparation
noncomputable section
open Set MeasureTheory

/-- CT1 C5's printed D4 solution during the finite linear ramp. -/
theorem rampTrace_before {lam t₀ t : ℝ} (hlam : 0 < lam) (ht₀ : 0 < t₀)
    (ht : 0 ≤ t) (htt₀ : t ≤ t₀) :
    rampTrace lam t₀ t = t / t₀ - (1 - Real.exp (-lam * t)) / (lam * t₀) := by
  let F := fun s : ℝ ↦ Real.exp (lam * s) * (s - 1 / lam) / t₀
  have hd (s : ℝ) : HasDerivAt F (Real.exp (lam * s) * (lam * (s / t₀))) s := by
    have hh := ((((hasDerivAt_id s).const_mul lam).exp).mul
      ((hasDerivAt_id s).sub_const (1 / lam))).div_const t₀
    apply hh.congr_deriv
    dsimp only [id]
    field_simp
    ring
  have hi : (∫ s in (0 : ℝ)..t, Real.exp (s * lam) * (lam * ramp t₀ s)) = F t - F 0 := by
    have he : (∫ s in (0 : ℝ)..t, Real.exp (s * lam) * (lam * ramp t₀ s)) =
        ∫ s in (0 : ℝ)..t, Real.exp (lam * s) * (lam * (s / t₀)) := by
      apply intervalIntegral.integral_congr
      intro s hs
      dsimp only
      rw [uIcc_of_le ht] at hs
      rw [ramp_linear ht₀ (hs.2.trans htt₀), mul_comm s lam]
    rw [he]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
      ((by fun_prop : Continuous fun s : ℝ ↦
        Real.exp (lam * s) * (lam * (s / t₀))).intervalIntegrable 0 t)
  simp only [rampTrace, rowScalar, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [hi]
  dsimp only [F]
  rw [show -(t * lam) = -(lam * t) by ring, Real.exp_neg,
    show -lam * t = -(lam * t) by ring, Real.exp_neg]
  simp only [mul_zero, Real.exp_zero, zero_sub, one_mul]
  field_simp [hlam.ne', ht₀.ne', Real.exp_ne_zero]
  ring

/-- The exact filtered lag on any prefix is controlled by the ramp's
integrated lag and one trace relaxation time. This uses D4's integrated
equation, so it retains the actual zero trace at the plain start. -/
theorem rampTrace_integral_lag {lam t₀ H : ℝ} (hlam : 0 < lam)
    (ht₀ : 0 < t₀) (hH : 0 ≤ H) :
    (∫ t in (0 : ℝ)..H, 1 - rampTrace lam t₀ t) ≤
      (∫ t in (0 : ℝ)..H, 1 - ramp t₀ t) + 1 / lam := by
  have hf : IntervalIntegrable (rampTrace lam t₀) volume 0 H :=
    (rampTrace_continuous lam t₀).intervalIntegrable 0 H
  have hz : IntervalIntegrable (ramp t₀) volume 0 H :=
    (ramp_continuous t₀).intervalIntegrable 0 H
  have hi : (∫ t in (0 : ℝ)..H,
      lam * (ramp t₀ t - rampTrace lam t₀ t)) = rampTrace lam t₀ H := by
    simpa only [rampTrace_zero, sub_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ rampTrace_hasDerivAt lam t₀ t)
        ((hz.sub hf).const_mul lam)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hz hf] at hi
  have hbound := (rampTrace_bounds hlam ht₀ hH).2
  rw [intervalIntegral.integral_sub intervalIntegrable_const hf,
    intervalIntegral.integral_sub intervalIntegrable_const hz]
  have hh : (∫ t in (0 : ℝ)..H, ramp t₀ t) -
      (∫ t in (0 : ℝ)..H, rampTrace lam t₀ t) ≤ 1 / lam :=
    (le_div_iff₀ hlam).mpr (by nlinarith)
  linarith

/-- The product lag needed by the full prediction and binding writers
is charged with both the activity ramp and D4 trace lag. -/
theorem ramp_product_lag {lam t₀ t : ℝ} (hlam : 0 < lam) (ht₀ : 0 < t₀) (ht : 0 ≤ t) :
    0 ≤ 1 - ramp t₀ t * rampTrace lam t₀ t ∧
      1 - ramp t₀ t * rampTrace lam t₀ t ≤
        (1 - ramp t₀ t) + (1 - rampTrace lam t₀ t) := by
  have hz := ramp_bounds ht₀ ht
  have hf := rampTrace_bounds hlam ht₀ ht
  constructor
  · nlinarith [mul_le_mul hz.2 hf.2 hf.1 zero_le_one]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hz.2) (sub_nonneg.mpr hf.2)]

end
end MindFormal.ConceptPreparation
