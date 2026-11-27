import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

set_option linter.style.header false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory Filter

/-- An exponential upper tail gives an exponential moment at every
strictly smaller positive rate. This is the layer-cake calculation used
for compact Brownian suprema; the moment is a conclusion. -/
theorem integrable_exp_of_exponential_tail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hm : Measurable X) (hn : ∀ ω, 0 ≤ X ω) {A k C : ℝ}
    (hC : 0 < C) (hCk : C < k)
    (htail : ∀ t : ℝ, 0 < t → μ.real {ω | t ≤ X ω} ≤ A * Real.exp (-k*t)) :
    Integrable (fun ω ↦ Real.exp (C*X ω)) μ := by
  let g := fun t : ℝ ↦ C*Real.exp (C*t)
  have hg : Continuous g := by fun_prop
  have hp (x : ℝ) : (∫ t in (0 : ℝ)..x, g t) = Real.exp (C*x)-1 := by
    have hd (t : ℝ) : HasDerivAt (fun s : ℝ ↦ Real.exp (C*s)) (g t) t := by
      simpa only [g,id_eq,mul_one,mul_comm] using ((hasDerivAt_id t).const_mul C).exp
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hd t) (hg.intervalIntegrable 0 x)
  have hnonneg (ω : Ω) : 0 ≤ Real.exp (C*X ω)-1 := by
    have := Real.one_le_exp_iff.mpr (mul_nonneg hC.le (hn ω))
    linarith
  have hl := lintegral_comp_eq_lintegral_meas_le_mul μ
    (Eventually.of_forall hn) hm.aemeasurable
    (fun t _ ↦ hg.intervalIntegrable 0 t)
    (Eventually.of_forall fun _ ↦ mul_nonneg hC.le (Real.exp_pos _).le)
  simp_rw [hp] at hl
  have hi : IntegrableOn (fun t : ℝ ↦ A*C*Real.exp ((C-k)*t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (sub_neg.mpr hCk) 0).const_mul _
  have hb : (∫⁻ ω, ENNReal.ofReal (Real.exp (C*X ω)-1) ∂μ) < ⊤ := by
    rw [hl]
    apply lt_of_le_of_lt (lintegral_mono_ae ?_) hi.lintegral_lt_top
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h := htail t ht
    have he : μ {ω | t ≤ X ω} = ENNReal.ofReal (μ.real {ω | t ≤ X ω}) := by
      rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [he,← ENNReal.ofReal_mul (measureReal_nonneg)]
    dsimp only [g]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (A*Real.exp (-k*t))*(C*Real.exp (C*t)) :=
        mul_le_mul_of_nonneg_right h (by positivity)
      _ = A*C*Real.exp ((C-k)*t) := by
        rw [show A*Real.exp (-k*t)*(C*Real.exp (C*t)) =
          A*C*(Real.exp (-k*t)*Real.exp (C*t)) by ring,← Real.exp_add]
        congr 2
        ring
  have hj : Integrable (fun ω ↦ Real.exp (C*X ω)-1) μ :=
    (lintegral_ofReal_ne_top_iff_integrable
      ((hm.const_mul C).exp.sub_const 1).aestronglyMeasurable
      (Eventually.of_forall hnonneg)).mp hb.ne
  apply (hj.add (integrable_const (1 : ℝ))).congr
  exact Eventually.of_forall fun ω ↦ by
    change Real.exp (C*X ω)-1+1=Real.exp (C*X ω)
    ring

end
end MindFormal.A695LearningValue
