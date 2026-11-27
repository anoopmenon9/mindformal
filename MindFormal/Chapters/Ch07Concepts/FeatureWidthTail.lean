import MindFormal.Chapters.Ch07Concepts.FeatureWidthReflection
import MindFormal.Tools.StoppedExponential
import MindFormal.Run.ScalarHitMeasurability
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.FeatureWidth
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open ItoFiltration ReflectedOU
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Unit → ℝ≥0 → Ω → ℝ}

/-- The original weighted integrand has the exact deterministic path bracket
almost surely. This proves the bracket premise used by the tail estimate. -/
theorem weighted_bracket {ν : ℝ} (hν : 0 < ν) (χ : ℝ) (H : ℝ≥0) :
    ∀ᵐ ω ∂μ, sqIntegral H
      (fun z (_ : Unit) ↦ weightedUnit (ℱ := ℱ) (μ := μ) hν.le χ H z) ω =
      ENNReal.ofReal (variance ν χ H) := by
  have ht : ∀ᵐ ω ∂μ, ∀ᵐ s ∂MathFin.ItoIntegralCLM.timeMeasure_T H,
      weightedUnit (ℱ := ℱ) (μ := μ) hν.le χ H (s,ω) = χ*Real.exp (ν*s) := by
    apply ae_ae_of_ae_predMeasure (ℱ := ℱ)
      (P := fun z ↦ weightedUnit (ℱ := ℱ) (μ := μ) hν.le χ H z = χ*Real.exp (ν*z.1))
    · let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact (Lp.stronglyMeasurable _).measurableSet_eq_fun (expPredictable ν χ)
    · exact weighted_loading hν.le χ H
  have hi : Integrable (fun s : ℝ ↦ (χ*Real.exp (ν*s))^2)
      (volume.restrict (Ioc (0 : ℝ) H)) :=
    ((by fun_prop : Continuous (fun s : ℝ ↦ (χ*Real.exp (ν*s))^2)).intervalIntegrable
      (μ := volume) 0 H).1
  have hp := time_coe_preserving H
  have he : (∫ s, (χ*Real.exp (ν*(s : ℝ)))^2 ∂MathFin.ItoIntegralCLM.timeMeasure_T H) =
      variance ν χ H := by
    calc
      _ = ∫ s, (χ*Real.exp (ν*s))^2 ∂Measure.map NNReal.toReal
          (MathFin.ItoIntegralCLM.timeMeasure_T H) :=
        (integral_map hp.measurable.aemeasurable
          (by rw [hp.map_eq]; exact hi.aestronglyMeasurable)).symm
      _ = _ := by rw [hp.map_eq,weighted_energy hν χ H]
  filter_upwards [ht] with ω hω
  calc
    _ = ∫⁻ s, ENNReal.ofReal ((χ*Real.exp (ν*(s : ℝ)))^2)
        ∂MathFin.ItoIntegralCLM.timeMeasure_T H := by
      apply lintegral_congr_ae
      filter_upwards [hω] with s hs
      simp only [Fintype.sum_unique,hs,Real.enorm_eq_ofReal_abs,
        ← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]
    _ = ENNReal.ofReal (∫ s, (χ*Real.exp (ν*(s : ℝ)))^2
        ∂MathFin.ItoIntegralCLM.timeMeasure_T H) :=
      (ofReal_integral_eq_lintegral_ofReal (hp.integrable_comp_of_integrable hi)
        (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
    _ = _ := congrArg ENNReal.ofReal he

/-- Two tails for the original weighted martingale, with exact V. -/
theorem weighted_tail (hB : BrownianFiltration μ ℱ B) {ν χ a : ℝ}
    (hν : 0 < ν) (hχ : 0 < χ) {H : ℝ≥0} (hH : 0 < H) (ha : 0 < a) :
    μ.real {ω | ∃ t ≤ H, a ≤ |integralProcess ν χ (B ()) t ω|} ≤
      2*Real.exp (-a^2/(2*variance ν χ H)) := by
  have hV : 0 < variance ν χ H := clock_pos hν hχ hH
  have hs : {ω | ∃ t ≤ H, a ≤ |integralProcess ν χ (B ()) t ω|} ≤ᵐ[μ]
      {ω | (∃ t ≤ H, a ≤ |itoVecCont B H
        (fun _ ↦ weightedUnit (ℱ := ℱ) (μ := μ) hν.le χ H) t ω|) ∧
        sqIntegral H (fun z (_ : Unit) ↦ weightedUnit (ℱ := ℱ) (μ := μ) hν.le χ H z) ω ≤
          ENNReal.ofReal (variance ν χ H)} := by
    filter_upwards [weighted_integral_all hB hν.le χ H,weighted_bracket (ℱ := ℱ) (μ := μ) hν χ H]
      with ω hi hq hmem
    obtain ⟨t,ht,hat⟩ := hmem
    exact ⟨⟨t,ht,by rw [hi t ht]; exact hat⟩,hq.le⟩
  have hm := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hs)
  have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (itoVecCont_exp_bound_abs hB (fun _ ↦ weightedUnit hν.le χ H) le_rfl ha hV)
  rw [ENNReal.toReal_ofReal (by positivity)] at hb
  exact hm.trans hb

omit mΩ in
/-- Original Brownian driver identification lifts to the SAME weighted source.
Only primitive innovations are identified, not a path or passage outcome. -/
theorem lift_noise {H : ℝ≥0} (ν χ : ℝ) (w : C(HorizonTime (H : ℝ),ℝ))
    (ω : Ω) (hw : ∀ t : HorizonTime (H : ℝ), w t = χ*(B () ⟨t,t.property.1⟩ ω-B () 0 ω))
    (t : HorizonTime (H : ℝ)) :
    lift H.coe_nonneg ν w t = integralProcess ν χ (B ()) ⟨t,t.property.1⟩ ω := by
  change Real.exp (ν*t)*w t-_ = _
  unfold integralProcess
  rw [hw t]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le t.property.1] at hs
  let r : HorizonTime (H : ℝ) := ⟨s,hs.1,hs.2.trans t.property.2⟩
  dsimp only
  rw [show w.IccExtend H.coe_nonneg s = w r from Set.IccExtend_val H.coe_nonneg w r,hw r]
  have hsnn : (⟨(r : ℝ),r.property.1⟩ : ℝ≥0) = s.toNNReal := by
    apply Subtype.ext
    exact (Real.coe_toNNReal _ hs.1).symm
  rw [hsnn]

/-- Strict path allowance, including endpoint contact, by attainment on the
compact horizon. This avoids changing a weak hit into a strict hit. -/
theorem weighted_deviation_strict {H start target a : ℝ} (hH : 0 ≤ H)
    (ν : ℝ≥0) (hs : 0 ≤ start) (hT : 0 ≤ target)
    (w : C(HorizonTime H,ℝ)) (hw0 : w ⟨0,le_rfl,hH⟩ = 0)
    (hw : ∀ s, |lift hH ν w s| < a) (t : HorizonTime H) :
    |scalarOU hH ν target start w t-referenceActivity ν target start t| < 2*a := by
  let : Nonempty (HorizonTime H) := ⟨⟨0,le_rfl,hH⟩⟩
  obtain ⟨s,_,hmax⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty : (univ : Set (HorizonTime H)).Nonempty)
    (lift hH ν w).continuous.abs.continuousOn
  have hb := weighted_reflection_comparison hH ν hs hT w hw0 t (abs_nonneg (lift hH ν w s))
    (fun u _ ↦ hmax (mem_univ u))
  exact hb.trans_lt (by nlinarith [hw s])

end
end MindFormal.FeatureWidth
