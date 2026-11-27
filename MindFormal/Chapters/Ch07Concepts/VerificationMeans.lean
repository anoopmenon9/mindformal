import MindFormal.Chapters.Ch07Concepts.ConceptRuns
import MindFormal.Tools.Moments
set_option linter.style.header false
set_option linter.style.whitespace false

/-! IL2.3 retains correctness conditioning and the uncensored response
tail. A high-probability window alone never identifies a response mean. -/
namespace MindFormal.Concepts
noncomputable section
open Set MeasureTheory
attribute [local instance] Classical.propDecidable

theorem correct_time_mean {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (good correct : Set Ω)
    (hg : MeasurableSet good) (hc : MeasurableSet correct)
    (X : Ω → ℝ) (hX : Measurable X) (integrable : IntegrableOn X correct μ)
    (nonnegative : ∀ z, 0≤X z) {l h H ε b : ℝ}
    (hl : 0≤l) (hlh : l≤h) (hhH : h≤H) (hε : ε<1)
    (failure : μ.real goodᶜ≤ε)
    (window : ∀ᵐ z ∂μ, z∈good → z∈correct ∧ X z∈Icc l h)
    (tail : (∫ z in {z | H<X z ∧ z∈correct}, X z ∂μ)≤b) :
    1-ε≤μ.real correct ∧
    (1-ε)*l≤(∫ z in correct, X z ∂μ)/μ.real correct ∧
    (∫ z in correct, X z ∂μ)/μ.real correct≤(h+H*ε+b)/(1-ε) := by
  have hh : 0≤h := hl.trans hlh
  have hH : 0≤H := hh.trans hhH
  have hgood : 1-ε≤μ.real good := by
    have := probReal_add_probReal_compl (μ := μ) hg
    linarith
  have hsubset : good≤ᵐ[μ] correct := window.mono fun z hz hzg ↦ (hz hzg).1
  have hmass : 1-ε≤μ.real correct :=
    hgood.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsubset))
  have hcp : 0<μ.real correct := lt_of_lt_of_le (by linarith) hmass
  have hc1 : μ.real correct≤1 := by simp
  have ht : MeasurableSet {z | H<X z ∧ z∈correct} :=
    (measurableSet_lt measurable_const hX).inter hc
  have ic : Integrable (correct.indicator X) μ := (integrable_indicator_iff hc).mpr integrable
  have it : Integrable ({z | H<X z ∧ z∈correct}.indicator X) μ :=
    (integrable_indicator_iff ht).mpr (integrable.mono_set fun _ hz ↦ hz.2)
  have low : μ.real good*l≤∫ z in correct,X z ∂μ := by
    rw [← smul_eq_mul,← setIntegral_const,← integral_indicator hg,← integral_indicator hc]
    apply integral_mono_ae ((integrable_const l).indicator hg) ic
    filter_upwards [window] with z hz
    by_cases hzg : z∈good
    · have hw := hz hzg
      simp only [indicator_of_mem hzg,indicator_of_mem hw.1]
      exact hw.2.1
    · simp only [indicator_of_notMem hzg]
      exact indicator_nonneg (fun z _ ↦ nonnegative z) z
  have high : (∫ z in correct,X z ∂μ)≤h+H*ε+b := by
    have pointwise : correct.indicator X ≤ᵐ[μ]
        (fun z ↦ good.indicator (fun _ ↦ h) z+
          goodᶜ.indicator (fun _ ↦ H) z+
          {z | H<X z ∧ z∈correct}.indicator X z) := by
      filter_upwards [window] with z hz
      by_cases hzg : z∈good
      · have hw := hz hzg
        have hzt : z∉{z | H<X z ∧ z∈correct} := by
          intro ht'; exact not_lt_of_ge (hw.2.2.trans hhH) ht'.1
        simp only [indicator_of_mem hzg,indicator_of_notMem (show z∉goodᶜ from fun hz' ↦ hz' hzg),
          indicator_of_mem hw.1,indicator_of_notMem hzt,add_zero]
        exact hw.2.2
      · have hzg' : z∈goodᶜ := hzg
        simp only [indicator_of_notMem hzg,indicator_of_mem hzg',zero_add]
        by_cases hzc : z∈correct
        · rw [indicator_of_mem hzc]
          by_cases hx : H<X z
          · rw [indicator_of_mem (show z∈{z | H<X z ∧ z∈correct} from ⟨hx,hzc⟩)]
            linarith
          · rw [indicator_of_notMem (show z∉{z | H<X z ∧ z∈correct} from fun hz ↦ hx hz.1)]
            simpa using le_of_not_gt hx
        · rw [indicator_of_notMem hzc]
          exact add_nonneg hH (indicator_nonneg (fun z _ ↦ nonnegative z) z)
    have hb := integral_mono_ae ic
      (((integrable_const h).indicator hg).add ((integrable_const H).indicator hg.compl)
        |>.add it) pointwise
    change (∫ z,correct.indicator X z ∂μ) ≤ ∫ z,
      good.indicator (fun _ ↦ h) z+goodᶜ.indicator (fun _ ↦ H) z+
        {z | H<X z ∧ z∈correct}.indicator X z ∂μ at hb
    rw [integral_add (f := fun z ↦ good.indicator (fun _ ↦ h) z+
        goodᶜ.indicator (fun _ ↦ H) z) (g := {z | H<X z ∧ z∈correct}.indicator X)
      (((integrable_const h).indicator hg).add
      ((integrable_const H).indicator hg.compl)) it,
      integral_add ((integrable_const h).indicator hg) ((integrable_const H).indicator hg.compl),
      integral_indicator hc,integral_indicator hg,integral_indicator hg.compl,
      integral_indicator ht,setIntegral_const,setIntegral_const] at hb
    have hg1 : μ.real good≤1 := by simp
    have hh' := mul_le_mul_of_nonneg_right hg1 hh
    have hf := mul_le_mul_of_nonneg_right failure hH
    simp only [smul_eq_mul] at hb
    nlinarith
  refine ⟨hmass,?_,?_⟩
  · rw [le_div_iff₀ hcp]
    have hlo := mul_le_mul_of_nonneg_right hgood hl
    have hfactor := mul_le_mul_of_nonneg_left hc1 (mul_nonneg (by linarith : 0≤1-ε) hl)
    nlinarith
  · rw [div_le_div_iff₀ hcp (by linarith : 0<1-ε)]
    have hnum : 0≤h+H*ε+b := (integral_nonneg (fun z ↦ nonnegative z)).trans high
    have ha := mul_le_mul_of_nonneg_left hmass hnum
    have hb := mul_le_mul_of_nonneg_right high (by linarith : 0≤1-ε)
    nlinarith

end
end MindFormal.Concepts
