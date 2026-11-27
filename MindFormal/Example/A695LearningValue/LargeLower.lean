import MindFormal.Example.A695LearningValue.LargeBox

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Large
noncomputable section
open Set MeasureTheory ValueWitnesses.NeutralFocus
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

theorem activity_lower_from (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (i : Fin 2)
    {s t c : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hT : ∀ z ∈ Ioc s t, c ≤ target eps winner a i z) :
    c*(1-Real.exp (-(t-s))) ≤ x eps winner a i t := by
  let H : ℝ≥0 := ⟨t,hs.trans hst⟩
  have hh := (learningReference_activity_bounds (ref eps winner a H) i
    (c := c) hs hst le_rfl).1 (by
      intro z hz
      rw [ref_target eps winner a H i ⟨hs.trans hz.1.le,hz.2⟩]
      exact hT z hz)
  rw [ResponsivePerturbation.reference_state _ rfl H t ⟨hs.trans hst,le_rfl⟩,
    ResponsivePerturbation.reference_state _ rfl H s ⟨hs,hst⟩,data_nu] at hh
  change referenceActivity 1 c (x eps winner a i s) (t-s) ≤ x eps winner a i t at hh
  have hi := ((R eps winner a).realPath s).property.1 i
  change 0 ≤ x eps winner a i s at hi
  dsimp [referenceActivity] at hh
  norm_num only [neg_mul,one_mul] at hh
  nlinarith [mul_nonneg hi (Real.exp_pos (-(t-s))).le]

theorem trace_lower_from (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (i : Fin 2)
    {s t c : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hT : ∀ z ∈ Ioc s t, c ≤ target eps winner a i z) :
    c*(1-(1+(t-s))*Real.exp (-(t-s))) ≤ r eps winner a i t := by
  have hc : Continuous (r eps winner a i) := by
    unfold r mindTrace
    exact (continuous_apply (.inr (.inr (.inr (i,()))))).comp
      (R eps winner a).state.continuous
  let modelR := fun z ↦ ReflectedLinear.settlingTrace c 0 0 (z-s)
  let modelX := fun z ↦ ReflectedLinear.settlingActivity c 0 (z-s)
  have hm (z : ℝ) : HasDerivAt modelR (modelX z-modelR z) z := by
    simpa only [modelR,modelX,mul_one,Function.comp_def,id_eq] using
      (ReflectedLinear.settling_trace_derivative c 0 0 (z-s)).comp z
        ((hasDerivAt_id z).sub_const s)
  have hr (z : ℝ) (hz : z ∈ Ioo s t) :
      HasDerivAt (r eps winner a i) (x eps winner a i z-r eps winner a i z) z := by
    have hz0 : 0 < z := hs.trans_lt hz.1
    have hh := (physicalGlobal_trace_derivative (R eps winner a) z hz0.le i ())
      |>.hasDerivAt (Ici_mem_nhds hz0)
    rw [data_rate,one_mul] at hh
    exact hh
  have hh := ReflectedLinear.trace_order hst modelR (r eps winner a i)
    modelX (x eps winner a i)
    (by dsimp [modelR,ReflectedLinear.settlingTrace]; fun_prop) hc.continuousOn
    (fun z _ ↦ hm z) hr
    (by
      intro z hz
      have hl := activity_lower_from eps winner a i hs hz.1.le (by
        intro u hu
        exact hT u ⟨hu.1,hu.2.trans hz.2.le⟩)
      dsimp [modelX,ReflectedLinear.settlingActivity]
      linarith)
    (by
      dsimp [modelR]
      rw [sub_self,ReflectedLinear.settling_trace_zero]
      exact ((R eps winner a).realPath s).property.2 i ())
  dsimp [modelR,ReflectedLinear.settlingTrace] at hh
  linarith

end
end MindFormal.A695LearningValue.Large
