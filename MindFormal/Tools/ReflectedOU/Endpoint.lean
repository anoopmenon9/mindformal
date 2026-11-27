import MindFormal.Tools.ReflectedOU.Moments
import MindFormal.Tools.SolverMeasurability
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.ReflectedOU
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

theorem scalar_family_measurable {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    (hH : 0 ≤ H) (ν : ℝ≥0) (w : Ω → C(HorizonTime H, ℝ)) (hw : Measurable w) :
    Measurable (fun ω ↦ scalarOU hH ν 0 0 (w ω)) := by
  let b := fun (_ : Ω) (_ : ℝ) ↦ scalarOUDrift ν 0
  have hi (ω : Ω) (x : C(HorizonTime H,Fin 1 → ℝ)) :
      IntervalIntegrable (fun t ↦ b ω t (x.IccExtend hH t)) volume 0 H :=
    ((scalarOUDrift_lipschitz ν 0).continuous.comp
      (x.IccExtend hH).continuous).intervalIntegrable _ _
  have hv := timeReflectedSolution_measurable hH (fun _ : Fin 1 ↦ true) b
    ((scalarOUDrift_lipschitz ν 0).continuous.measurable.comp measurable_snd) hi
    (fun _ ↦ ⟨ν,fun _ _ ↦ scalarOUDrift_lipschitz ν 0⟩)
    (fun _ _ ↦ 0) (fun ω ↦ scalarOUDriver hH (w ω))
    (fun ω ↦ scalarOUVector hH ν 0 0 (w ω)) measurable_const (by
      apply ContinuousMap.measurable_iff_eval.mpr
      intro t
      apply Measurable.of_eval
      intro i
      exact ((ContinuousMap.measurable_eval t).comp hw).sub
        ((ContinuousMap.measurable_eval (⟨0,le_rfl,hH⟩ : HorizonTime H)).comp hw))
    (fun ω ↦ scalarOU_fixed hH ν 0 0 (w ω))
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (measurable_pi_apply 0).comp ((ContinuousMap.measurable_eval t).comp hv)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Unit → ℝ≥0 → Ω → ℝ}
  {W : ℝ≥0 → Ω → ℝ}

theorem endpoint_measurable (ν : ℝ≥0) (G : ℝ)
    (hc : ∀ ω, Continuous (fun t ↦ W t ω)) (hm : ∀ t, Measurable (W t)) (t : ℝ≥0) :
    Measurable (endpoint ν G hc t) := by
  have hw : Measurable (loadedPath G hc t) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro s
    exact ((hm ⟨s,s.2.1⟩).sub (hm 0)).const_mul G
  exact (ContinuousMap.measurable_eval (Y := ℝ)
    (⟨t,t.coe_nonneg,le_rfl⟩ : HorizonTime (t:ℝ))).comp
    (scalar_family_measurable t.coe_nonneg ν _ hw)

omit mΩ in
theorem integralProcess_congr_of_all (ν G : ℝ) {V : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (h : ∀ t, W t ω = V t ω) (t : ℝ≥0) :
    integralProcess ν G W t ω = integralProcess ν G V t ω := by
  unfold integralProcess
  simp only [h]

/-- A continuous version of the original driver has the same clocked Brownian
law. The version agrees on one common event before all times. -/
theorem clockBrownian_version (hB : BrownianFiltration μ ℱ B)
    {ν G : ℝ} (hν : 0 < ν) (hG : 0 < G)
    (hc : ∀ ω, Continuous (fun t ↦ W t ω))
    (he : ∀ᵐ ω ∂μ, ∀ t, W t ω = B () t ω) :
    IsBrownianReal (clockBrownian hν hG W) μ := by
  refine ⟨(clockBrownian_isBrownian hB hν hG).toIsPreBrownianReal.congr
    (fun t ↦ ?_),ae_of_all _ (fun ω ↦ clockBrownian_continuous hν hG (hc ω))⟩
  filter_upwards [he] with ω hω
  exact (integralProcess_congr_of_all ν G hω _).symm

theorem gaussian_clock_scale {ν : ℝ≥0} (hν : 0 < ν) (G : ℝ)
    (t : ℝ≥0) :
    (gaussianReal 0 (clockNN (show (0:ℝ) < ν from hν) G t)).map
      (fun x ↦ Real.exp (-(ν : ℝ)*t)*x) = gaussianReal 0 (chi ν G t ^2).toNNReal := by
  rw [gaussianReal_map_const_mul,mul_zero]
  congr 1
  apply NNReal.coe_injective
  simp only [NNReal.coe_mul,NNReal.coe_mk,clockNN]
  rw [Real.coe_toNNReal _ (sq_nonneg _)]
  exact clock_scaled (show (0:ℝ) < ν from hν) t.coe_nonneg

/-- Exact upper tail of the existing reflected OU solver, with a continuous
measurable version of the original source. All clock/reflection identities are
derived above; no reflected state or scalar law is a premise. -/
theorem endpoint_tail (hB : BrownianFiltration μ ℱ B)
    {ν : ℝ≥0} (hν : 0 < ν) {G : ℝ} (hG : 0 < G)
    (hc : ∀ ω, Continuous (fun t ↦ W t ω))
    (he : ∀ᵐ ω ∂μ, ∀ t, W t ω = B () t ω)
    {t : ℝ≥0} (ht : 0 < t) {a : ℝ} (ha : 0 < a) :
    μ.real {ω | a ≤ endpoint ν G hc t ω} =
      (halfNormal (chi ν G t)).real (Ici a) := by
  let hn : (0:ℝ) < ν := hν
  let T := clockNN hn G t
  let d := Real.exp (-(ν : ℝ)*t)
  have hd : 0 < d := Real.exp_pos _
  have hT : T ≠ 0 := ne_of_gt (clock_pos hn hG (show (0:ℝ) < t from ht))
  have hevent : {ω | a ≤ endpoint ν G hc t ω} =
      {ω | a/d ≤ BrownianReversal.floorEndpoint
        (fun ω ↦ clockBrownian_continuous hn hG (hc ω)) T ω} := by
    ext ω
    change a ≤ endpoint ν G hc t ω ↔ _
    rw [endpoint_time_change hν hG hc t ω]
    change a ≤ d*BrownianReversal.floorEndpoint
      (fun ω ↦ clockBrownian_continuous hn hG (hc ω)) T ω ↔ a/d ≤
      BrownianReversal.floorEndpoint
        (fun ω ↦ clockBrownian_continuous hn hG (hc ω)) T ω
    simpa only [mul_comm] using
      (div_le_iff₀ hd : a/d ≤ BrownianReversal.floorEndpoint
        (fun ω ↦ clockBrownian_continuous hn hG (hc ω)) T ω ↔ _).symm
  rw [hevent,BrownianReversal.floorEndpoint_tail
    (clockBrownian_version hB hn hG hc he) _ hT (le_of_lt (div_pos ha hd))]
  unfold halfNormal
  rw [← gaussian_clock_scale hν G t,
    Measure.map_map measurable_abs (by fun_prop)]
  have hf : abs ∘ (fun x : ℝ ↦ d*x) = (fun x : ℝ ↦ d*x) ∘ abs := by
    funext x
    simp only [Function.comp_apply,abs_mul,abs_of_pos hd]
  rw [show (fun x : ℝ ↦ Real.exp (-(ν:ℝ)*t)*x) = (fun x : ℝ ↦ d*x) from rfl,
    hf,← Measure.map_map (by fun_prop) measurable_abs,
    map_measureReal_apply (f := fun x : ℝ ↦ d*x) (by fun_prop) measurableSet_Ici]
  have hp : (fun x : ℝ ↦ d*x) ⁻¹' Ici a = Ici (a/d) := by
    ext x
    change a ≤ d*x ↔ a/d ≤ x
    simpa only [mul_comm] using (div_le_iff₀ hd : a/d ≤ x ↔ a ≤ x*d).symm
  rw [hp,gaussian_abs_tail (div_pos ha hd)]

/-- Complete half-normal law of the actual scalar OU endpoint. Finite-dimensional
Gaussianity, covariance and continuity of the inverse-clock driver are proved,
so this law uses reflection of that process rather than a marginal inference. -/
theorem endpoint_hasLaw (hB : BrownianFiltration μ ℱ B)
    {ν : ℝ≥0} (hν : 0 < ν) {G : ℝ} (hG : 0 < G)
    (hc : ∀ ω, Continuous (fun t ↦ W t ω)) (hm : ∀ t, Measurable (W t))
    (he : ∀ᵐ ω ∂μ, ∀ t, W t ω = B () t ω) {t : ℝ≥0} (ht : 0 < t) :
    HasLaw (endpoint ν G hc t) (halfNormal (chi ν G t)) μ := by
  refine ⟨(endpoint_measurable ν G hc hm t).aemeasurable,?_⟩
  apply Measure.ext_of_Ici
  intro a
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (μ.map (endpoint ν G hc t)).real (Ici a) = _
  rw [map_measureReal_apply (endpoint_measurable ν G hc hm t) measurableSet_Ici]
  change μ.real {ω | a ≤ endpoint ν G hc t ω} = (halfNormal (chi ν G t)).real (Ici a)
  by_cases ha : 0 < a
  · exact endpoint_tail hB hν hG hc he ht ha
  · have ha' : a ≤ 0 := le_of_not_gt ha
    have hx : {ω | a ≤ endpoint ν G hc t ω} = univ := by
      ext ω
      simp only [mem_ofPred_eq,mem_univ,iff_true]
      exact ha'.trans ((scalarOU_dynamics t.coe_nonneg ν 0 le_rfl
        (loadedPath G hc t ω)).nonnegative ⟨t,t.coe_nonneg,le_rfl⟩)
    rw [hx,probReal_univ]
    unfold halfNormal
    rw [map_measureReal_apply measurable_abs measurableSet_Ici]
    have hp : abs ⁻¹' Ici a = univ := by
      ext x
      simp only [mem_preimage,mem_Ici,mem_univ,iff_true]
      exact ha'.trans (abs_nonneg x)
    rw [hp,probReal_univ]

end
end MindFormal.ReflectedOU
