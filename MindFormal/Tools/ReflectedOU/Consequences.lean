import MindFormal.Tools.ReflectedOU.Endpoint
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.ReflectedOU
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

theorem halfNormal_tail {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (halfNormal a).real (Ici b) = erfc (b/(Real.sqrt 2*a)) := by
  have hv : 0 < (a^2).toNNReal := Real.toNNReal_pos.mpr (sq_pos_of_pos ha)
  rw [halfNormal,gaussian_abs_tail hb,gaussian_tail_erfc hv]
  rw [Real.coe_toNNReal _ (sq_nonneg a),Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
    Real.sqrt_sq ha.le]

theorem halfNormal_below_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < (halfNormal a).real (Iio b) := by
  apply ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  unfold halfNormal
  rw [Measure.map_apply measurable_abs measurableSet_Iio]
  intro h
  have hv := gaussianReal_absolutelyContinuous' 0
    (ne_of_gt (Real.toNNReal_pos.mpr (sq_pos_of_pos ha))) h
  have he : abs ⁻¹' Iio b = Ioo (-b) b := by
    ext x
    simp only [mem_preimage,mem_Iio,mem_Ioo,abs_lt]
  rw [he,Real.volume_Ioo] at hv
  have hh : 0 < b-(-b) := by linarith
  exact (ENNReal.ofReal_pos.mpr hh).ne' hv

theorem halfNormal_zero_level (a : ℝ) : (halfNormal a).real (Ici 0) = 1 := by
  rw [halfNormal,map_measureReal_apply measurable_abs measurableSet_Ici]
  have he : abs ⁻¹' Ici (0:ℝ) = univ := by ext x; simp [abs_nonneg]
  rw [he,probReal_univ]

theorem halfNormal_zero : halfNormal 0 = Measure.dirac 0 := by
  simp [halfNormal,gaussianReal_zero_var]

theorem tail_lower {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a) :
    erfc (1/Real.sqrt 2) ≤ (halfNormal a).real (Ici b) := by
  rw [halfNormal_tail ha hb]
  apply erfc_antitone
  apply (div_le_iff₀ (mul_pos (Real.sqrt_pos.mpr (by norm_num)) ha)).mpr
  have hs : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- Consequences of the full endpoint law. Integrability is asserted separately
from the integral, so the displayed positive expectation is not a totalized
integral convention. Both outcomes have positive probability. -/
theorem law_consequences {X : Ω → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hX : HasLaw X (halfNormal a) μ) :
    Integrable X μ ∧ (∫ ω, X ω ∂μ) = a*Real.sqrt (2/Real.pi) ∧
    μ.real {ω | b ≤ X ω} = erfc (b/(Real.sqrt 2*a)) ∧
    0 < μ.real {ω | b ≤ X ω} ∧ 0 < μ.real {ω | X ω < b} := by
  refine ⟨hX.integrable (halfNormal_integrable ha.le),
    hX.integral_eq.trans (halfNormal_mean ha.le),?_,?_,?_⟩
  · exact (hX.measureReal_eq measurableSet_Ici).trans (halfNormal_tail ha hb)
  · rw [hX.measureReal_eq measurableSet_Ici]
    change 0 < (halfNormal a).real (Ici b)
    rw [halfNormal_tail ha hb]
    exact erfc_pos _
  · rw [hX.measureReal_eq measurableSet_Iio]
    exact halfNormal_below_pos ha hb

variable {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : Unit → ℝ≥0 → Ω → ℝ}
  {W : ℝ≥0 → Ω → ℝ}

theorem endpoint_zero_hasLaw (ν : ℝ≥0) (G : ℝ)
    (hc : ∀ ω, Continuous (fun t ↦ W t ω)) :
    HasLaw (endpoint ν G hc 0) (halfNormal 0) μ := by
  rw [halfNormal_zero]
  exact hasLaw_dirac_of_ae_eq (ae_of_all _ (endpoint_zero ν G hc))

theorem endpoint_zero_level (ν : ℝ≥0) (G : ℝ)
    (hc : ∀ ω, Continuous (fun t ↦ W t ω)) (t : ℝ≥0) :
    μ.real {ω | 0 ≤ endpoint ν G hc t ω} = 1 := by
  have he : {ω | 0 ≤ endpoint ν G hc t ω} = univ := by
    ext ω
    simp only [mem_ofPred_eq,mem_univ,iff_true]
    exact (scalarOU_dynamics t.coe_nonneg ν 0 le_rfl
      (loadedPath G hc t ω)).nonnegative ⟨t,t.coe_nonneg,le_rfl⟩
  rw [he,probReal_univ]

/-- Reusable zero-start zero-target endpoint theorem for the existing scalar
solver, at positive rate, loading, time and level. The continuous measurable
representative agrees with the original filtered Brownian source at all times
on one common full-measure event. -/
theorem endpoint_consequences (hB : BrownianFiltration μ ℱ B)
    {ν : ℝ≥0} (hν : 0 < ν) {G : ℝ} (hG : 0 < G)
    (hc : ∀ ω, Continuous (fun t ↦ W t ω)) (hm : ∀ t, Measurable (W t))
    (he : ∀ᵐ ω ∂μ, ∀ t, W t ω = B () t ω) {t : ℝ≥0} (ht : 0 < t)
    {b : ℝ} (hb : 0 < b) :
    Integrable (endpoint ν G hc t) μ ∧
    (∫ ω, endpoint ν G hc t ω ∂μ) = chi ν G t*Real.sqrt (2/Real.pi) ∧
    μ.real {ω | b ≤ endpoint ν G hc t ω} = erfc (b/(Real.sqrt 2*chi ν G t)) ∧
    0 < μ.real {ω | b ≤ endpoint ν G hc t ω} ∧
    0 < μ.real {ω | endpoint ν G hc t ω < b} :=
  law_consequences (chi_pos (show (0:ℝ)<ν from hν) hG (show (0:ℝ)<t from ht)) hb
    (endpoint_hasLaw hB hν hG hc hm he ht)

end
end MindFormal.ReflectedOU
