import MindFormal.Tools.LoadedBrownian
import MindFormal.Tools.ReflectedOU.Consequences

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A641Awareness.ConstantOU
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
  (hB : BrownianFiltration μ ℱ B) (a : J → ℝ) (ha : 0<loadNormSq a)

def normalized : ℝ≥0 → Ω → ℝ :=
  fun t ω ↦ (Real.sqrt (loadNormSq a))⁻¹*loadedSum a B t ω

include hB ha

theorem normalized_brownian : IsBrownianReal (normalized (B:=B) a) μ :=
  loaded_isBrownianReal hB.brownian hB.joint_independent a ha

def version : ℝ≥0 → Ω → ℝ :=
  (normalized_brownian hB a ha).toIsPreBrownianReal.mk (normalized (B:=B) a)

theorem continuous_version (ω : Ω) : Continuous (fun t ↦ version hB a ha t ω) :=
  (normalized_brownian hB a ha).toIsPreBrownianReal.continuous_mk ω

theorem measurable_version (t : ℝ≥0) : Measurable (version hB a ha t) :=
  (normalized_brownian hB a ha).toIsPreBrownianReal.measurable_mk t

def allowance (ν : ℝ≥0) (t : ℝ≥0) : Ω → ℝ :=
  ReflectedOU.endpoint ν (Real.sqrt (loadNormSq a)) (continuous_version hB a ha) t

theorem driver_original (H : ℝ≥0) :
    ∀ᵐ ω ∂μ,∀ s : HorizonTime H,
      ReflectedOU.loadedPath (Real.sqrt (loadNormSq a)) (continuous_version hB a ha) H ω s=
        ∑ j,a j*(B j ⟨s,s.property.1⟩ ω-B j 0 ω) := by
  have he := (normalized_brownian hB a ha).mk_ae_forall_eq
  have hG : Real.sqrt (loadNormSq a)≠0 := (Real.sqrt_pos.mpr ha).ne'
  filter_upwards [he] with ω hω s
  change Real.sqrt (loadNormSq a)*(version hB a ha ⟨s,s.property.1⟩ ω-
    version hB a ha 0 ω)=_
  unfold version
  rw [hω,hω]
  simp only [normalized,loadedSum]
  rw [mul_sub,mul_inv_cancel_left₀ hG,mul_inv_cancel_left₀ hG,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ (mul_sub _ _ _).symm

theorem mean (ν : ℝ≥0) (hν : 0<ν) (t : ℝ≥0) :
    Integrable (allowance hB a ha ν t) μ ∧
      (∫ ω,allowance hB a ha ν t ω ∂μ)=
        ReflectedOU.chi ν (Real.sqrt (loadNormSq a)) t*Real.sqrt (2/Real.pi) := by
  by_cases ht : t=0
  · subst t
    have he : allowance hB a ha ν 0=fun _ ↦ 0 := by
      funext ω
      exact ReflectedOU.endpoint_zero ν (Real.sqrt (loadNormSq a))
        (continuous_version hB a ha) ω
    simp only [he,NNReal.coe_zero,ReflectedOU.chi_zero,zero_mul]
    exact ⟨integrable_const (0:ℝ),by simp⟩
  · have hV := (normalized_brownian hB a ha).toIsPreBrownianReal.isBrownianReal_mk
    have hBV := BrownianFiltration.singleton_natural hV (measurable_version hB a ha)
    have hh := ReflectedOU.endpoint_consequences hBV hν (Real.sqrt_pos.mpr ha)
      (continuous_version hB a ha) (measurable_version hB a ha)
      (Filter.Eventually.of_forall fun _ _ ↦ rfl) (pos_iff_ne_zero.mpr ht) (b:=1) (by norm_num)
    exact ⟨hh.1,hh.2.1⟩

theorem nonnegative (ν : ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    0≤allowance hB a ha ν t ω :=
  (scalarOU_dynamics t.coe_nonneg ν 0 le_rfl
    (ReflectedOU.loadedPath (Real.sqrt (loadNormSq a)) (continuous_version hB a ha) t ω)).nonnegative
      ⟨t,t.coe_nonneg,le_rfl⟩

omit hB ha in
theorem reflection_mean_formula {ν t : ℝ} (hν : 0<ν) (ht : 0≤t) (G : ℝ) :
    ReflectedOU.chi ν G t*Real.sqrt (2/Real.pi)=
      G*Real.sqrt ((1-Real.exp (-2*ν*t))/(Real.pi*ν)) := by
  have he : 0≤1-Real.exp (-2*ν*t) := sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (by nlinarith))
  unfold ReflectedOU.chi
  rw [mul_assoc,← Real.sqrt_mul (div_nonneg he (by positivity : 0≤2*ν))]
  congr 2
  field_simp

end
end MindFormal.A641Awareness.ConstantOU

