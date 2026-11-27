import MindFormal.Tools.A695LogicPaper.DrawFilter
import MindFormal.Tools.LoadedBrownian

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

theorem filteredSource_formula (ν G : ℝ) (t : ℝ≥0) {Ω : Type*}
    (X : ℝ≥0 → Ω → ℝ) (ω : Ω) (hc : Continuous (fun s ↦ X s ω)) :
    filteredSource ν G t (fun s ↦ X s ω)=
      Real.exp (-ν*t)*ReflectedOU.integralProcess ν G X t ω := by
  exact filteredSource_continuous ν G t ⟨fun s ↦ X s ω,hc⟩

theorem filteredSource_gaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianReal X μ) (hm : ∀ s,Measurable (X s))
    {ν : ℝ≥0} (hν : 0<ν) {G : ℝ} (hG : 0<G) (t : ℝ≥0) :
    HasLaw (fun ω ↦ filteredSource ν G t (fun s ↦ X s ω))
      (gaussianReal 0 (ReflectedOU.chi ν G t^2).toNNReal) μ := by
  let hB := BrownianFiltration.singleton_natural hX hm
  have hn : (0 : ℝ)<ν := hν
  have hb := ReflectedOU.clockBrownian_isBrownian hB hn hG
  let T := ReflectedOU.clockNN hn G t
  let Y := ReflectedOU.clockBrownian hn hG X T
  have hy : HasLaw Y (gaussianReal 0 T) μ := hb.toIsPreBrownianReal.hasLaw_eval T
  have he : HasLaw (fun ω ↦ Real.exp (-(ν : ℝ)*t)*Y ω)
      (gaussianReal 0 (ReflectedOU.chi ν G t^2).toNNReal) μ := by
    refine ⟨measurable_const.aemeasurable.mul hy.aemeasurable,?_⟩
    change μ.map ((fun y : ℝ ↦ Real.exp (-(ν : ℝ)*t)*y) ∘ Y)=_
    rw [← AEMeasurable.map_map_of_aemeasurable
      (by fun_prop : AEMeasurable (fun y : ℝ ↦ Real.exp (-(ν : ℝ)*t)*y)
        (μ.map Y)) hy.aemeasurable,hy.map_eq]
    exact ReflectedOU.gaussian_clock_scale hν G t
  apply he.congr
  filter_upwards [hX.cont] with ω hc
  rw [filteredSource_formula ν G t X ω hc,ReflectedOU.integralProcess_clock hn hG X t ω]

def normalizedPath {J : Type*} [Fintype J] (a : J → ℝ)
    (f : J → ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  (Real.sqrt (loadNormSq a))⁻¹*∑ j,a j*f j t

theorem normalizedPath_measurable {J : Type*} [Fintype J] (a : J → ℝ) :
    Measurable (normalizedPath a) := by
  apply Measurable.of_eval
  intro t
  exact measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
    measurable_const.mul ((measurable_pi_apply t).comp (measurable_pi_apply j)))

def freshContrast {Ω J : Type*} [Fintype J] (B : J → ℝ≥0 → Ω → ℝ)
    (τ : Ω → ℝ≥0) (a : J → ℝ) (ν G : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  filteredSource ν G t (normalizedPath a (BrownianFiltration.futureAt B τ ω))

/-- The comparison is a fresh filtered Gaussian of the original independent
sources after the actual finite stopping cut. Its independence includes
the complete information at that cut, not only the ordinary state. -/
theorem freshContrast_law {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {B : J → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B)
    (a : J → ℝ) (ha : 0<loadNormSq a) {ν : ℝ≥0} (hν : 0<ν)
    {G : ℝ} (hG : 0<G) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) (t : ℝ≥0) :
    HasLaw (freshContrast B τ a ν G t)
      (gaussianReal 0 (ReflectedOU.chi ν G t^2).toNNReal) μ ∧
    Indep (MeasurableSpace.comap (freshContrast B τ a ν G t) inferInstance)
      hτ.measurableSpace μ := by
  let F := filteredSource ν G t ∘ normalizedPath a
  have hF : Measurable F := (filteredSource_measurable ν G t).comp
    (normalizedPath_measurable a)
  let path := fun ω j s ↦ B j s ω
  have hm : Measurable path := Measurable.of_eval fun j ↦ Measurable.of_eval fun s ↦
    hB.measurable j s
  have hl := loaded_isBrownianReal hB.brownian hB.joint_independent a ha
  have hml (s : ℝ≥0) : Measurable (fun ω ↦ normalizedPath a (path ω) s) :=
    (measurable_pi_apply s).comp ((normalizedPath_measurable a).comp hm)
  have hzero : HasLaw (fun ω ↦ F (path ω))
      (gaussianReal 0 (ReflectedOU.chi ν G t^2).toNNReal) μ :=
    filteredSource_gaussian hl hml hν hG t
  have hpath : HasLaw path (μ.map path) μ := hasLaw_map hm.aemeasurable
  have hfuture : HasLaw (BrownianFiltration.futureAt B τ) (μ.map path) μ :=
    ⟨hB.aemeasurable_futureAt hτ,hB.map_futureAt_eq_paths hτ⟩
  constructor
  · change HasLaw (fun ω ↦ F (BrownianFiltration.futureAt B τ ω)) _ _
    exact HasLaw.comp_of_hasLaw_comp (f := F) hF.aemeasurable hpath hfuture hzero
  · apply indep_of_indep_of_le_left (hB.futureAt_indep hτ)
    change MeasurableSpace.comap (F ∘ BrownianFiltration.futureAt B τ) _ ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hF.comap_le

end
end MindFormal.A695LogicPaper.PrivatePaper
