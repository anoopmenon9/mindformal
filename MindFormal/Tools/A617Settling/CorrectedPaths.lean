import MindFormal.Tools.A617Settling.EndpointShift
import MindFormal.Tools.DeterministicBrownianShift.TubePrice
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Continuous-path form of the bounded adapted change of measure. Clipping
here chooses an everywhere bounded representative of an already bounded
analytic integrand; it changes no physical coordinate or equation. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ItoFiltration GroupsWorld
open DeterministicBrownianShift.Joint
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω]
  {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω}
  {B : J → ℝ≥0 → Ω → ℝ}

def boundedDrift (T : ℝ≥0) (f : J → Lp ℝ 2 (predMeasure ℱ μ T))
    (C : ℝ) (j : J) (p : ℝ≥0 × Ω) : ℝ := clip C (f j p)

theorem boundedDrift_predictable (T : ℝ≥0)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) (C : ℝ) (j : J) :
    Measurable[ℱ.predictable] (boundedDrift T f C j) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact measurable_const.max (measurable_const.min (Lp.stronglyMeasurable (f j)).measurable)

theorem boundedDrift_integrable (T : ℝ≥0)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) (C : ℝ) (hC : 0 ≤ C) (j : J) (ω : Ω) :
    IntegrableOn (fun t ↦ boundedDrift T f C j (t,ω)) (Ioc 0 T) timeMeasure := by
  have hm : Measurable (fun t ↦ boundedDrift T f C j (t,ω)) :=
    ((boundedDrift_predictable T f C j).mono ℱ.predictable_le_prod le_rfl).comp
      (measurable_id.prodMk measurable_const)
  let : IsFiniteMeasure (timeMeasure.restrict (Ioc 0 T)) := ⟨by
    rw [Measure.restrict_apply_univ, timeMeasure_Ioc_zero]
    exact ENNReal.coe_lt_top⟩
  exact Integrable.of_bound hm.aestronglyMeasurable C
    (Eventually.of_forall fun t ↦ by
      simpa only [Real.norm_eq_abs, boundedDrift] using clip_bounds hC (f j (t,ω)))

def boundedCorrectedSource (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) (C : ℝ) (j : J) (t : ℝ≥0) (ω : Ω) : ℝ :=
  continuousSource hB j t ω - driftPath (boundedDrift T f C j) T t ω

theorem boundedCorrectedSource_continuous (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) (C : ℝ) (hC : 0 ≤ C) (j : J) (ω : Ω) :
    Continuous (fun t ↦ boundedCorrectedSource hB T f C j t ω) :=
  (continuousSource_continuous hB j ω).sub
    (continuous_driftPath T (boundedDrift_integrable T f C hC j ω))

theorem boundedCorrectedSource_measurable (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) (C : ℝ) (j : J) (t : ℝ≥0) :
    Measurable (boundedCorrectedSource hB T f C j t) :=
  (continuousSource_measurable hB j t).sub
    (((stronglyAdapted_driftPath (boundedDrift_predictable T f C j).stronglyMeasurable T t).mono
      (ℱ.le t)).measurable)

theorem boundedCorrectedSource_version [Countable J] [SFinite μ]
    (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) (C : ℝ)
    (hf : ∀ j, ∀ᵐ p ∂predMeasure ℱ μ T, |f j p| ≤ C) :
    ∀ᵐ ω ∂μ, ∀ j t, boundedCorrectedSource hB T f C j t ω =
      correctedBrownian B T f j t ω := by
  have hd j : ∀ᵐ ω ∂μ, ∀ t, driftPath (boundedDrift T f C j) T t ω =
      driftPath (fun p ↦ f j p) T t ω := by
    apply driftPath_congr_pred T (boundedDrift_predictable T f C j)
      (Lp.stronglyMeasurable (f j)).measurable
    filter_upwards [hf j] with p hp
    exact clip_eq hp
  filter_upwards [common_source_version hB, ae_all_iff.mpr hd] with ω hb hh j t
  simp only [boundedCorrectedSource, correctedBrownian, hb j t, hh j t]

def boundedCorrectedPaths (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) (C : ℝ) (hC : 0 ≤ C) (ω : Ω) (j : J) :
    C(Icc (0 : ℝ≥0) T, ℝ) :=
  BrownianTube.horizonPath (boundedCorrectedSource hB T f C j)
    (boundedCorrectedSource_continuous hB T f C hC j) T ω

theorem boundedCorrectedPaths_measurable (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) (C : ℝ) (hC : 0 ≤ C) :
    Measurable (boundedCorrectedPaths hB T f C hC) :=
  Measurable.of_eval fun j ↦ BrownianTube.measurable_horizonPath
    (boundedCorrectedSource_measurable hB T f C j)
    (boundedCorrectedSource_continuous hB T f C hC j) T

variable [Fintype J] [IsProbabilityMeasure μ]

theorem bounded_corrected_paths_law (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ j, ∀ᵐ p ∂predMeasure ℱ μ T, |f j p| ≤ C) :
    IdentDistrib (boundedCorrectedPaths hB T f C hC) (sourcePaths hB T)
      (boundedTilt hB T f) μ := by
  have hX : (fun ω (p : J × Icc (0 : ℝ≥0) T) ↦ boundedCorrectedSource hB T f C p.1 p.2 ω)
      =ᵐ[boundedTilt hB T f]
        fun ω (p : J × Icc (0 : ℝ≥0) T) ↦ correctedBrownian B T f p.1 p.2 ω := by
    filter_upwards [(boundedTilt_equivalent hB T f).1.ae_le
      (boundedCorrectedSource_version hB T f C hf)] with ω hω
    exact funext fun p ↦ hω p.1 p.2
  have hY : (fun ω (p : J × Icc (0 : ℝ≥0) T) ↦ continuousSource hB p.1 p.2 ω) =ᵐ[μ]
      fun ω (p : J × Icc (0 : ℝ≥0) T) ↦ B p.1 p.2 ω := by
    filter_upwards [common_source_version hB] with ω hω
    exact funext fun p ↦ hω p.1 p.2
  have hrestrict : Measurable (fun x : (J × Iic T → ℝ) ↦
      fun p : J × Icc (0 : ℝ≥0) T ↦ x (p.1, ⟨p.2, p.2.2.2⟩)) :=
    Measurable.of_eval fun p ↦ measurable_pi_apply (p.1, (⟨p.2, p.2.2.2⟩ : Iic T))
  have hlaw := (bounded_corrected_product_law hB T f C hC hf).comp hrestrict
  have he : (boundedTilt hB T f).map (fun ω (p : J × Icc (0 : ℝ≥0) T) ↦
      boundedCorrectedSource hB T f C p.1 p.2 ω) =
      μ.map (fun ω (p : J × Icc (0 : ℝ≥0) T) ↦ continuousSource hB p.1 p.2 ω) := by
    rw [Measure.map_congr hX, Measure.map_congr hY]
    exact hlaw.map_eq
  refine ⟨(boundedCorrectedPaths_measurable hB T f C hC).aemeasurable,
    (sourcePaths_measurable hB T).aemeasurable, ?_⟩
  exact DeterministicBrownianShift.map_joint_horizonPath_eq
    (fun j t ↦ boundedCorrectedSource_measurable hB T f C j t)
    (continuousSource_measurable hB)
    (boundedCorrectedSource_continuous hB T f C hC)
    (continuousSource_continuous hB) T he

end
end MindFormal.A617Settling
