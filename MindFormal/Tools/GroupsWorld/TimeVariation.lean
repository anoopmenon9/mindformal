import MindFormal.Tools.OwnNoiseToolkit.ACStieltjes
import MindFormal.Tools.GroupsWorld.WeightedSemimartingale
set_option linter.style.header false

/-! Integrable progressive drifts supply continuous finite-variation
paths, without assuming that their time dependence is continuous. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory Filter Set
open scoped NNReal Topology
open MathFin.ItoIntegralL2

theorem intervalIntegrable_real_of_nnreal (T : ℝ≥0) (v : ℝ≥0 → ℝ)
    (hv : IntegrableOn v (Ioc 0 T) timeMeasure) :
    IntervalIntegrable (fun x : ℝ ↦ v x.toNNReal) volume 0 T := by
  have he := measurableEmbedding_nnrealCoe
  have himg : NNReal.toReal '' Ioc 0 T = Ioc (0 : ℝ) T := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨by exact_mod_cast hy.1, by exact_mod_cast hy.2⟩
    · rintro ⟨hx, hT⟩
      exact ⟨⟨x, hx.le⟩, ⟨by exact_mod_cast hx, by exact_mod_cast hT⟩, rfl⟩
  have hh : Integrable ((fun x : ℝ ↦ v x.toNNReal) ∘ NNReal.toReal)
      ((volume.comap NNReal.toReal).restrict (Ioc 0 T)) := by
    change Integrable v ((volume.comap NNReal.toReal).restrict (Ioc 0 T)) at hv
    simpa only [Function.comp_def, Real.toNNReal_coe] using hv
  rw [he.restrict_comap, himg, ← he.integrable_map_iff, he.map_comap,
    Measure.restrict_restrict he.measurableSet_range] at hh
  have hs : Set.range NNReal.toReal ∩ Ioc (0 : ℝ) T = Ioc (0 : ℝ) T :=
    Set.inter_eq_right.mpr fun x hx ↦ ⟨⟨x, hx.1.le⟩, rfl⟩
  rw [hs] at hh
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mpr hh

def timePrimitive (T : ℝ≥0) (v : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  ∫ s in Ioc 0 (min t T), v s ∂timeMeasure

theorem timePrimitive_eq_interval (T : ℝ≥0) (v : ℝ≥0 → ℝ) {t : ℝ≥0} (ht : t ≤ T) :
    timePrimitive T v t = ∫ x in (0 : ℝ)..(t : ℝ), v x.toNNReal := by
  rw [timePrimitive, min_eq_left ht]
  simpa only [Real.toNNReal_coe, NNReal.coe_zero] using
    StieltjesParts.setIntegral_timeMeasure_eq_interval (fun x : ℝ ↦ v x.toNNReal)
      (show (0 : ℝ≥0) ≤ t from bot_le)

theorem timePrimitive_continuous (T : ℝ≥0) (v : ℝ≥0 → ℝ)
    (hv : IntegrableOn v (Ioc 0 T) timeMeasure) : Continuous (timePrimitive T v) :=
  continuous_driftPath (β := fun z : ℝ≥0 × Unit ↦ v z.1) T (ω := ()) hv

theorem timePrimitive_boundedVariation (T : ℝ≥0) (v : ℝ≥0 → ℝ)
    (hv : IntegrableOn v (Ioc 0 T) timeMeasure) :
    BoundedVariationOn (timePrimitive T v) (Icc 0 T) := by
  have hreal := intervalIntegrable_real_of_nnreal T v hv
  have hac := hreal.absolutelyContinuousOnInterval_intervalIntegral
    (show (0 : ℝ) ∈ uIcc (0 : ℝ) T by
      simp only [uIcc_of_le T.coe_nonneg]
      exact ⟨le_rfl, T.coe_nonneg⟩)
  have hreg := OwnNoiseToolkit.regularity_of_absolutelyContinuous T _ hac
  have he : EqOn (timePrimitive T v)
      (fun t : ℝ≥0 ↦ ∫ x in (0 : ℝ)..(t : ℝ), v x.toNNReal) (Icc 0 T) :=
    fun t ht ↦ timePrimitive_eq_interval T v ht.2
  unfold BoundedVariationOn
  rw [eVariationOn.congr he]
  exact hreg.2

theorem timePrimitive_increment (T : ℝ≥0) (v : ℝ≥0 → ℝ)
    (hv : IntegrableOn v (Ioc 0 T) timeMeasure) {a b : ℝ≥0}
    (hab : a ≤ b) (hb : b ≤ T) :
    timePrimitive T v b - timePrimitive T v a = ∫ s in Ioc a b, v s ∂timeMeasure := by
  have ha := hab.trans hb
  have h0a := intervalIntegrable_real_of_nnreal a v
    (hv.mono_set (Ioc_subset_Ioc_right ha))
  have h0b := intervalIntegrable_real_of_nnreal b v
    (hv.mono_set (Ioc_subset_Ioc_right hb))
  rw [timePrimitive_eq_interval T v hb, timePrimitive_eq_interval T v ha,
    intervalIntegral.integral_interval_sub_left h0b h0a]
  simpa only [Real.toNNReal_coe] using
    (StieltjesParts.setIntegral_timeMeasure_eq_interval (fun x : ℝ ↦ v x.toNNReal) hab).symm

theorem localIntegral_timePrimitive (T : ℝ≥0) (v g : ℝ≥0 → ℝ)
    (hv : IntegrableOn v (Ioc 0 T) timeMeasure) (hg : ContinuousOn g (Icc 0 T)) :
    StieltjesParts.localIntegral T (timePrimitive T v) g =
      ∫ s in Ioc 0 T, g s * v s ∂timeMeasure :=
  StieltjesParts.localIntegral_eq_timeIntegral T (timePrimitive T v) g v
    (timePrimitive_boundedVariation T v hv) (timePrimitive_continuous T v hv).continuousOn
    hg hv (fun _ _ hab hb ↦ timePrimitive_increment T v hv hab hb)

end
end MindFormal.GroupsWorld
