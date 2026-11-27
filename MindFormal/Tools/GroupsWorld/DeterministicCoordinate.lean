import MindFormal.Tools.GroupsWorld.HilbertFiniteVariation
import MindFormal.Tools.ReflectedProcess
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! A zero original loading row and an unreflected coordinate give its
actual drift integral. This applies to deterministic filters driven by noisy
continuous state coordinates; the forcing need not be differentiable. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
open ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {c : HSLipschitzCoeff ℱ I J} {T : ℝ≥0} {mask : I → Bool} {x₀ : Ω → I → ℝ}

namespace HSLipschitzCoeff

theorem IsSolution.deterministic_coordinate {Z : ℝ≥0 → Ω → I → ℝ}
    (hZ : c.IsSolution (T := T) hB (.floor mask) x₀ Z)
    (i : I) (hi : mask i = false) (F : (I → ℝ) → ℝ)
    (hβ : ∀ z x, c.drift z x i = F x)
    (ha : ∀ z x j, c.amp z x i j = 0) :
    ∀ᵐ ω ∂μ, ∀ t, Z t ω i = x₀ ω i +
      ∫ s in Ioc 0 (min t T), F (Z s ω) ∂timeMeasure := by
  classical
  obtain ⟨hc, had, hm, heq⟩ := hZ
  let X := hm.toLp (fun z : ℝ≥0 × Ω ↦ Z z.1 z.2)
  have hZp : StronglyMeasurable[ℱ.predictable] (fun z : ℝ≥0 × Ω ↦ Z z.1 z.2) :=
    StronglyAdapted.isStronglyPredictable_of_leftContinuous had
      (fun ω _ ↦ (hc ω).continuousWithinAt)
  have hmatch : ∀ᵐ ω ∂μ, ∀ᵐ s ∂(timeMeasure.restrict (Ioc 0 T)), X (s, ω) = Z s ω :=
    ae_ae_of_ae_predMeasure (by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact (Lp.stronglyMeasurable X).measurableSet_eq_fun hZp) hm.coeFn_toLp
  have hrow : c.ampRows X i = 0 := by
    apply Subtype.ext
    funext j
    apply Lp.ext
    filter_upwards [c.coeFn_ampRows X, Lp.coeFn_zero ℝ 2 (predMeasure ℱ μ T)] with z hz hz0
    change c.ampRows X i j z = (0 : Lp ℝ 2 (predMeasure ℱ μ T)) z
    rw [hz0]
    exact (hz i j).trans (ha z (X z) j)
  filter_upwards [heq, hmatch, c.continuous_freePath hB x₀ X,
    ae_integrableOn_section ((c.memLp_drift X).integrable one_le_two),
    rowCont_loading_zero hB T] with ω he hm hc hb hn t
  have hp : floorPush T mask (fun s ↦ c.freePath hB x₀ X s ω) t i = 0 := by
    simp [floorPush, hi]
  have hd : driftPath (fun z ↦ c.drift z (X z)) T t ω i =
      ∫ s in Ioc 0 (min t T), F (Z s ω) ∂timeMeasure := by
    change (∫ s in Ioc 0 (min t T), c.drift (s, ω) (X (s, ω)) ∂timeMeasure) i = _
    have hproj := (ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ).integral_comp_comm
      (hb.mono_set (Ioc_subset_Ioc_right (min_le_right t T)))
    change (∫ s in Ioc 0 (min t T), c.drift (s, ω) (X (s, ω)) i ∂timeMeasure) =
      (∫ s in Ioc 0 (min t T), c.drift (s, ω) (X (s, ω)) ∂timeMeasure) i at hproj
    rw [← hproj]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Ioc_right (min_le_right t T)) hm] with s hs
    exact (hβ (s, ω) _).trans (congrArg F hs)
  rw [he t]
  change reflectPath (.floor mask) T (fun s ↦ c.freePath hB x₀ X s ω) t i = _
  rw [reflectPath_floor_eq T mask hc, hp, add_zero, c.freePath_min hB x₀ X]
  simp only [freePath, Pi.add_apply, rowVector, hrow, hn t, add_zero, hd]

end HSLipschitzCoeff
end
end MindFormal.GroupsWorld
