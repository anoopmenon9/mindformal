import MindFormal.Tools.GroupsWorld.PathMoment
import MindFormal.Tools.GroupsWorld.Projection
import MindFormal.Tools.GroupsWorld.HilbertGlobal
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Subsystem moments for the constructed reflected solution. Other
coordinates can enter every coefficient, without entering its growth bound. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω I K J : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] [Fintype K]
  [Countable J] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

omit [Countable J] in
theorem affineRowPath_select (hB : BrownianFiltration μ ℱ B) (e : K → I)
    (x₀ : Ω → I → ℝ) {β : ℝ≥0 × Ω → I → ℝ}
    (hβ : MemLp β 2 (predMeasure ℱ μ T)) (f : I → OriginalRow ℱ μ T J) :
    ∀ᵐ ω ∂μ, ∀ t, stateSelect e (affineRowPath hB x₀ β f t ω) =
      affineRowPath hB (fun ω ↦ stateSelect e (x₀ ω))
        (fun z ↦ stateSelect e (β z)) (fun k ↦ f (e k)) t ω := by
  filter_upwards [ae_integrableOn_section (hβ.integrable one_le_two)] with ω hω t
  have hd : stateSelect e (driftPath β T t ω) =
      driftPath (fun z ↦ stateSelect e (β z)) T t ω := by
    exact ((stateSelect e).integral_comp_comm
      (hω.mono_set (Ioc_subset_Ioc_right (min_le_right t T)))).symm
  simp only [affineRowPath, map_add, hd]
  rfl

def floorMomentBound (μ : Measure Ω) (T K₀ : ℝ≥0) (x₀ : Ω → K → ℝ) : ℝ≥0∞ :=
  (12 * ∫⁻ ω, ‖x₀ ω‖ₑ ^ 2 ∂μ + ((24 * K₀ ^ 2 * (T + 4) * T : ℝ≥0) : ℝ≥0∞)) *
    ENNReal.ofReal (Real.exp ((24 * K₀ ^ 2 * (T + 4) : ℝ≥0) * T))

omit [Fintype I] [Countable J] [IsProbabilityMeasure μ] in
theorem floorMomentBound_lt_top {K₀ : ℝ≥0} {x₀ : Ω → K → ℝ} (hx₀ : MemLp x₀ 2 μ) :
    floorMomentBound μ T K₀ x₀ < ∞ := by
  exact ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (by norm_num) (lintegral_sq_lt_top hx₀), ENNReal.coe_lt_top⟩)
      ENNReal.ofReal_lt_top

namespace HSLipschitzCoeff
variable (c : HSLipschitzCoeff ℱ I J) (hB : BrownianFiltration μ ℱ B)
  {mask : I → Bool} {x₀ : Ω → I → ℝ}

theorem projected_moment_bound (e : K → I)
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀2 : MemLp x₀ 2 μ) {K₀ : ℝ≥0}
    (hb : ∀ z x, ‖stateSelect e (c.drift z x)‖ ≤ K₀ * (1 + ‖stateSelect e x‖))
    (ha : ∀ z x, ‖loadingSelect e (c.amp z x)‖ ≤ K₀ * (1 + ‖stateSelect e x‖))
    {Z : ℝ≥0 → Ω → I → ℝ} (hZ : c.IsSolution (T := T) hB (.floor mask) x₀ Z) :
    ∫⁻ ω, (⨆ t ≤ T, ‖stateSelect e (Z t ω)‖ₑ) ^ 2 ∂μ ≤
      floorMomentBound μ T K₀ (fun ω ↦ stateSelect e (x₀ ω)) := by
  obtain ⟨hc, had, hm, heq⟩ := hZ
  set X := hm.toLp _
  set β := fun z ↦ c.drift z (X z)
  set a := fun z ↦ c.amp z (X z)
  have hβp := c.stronglyMeasurable_drift (Lp.stronglyMeasurable X).measurable
  have hap := c.stronglyMeasurable_amp (Lp.stronglyMeasurable X).measurable
  have hβ := c.memLp_drift X
  have ha₂ := c.memLp_amp X
  have hproj : ∀ᵐ ω ∂μ, ∀ t, stateSelect e (Z t ω) =
      reflectPath (.floor (mask ∘ e)) T
        (fun s ↦ affineRowPath hB (fun ω ↦ stateSelect e (x₀ ω))
          (fun z ↦ stateSelect e (β z))
          (hilbertLoading_rows (fun z ↦ loadingSelect e (a z))
            ((loadingSelect e).continuous.comp_stronglyMeasurable hap)
            (ha₂.continuousLinearMap_comp (loadingSelect e))) s ω) t := by
    have hf : hilbertLoading_rows (fun z ↦ loadingSelect e (a z))
        ((loadingSelect e).continuous.comp_stronglyMeasurable hap)
        (ha₂.continuousLinearMap_comp (loadingSelect e)) = fun k ↦ c.ampRows X (e k) := by
      funext k
      exact hilbertLoading_rows_select e a hap ha₂ k
    filter_upwards [heq, c.continuous_freePath hB x₀ X,
      affineRowPath_select hB e x₀ hβ (c.ampRows X)] with ω h1 h2 h3 t
    rw [h1 t]
    change stateSelect e (reflectPath (.floor mask) T
      (fun s ↦ c.freePath hB x₀ X s ω) t) = _
    rw [stateSelect_reflectPath_floor e mask T h2, hf]
    congr 1
    funext s
    exact h3 s
  have hbg : ∀ᵐ z ∂(predMeasure ℱ μ T),
      ‖stateSelect e (β z)‖ ≤ K₀ * (1 + ‖stateSelect e (Z z.1 z.2)‖) := by
    filter_upwards [hm.coeFn_toLp] with z hz
    simpa only [β, X, hz] using hb z (Z z.1 z.2)
  have hag : ∀ᵐ z ∂(predMeasure ℱ μ T),
      ‖loadingSelect e (a z)‖ ≤ K₀ * (1 + ‖stateSelect e (Z z.1 z.2)‖) := by
    filter_upwards [hm.coeFn_toLp] with z hz
    simpa only [a, X, hz] using ha z (Z z.1 z.2)
  have h := reflectedPath_moment_growth hB (.floor (mask ∘ e))
    ((stateSelect e).continuous.comp_stronglyMeasurable hx₀)
    (hx₀2.continuousLinearMap_comp (stateSelect e))
    ((stateSelect e).continuous.comp_stronglyMeasurable hβp)
    (hβ.continuousLinearMap_comp (stateSelect e))
    (fun z ↦ loadingSelect e (a z))
    ((loadingSelect e).continuous.comp_stronglyMeasurable hap)
    (ha₂.continuousLinearMap_comp (loadingSelect e))
    (fun ω ↦ (stateSelect e).continuous.comp (hc ω))
    (fun t ↦ (stateSelect e).continuous.comp_stronglyMeasurable (had t))
    (hm.continuousLinearMap_comp (stateSelect e)) hproj hbg hag
  convert h using 1 <;> norm_num [floorMomentBound, PathReflection.floor]

end HSLipschitzCoeff
end
end MindFormal.GroupsWorld
