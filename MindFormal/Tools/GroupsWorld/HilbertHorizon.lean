import MindFormal.Tools.GroupsWorld.FloorHorizon
import MindFormal.Tools.GroupsWorld.HilbertLocality
import MindFormal.Tools.GroupsWorld.RowHorizon
import MindFormal.Tools.ReflectedProcess
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Restriction of the reflected original-row equation. This identifies
horizons on the original probability space, before any conditioning. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
open ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {c : HSLipschitzCoeff ℱ I J} {S T : ℝ≥0}

namespace HSLipschitzCoeff

theorem freePath_horizon (hST : S ≤ T) (x₀ : Ω → I → ℝ)
    (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T))
    (Y : Lp (I → ℝ) 2 (predMeasure ℱ μ S))
    (hYX : Y =ᵐ[predMeasure ℱ μ S] X) :
    ∀ᵐ ω ∂μ, ∀ t, c.freePath hB x₀ Y t ω = c.freePath hB x₀ X (min t S) ω := by
  have hr : ∀ i, c.ampRows Y i = horizonRow hST (c.ampRows X i) := by
    intro i
    apply Subtype.ext
    funext j
    apply Lp.ext
    filter_upwards [c.coeFn_ampRows Y,
      (ae_mono (predMeasure_mono hST)) (c.coeFn_ampRows X),
      horizonRestrict_ae hST (c.ampRows X i j), hYX] with z hy hx hh he
    change c.ampRows Y i j z = horizonRestrict hST (c.ampRows X i j) z
    rw [hy i j, hh, hx i j, he]
  have hb : ∀ᵐ z ∂(predMeasure ℱ μ S), c.drift z (Y z) = c.drift z (X z) := by
    filter_upwards [hYX] with z hz using congrArg (c.drift z) hz
  have hbs := ae_ae_of_ae_predMeasure (ℱ := ℱ) (by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (c.stronglyMeasurable_drift (Lp.stronglyMeasurable Y).measurable).measurableSet_eq_fun
      (c.stronglyMeasurable_drift (Lp.stronglyMeasurable X).measurable)) hb
  filter_upwards [hbs, ae_all_iff.mpr fun i ↦ rowCont_horizon hB hST (c.ampRows X i)]
    with ω hbω hmω t
  have hd : driftPath (fun z ↦ c.drift z (Y z)) S t ω =
      driftPath (fun z ↦ c.drift z (X z)) T (min t S) ω := by
    simp only [driftPath, min_eq_left ((min_le_right t S).trans hST)]
    apply integral_congr_ae
    exact ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right (min_le_right t S)) hbω
  have hm : rowVector hB S (c.ampRows Y) t ω =
      rowVector hB T (c.ampRows X) (min t S) ω := by
    funext i
    change rowCont hB S (c.ampRows Y i) t ω = _
    rw [hr i]
    exact hmω i t
  simp only [freePath, hd, hm]

theorem IsSolution.horizon {mask : I → Bool} {x₀ : Ω → I → ℝ}
    {Z : ℝ≥0 → Ω → I → ℝ} (hZ : c.IsSolution (T := T) hB (.floor mask) x₀ Z)
    (hST : S ≤ T) :
    c.IsSolution (T := S) hB (.floor mask) x₀ (fun t ω ↦ Z (min t S) ω) := by
  obtain ⟨hc, ha, hm, he⟩ := hZ
  have hmS : MemLp (fun z : ℝ≥0 × Ω ↦ Z (min z.1 S) z.2) 2 (predMeasure ℱ μ S) := by
    apply (memLp_congr_ae ?_).mp (hm.mono_measure (predMeasure_mono hST))
    filter_upwards [ae_mem_pred_horizon (ℱ := ℱ) (μ := μ) S] with z hz
    rw [min_eq_left hz.1.2]
  let X := hm.toLp (fun z : ℝ≥0 × Ω ↦ Z z.1 z.2)
  let Y := hmS.toLp (fun z : ℝ≥0 × Ω ↦ Z (min z.1 S) z.2)
  have hYX : Y =ᵐ[predMeasure ℱ μ S] X := by
    filter_upwards [hmS.coeFn_toLp, (ae_mono (predMeasure_mono hST)) hm.coeFn_toLp,
      ae_mem_pred_horizon (ℱ := ℱ) (μ := μ) S] with z hy hx hz
    rw [hy, hx, min_eq_left hz.1.2]
  have hf := freePath_horizon (c := c) (hB := hB) hST x₀ X Y hYX
  refine ⟨fun ω ↦ (hc ω).comp (continuous_id.min continuous_const),
    fun t ↦ (ha (min t S)).mono (ℱ.mono (min_le_left t S)), hmS, ?_⟩
  filter_upwards [he, hf, c.continuous_freePath hB x₀ X, c.continuous_freePath hB x₀ Y]
    with ω heω hfω hcX hcY t
  rw [heω (min t S)]
  change reflectPath (.floor mask) T (fun s ↦ c.freePath hB x₀ X s ω) (min t S) =
    reflectPath (.floor mask) S (fun s ↦ c.freePath hB x₀ Y s ω) t
  rw [← reflectPath_floor_horizon mask hcX hST t]
  have hbound := reflectPath_error (.floor mask) S hcX hcY (min t S) (δ := 0) le_rfl
    (fun s hs ↦ by
      rw [hfω s, min_eq_left (hs.trans (min_le_right t S)), sub_self, norm_zero])
  rw [mul_zero, norm_le_zero_iff, sub_eq_zero, reflectPath_min, reflectPath_min] at hbound
  exact hbound

theorem eq_horizon {mask : I → Bool} {x₀ : Ω → I → ℝ}
    {Z W : ℝ≥0 → Ω → I → ℝ}
    (hZ : c.IsSolution (T := T) hB (.floor mask) x₀ Z)
    (hW : c.IsSolution (T := S) hB (.floor mask) x₀ W)
    (hST : S ≤ T) (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    ∀ᵐ ω ∂μ, ∀ t, Z (min t S) ω = W t ω := by
  have htop : IsStoppingTime ℱ (fun _ : Ω ↦ (⊤ : WithTop ℝ≥0)) := by
    intro t
    simp only [WithTop.not_top_le_coe, Set.ofPred_false, MeasurableSet.empty]
  have he := eq_of_agree_until hB htop hnull (.floor mask) c c (hZ.horizon hST) hW
    (.of_forall fun _ _ _ _ ↦ ⟨rfl, rfl⟩)
  filter_upwards [he] with ω hω t using hω t le_top

end HSLipschitzCoeff
end
end MindFormal.GroupsWorld
