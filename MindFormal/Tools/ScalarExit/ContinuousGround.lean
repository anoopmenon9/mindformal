import MindFormal.Tools.ContinuousSources
import MindFormal.Tools.ScalarExit.Asymmetric
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.ScalarExit
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The already constructed continuous versions retain the original common
Brownian filtration. Only one initial null event is changed. -/
theorem continuous_ground {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Countable J]
    {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
    (hB : BrownianFiltration μ ℱ B)
    (complete : ∀ s : Set Ω, μ s=0 → MeasurableSet[ℱ 0] s) :
    BrownianFiltration μ ℱ (fun j t ω ↦ BrownianFiltration.continuousSources B ω j t) := by
  let C := fun j t ω ↦ BrownianFiltration.continuousSources B ω j t
  have he : ∀ᵐ ω ∂μ, ∀ j t, B j t ω=C j t ω := hB.continuousSources_eq.mono fun _ h j t ↦ (h j t).symm
  refine ⟨fun j ↦ ?_,fun j t ↦ (hB.continuousSources_adapted complete j t).stronglyMeasurable,?_,?_⟩
  · exact ⟨(hB.brownian j).toIsPreBrownianReal.congr (fun t ↦ he.mono fun _ h ↦ h j t),
      .of_forall fun ω ↦ (BrownianFiltration.continuousSources B ω j).continuous⟩
  · exact hB.joint_independent.congr fun j ↦ he.mono fun _ h ↦ funext (h j)
  · intro s
    let F := fun ω ↦ fun p : J×ℝ≥0 ↦ B p.1 (s+p.2) ω-B p.1 s ω
    let F' := fun ω ↦ fun p : J×ℝ≥0 ↦ C p.1 (s+p.2) ω-C p.1 s ω
    have hi : @IndepFun Ω Ω (J×ℝ≥0 → ℝ) mΩ (ℱ s) inferInstance (fun ω : Ω ↦ ω) F μ := by
      change Indep (MeasurableSpace.comap id (ℱ s)) (MeasurableSpace.comap F inferInstance) μ
      rw [@MeasurableSpace.comap_id Ω (ℱ s)]
      exact hB.future_independent s
    have hc := hi.congr (Filter.EventuallyEq.rfl) (show F =ᵐ[μ] F' from he.mono fun ω h ↦ by
      funext p; dsimp [F,F']; rw [h,h])
    change Indep (MeasurableSpace.comap id (ℱ s)) (MeasurableSpace.comap F' inferInstance) μ at hc
    rw [@MeasurableSpace.comap_id Ω (ℱ s)] at hc
    exact hc

/-- Every completed Brownian ground supplies the all-path-continuous scalar
reference used by the stopped Itô proof; continuity is not an extra hold. -/
theorem completed_ground_exit {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Countable J]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {B : J → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B)
    (complete : ∀ s : Set Ω, μ s=0 → MeasurableSet[ℱ 0] s) (j : J)
    {ν υ d a b x₀ : ℝ} (hν : 0 ≤ ν) (hυ : υ ≠ 0) (hab : a < b) (hx₀ : x₀ ∈ Icc a b) :
    let Z := ouPath ν d x₀ (2*υ) (fun t ω ↦ BrownianFiltration.continuousSources B ω j t)
    μ.real {ω | stoppedValue Z (levelHit (fun t ω ↦ |Z t ω-(a+b)/2|) ((b-a)/2)) ω = b} =
      probability (ν/(4*υ^2)) d a b x₀ := by
  exact constructed_exit_probability (continuous_ground hB complete) j
    (fun ω ↦ (BrownianFiltration.continuousSources B ω j).continuous)
    (fun ω ↦ BrownianFiltration.continuousSources_zero ω j) hν hυ hab hx₀

end
end MindFormal.ScalarExit
