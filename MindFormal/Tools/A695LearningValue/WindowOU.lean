import MindFormal.Tools.A695LearningValue.SourcePast
import MindFormal.Tools.A695LearningValue.SourceWindowLaw
import MindFormal.Tools.A695LearningValue.StartOU
import MindFormal.Tools.A695LearningValue.OUCentered
import MindFormal.Tools.ReflectedOU.Endpoint

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory ReflectedOU
open DeterministicBrownianShift.Joint
open scoped NNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

def windowOUStart (hB : BrownianFiltration μ ℱ B) (s H : ℝ≥0) (γ : ℝ) (j : J)
    (ω : Ω) : ℝ :=
  centeredOU H 0 γ 0 (sourceWindow hB s H ω j) ⟨H,H.coe_nonneg,le_rfl⟩

omit [Countable J] [IsProbabilityMeasure μ] in
theorem windowOUStart_measurable (hB : BrownianFiltration μ ℱ B)
    (s H : ℝ≥0) (γ : ℝ) (j : J) : Measurable (windowOUStart hB s H γ j) :=
  (ContinuousMap.measurable_eval _).comp ((centeredOU_measurable H 0 γ 0).comp
    ((measurable_pi_apply j).comp (sourceWindow_measurable hB s H)))

omit [Countable J] in
/-- The last blank window has the half-normal OU endpoint law on its
original source ground. No stationary or independent starting state is supplied. -/
theorem windowOUStart_law (hB : BrownianFiltration μ ℱ B)
    (s H : ℝ≥0) (hH : 0 < H) {γ : ℝ} (hγ : 0 < γ) (j : J) :
    HasLaw (windowOUStart hB s H γ j) (halfNormal (chi 1 γ H)) μ := by
  let hS := window_brownian_filtration hB s
  let W := continuousSource hS j
  have hc : ∀ ω, Continuous (fun t ↦ W t ω) := continuousSource_continuous hS j
  have hm : ∀ t, Measurable (W t) := continuousSource_measurable hS j
  have hW : IsBrownianReal W μ := (hS.brownian j).toIsPreBrownianReal.isBrownianReal_mk
  have hl := endpoint_hasLaw (BrownianFiltration.singleton_natural hW hm)
    (by norm_num : (0 : ℝ≥0) < 1) hγ hc hm (.of_forall fun _ _ ↦ rfl) hH
  have he : windowOUStart hB s H γ j = endpoint 1 γ hc H := by
    funext ω
    unfold endpoint
    rw [start_scalarOU_eq_reflected_lift H.coe_nonneg 1 0 le_rfl _
      (loadedPath_zero γ hc H ω)]
    have hd : γ • (centerPath H (sourceWindow hB s H ω j)).comp (realTime H) =
        loadedPath γ hc H ω := by ext t; rfl
    unfold windowOUStart centeredOU ouPath ouInput
    rw [add_zero,hd]
    rfl
  rw [he]
  exact hl

omit [IsProbabilityMeasure μ] in
theorem windowOUStart_past (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[ℱ 0] A)
    (s H : ℝ≥0) (γ : ℝ) (j : J) :
    Measurable[ℱ (s+H)] (windowOUStart hB s H γ j) :=
  (ContinuousMap.measurable_eval _).comp ((centeredOU_measurable H 0 γ 0).comp
    ((measurable_pi_apply j).comp (sourceWindow_past_measurable hB hnull s H)))

omit [IsProbabilityMeasure μ] in
/-- The entering zero-target endpoint and the entire subsequent probe
window are independent because they use adjacent original source increments. -/
theorem windowOUStart_future_independent (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[ℱ 0] A)
    (s H L : ℝ≥0) (γ : ℝ) (j : J) :
    IndepFun (windowOUStart hB s H γ j) (sourceWindow hB (s+H) L) μ :=
  sourceWindow_independent hB (s+H) L (windowOUStart_past hB hnull s H γ j)

/-- The blank endpoint and probe have exactly the product law used in
the passage comparison, as a consequence of the original filtration. -/
theorem windowOUStart_probe_identDistrib [Finite J] (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[ℱ 0] A)
    (s H L : ℝ≥0) (hH : 0 < H) {γ : ℝ} (hγ : 0 < γ) (j : J) :
    IdentDistrib (fun ω ↦ (windowOUStart hB s H γ j ω,sourceWindow hB (s+H) L ω))
      (fun p : ℝ × Ω ↦ (p.1,sourcePaths hB L p.2)) μ ((halfNormal (chi 1 γ H)).prod μ) := by
  have hm := sourcePaths_measurable hB L
  have hY : HasLaw (sourceWindow hB (s+H) L) (μ.map (sourcePaths hB L)) μ :=
    ⟨(sourceWindow_measurable hB (s+H) L).aemeasurable,
      (sourceWindow_identDistrib hB (s+H) L).map_eq⟩
  have hl := (windowOUStart_future_independent hB hnull s H L γ j).hasLaw_prod
    (windowOUStart_law hB s H hH hγ j) hY
  refine ⟨hl.aemeasurable,(measurable_fst.prodMk (hm.comp measurable_snd)).aemeasurable,?_⟩
  rw [hl.map_eq]
  have he : Prod.map (id : ℝ → ℝ) (sourcePaths hB L) =
      (fun p : ℝ × Ω ↦ (p.1,sourcePaths hB L p.2)) := by
    funext ⟨x,ω⟩
    rfl
  have hp := Measure.map_prod_map (halfNormal (chi 1 γ H)) μ measurable_id hm
  rw [Measure.map_id,he] at hp
  exact hp

end
end MindFormal.A695LearningValue
