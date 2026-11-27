import MindFormal.Run.CompanionNoisePilot.GrainPair
import MindFormal.Run.CompanionNoisePilot.GrainNoise
import MindFormal.Run.EvaluatedGlobalRun
import MindFormal.Tools.BrownianFiltration
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The declared active pair on its original common probability space.
The world field is the sensed strict-past compensation U+Q-qhat, with
2U delivered to the coarse member. All fields concern primitive data. -/
structure GrainProtocol (F : PhysicalBrownianData Ω 2 2 Unit Unit (Fin 4))
    (C : PhysicalBrownianData Ω 1 2 Unit Unit (Fin 4)) (γ : ℝ) (ε : Fin 2 → ℝ) : Prop where
  measure : C.μ = F.μ
  fine_data : F.data = fineGrainData
  coarse_data : C.data = coarseGrainData
  fine_reads : F.reads = fineGrainReads
  coarse_reads : C.reads = coarseGrainReads
  fine_pause : ∀ c, F.pause c = 1
  coarse_pause : ∀ c, C.pause c = 1
  start : ∀ ω, (F.start ω).val = grainLift (C.start ω).val
  fine_matrix : F.noise.matrix = fineGrainMatrix γ ε
  coarse_matrix : C.noise.matrix = coarseGrainMatrix γ ε
  brownian : C.noise.brownian = F.noise.brownian
  γ_pos : 0 < γ
  ε_pos : ∀ i, 0 < ε i
  sources : BrownianFiltration F.μ F.filtration F.noise.brownian
  world : ∀ h, ChronologicalHistory h → ∀ t ω,
    F.world (max t 0) (actionPast (max t 0) h) ω = fun i ↦
      C.world (max t 0) (actionPast (max t 0) (grainHistory h)) ω 0 / 2 +
      historyPulse 1 (grainHistory (actionPast t h)) t 0 -
      historyPulse 1 (actionPast t h) t i

variable {F : PhysicalBrownianData Ω 2 2 Unit Unit (Fin 4)}
  {C : PhysicalBrownianData Ω 1 2 Unit Unit (Fin 4)} {γ : ℝ} {ε : Fin 2 → ℝ}

theorem GrainProtocol.path_pair (P : GrainProtocol F C γ ε) (ω : Ω)
    (hF : F.Good ω) (hC : C.Good ω) (H : ℝ≥0) :
    GrainPair ((F.globalData ω).toFinite H) ((C.globalData ω).toFinite H) := by
  classical
  refine ⟨P.fine_data,P.coarse_data,?_,?_,?_,?_,P.fine_pause,P.coarse_pause,
    P.start ω,?_,?_⟩
  · change F.reads.guards = _
    rw [P.fine_reads]
  · change C.reads.guards = _
    rw [P.coarse_reads]
  · change (fun c s ↦ F.reads.scores c s) = _
    rw [P.fine_reads]
  · change (fun c s ↦ C.reads.scores c s) = _
    rw [P.coarse_reads]
  · intro t
    change (F.globalData ω).driver ⟨t,t.property.1⟩ =
      grainLift ((C.globalData ω).driver ⟨t,t.property.1⟩)
    simp only [PhysicalNoiseData.globalData,hF,hC,dite_true,ContinuousMap.coe_mk]
    change constantLoading F.noise.matrix F.noise.brownian _ ω =
      grainLift (constantLoading C.noise.matrix C.noise.brownian _ ω)
    rw [P.fine_matrix,P.coarse_matrix,P.brownian]
    exact grain_loading γ ε _ _ ω
  · intro h hh t
    change (if F.Good ω then F.world (max t 0) (actionPast (max t 0) h) ω else 0) =
      fun i ↦ (if C.Good ω then
        C.world (max t 0) (actionPast (max t 0) (grainHistory h)) ω else 0) 0 / 2 +
        historyPulse 1 (grainHistory (actionPast t h)) t 0 -
        historyPulse 1 (actionPast t h) t i
    simp only [hF,hC,ite_true]
    exact P.world h hh t ω

theorem GrainProtocol.complete_run (P : GrainProtocol F C γ ε) :
    F.EvaluatedCompleteRun ∧ C.EvaluatedCompleteRun := by
  constructor
  · apply physicalBrownian_evaluatedCompleteRun
    intro r _
    simpa [P.fine_data,fineGrainData,presenceDifferential] using
      (hasFDerivAt_apply () r).hasFDerivWithinAt
  · apply physicalBrownian_evaluatedCompleteRun
    intro r _
    simpa [P.coarse_data,coarseGrainData,presenceDifferential] using
      (hasFDerivAt_apply () r).hasFDerivWithinAt

end
end MindFormal.CompanionNoisePilot
