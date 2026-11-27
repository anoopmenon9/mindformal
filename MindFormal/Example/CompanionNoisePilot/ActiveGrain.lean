import MindFormal.Run.CompanionNoisePilot.GrainProtocol
import MindFormal.Run.CompanionNoisePilot.GrainRegulator
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- Whole-run conjugacy, including the constructed minimal normal pushes
and both optional native timed records on every closed horizon. -/
structure GrainRunCertificate (F : PhysicalGlobalData 2 2 Unit Unit)
    (C : PhysicalGlobalData 1 2 Unit Unit) : Prop where
  path : ∀ t, F.path t = grainPhysicalLift (C.path t)
  push : ∀ t i, F.push t i = (1 / 2) * C.push t 0
  family : ∀ t, GrainFamily (F.path t).val
  inverse : ∀ t, grainFold (F.path t).val = (C.path t).val
  histories : ∀ H c,
    grainHistory (((F.toFinite H).coupledHistory c).val) =
      ((C.toFinite H).coupledHistory c).val
  records : ∀ H c k, C.finiteEvent H c k =
    (F.finiteEvent H c k).map (fun p ↦ (p.1, (0 : Fin 1)))

/-- The declared active grain construction on its original probability
space. No synchronized trajectory, event, record, or probability is assumed.
The full I--III/D4 fixed solutions and native uniqueness derive all fields. -/
theorem active_grain_native {Ω : Type*} [MeasurableSpace Ω]
    (F : PhysicalBrownianData Ω 2 2 Unit Unit (Fin 4))
    (C : PhysicalBrownianData Ω 1 2 Unit Unit (Fin 4))
    [IsProbabilityMeasure F.μ] {γ : ℝ} {ε : Fin 2 → ℝ}
    (P : GrainProtocol F C γ ε) :
    F.EvaluatedCompleteRun ∧ C.EvaluatedCompleteRun ∧
    ∀ᵐ ω ∂F.μ,
      (∀ t, (F.globalData ω).driver t = F.driver.path t ω) ∧
      (∀ t, (C.globalData ω).driver t = C.driver.path t ω) ∧
      GrainRunCertificate (F.globalData ω) (C.globalData ω) := by
  have hc : ∀ᵐ ω ∂F.μ, C.Good ω := by
    rw [← P.measure]
    exact physicalBrownian_good_ae C
  refine ⟨P.complete_run.1,P.complete_run.2,?_⟩
  filter_upwards [physicalBrownian_good_ae F,hc] with ω hF hC
  refine ⟨?_,?_,?_⟩
  · intro t
    simp [PhysicalNoiseData.globalData,hF]
  · intro t
    simp [PhysicalNoiseData.globalData,hC]
  have hp (H : ℝ≥0) := native_grain_conjugacy (P.path_pair ω hF hC H)
  have hx (t : ℝ≥0) : (F.globalData ω).path t =
      grainPhysicalLift ((C.globalData ω).path t) := by
    rw [physicalGlobal_path_eq _ t t le_rfl,physicalGlobal_path_eq _ t t le_rfl,
      (hp t).1]
    rfl
  refine ⟨hx,?_,?_,?_,?_,?_⟩
  · intro t i
    rw [physicalGlobal_push_eq _ t t le_rfl,physicalGlobal_push_eq _ t t le_rfl]
    exact native_grain_regulator (P.path_pair ω hF hC t) _ i
  · intro t
    rw [hx t]
    exact grainLift_family _
  · intro t
    rw [hx t]
    exact grainFold_lift _
  · intro H c
    exact (hp H).2.1 c
  · intro H c k
    exact (hp H).2.2 c k

end
end MindFormal.CompanionNoisePilot
