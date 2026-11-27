import MindFormal.Run.CompanionNoisePilot.GrainProtocol
import MindFormal.Run.CompanionNoisePilot.GrainReference
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The first-win preparation in 07.11: x=r>0, both initial fine
scores below one, and constant nonnegative U. Later fine-world delivery
is still the declared active strict-past compensation, not a quiet world. -/
structure GrainWinProtocol (F : PhysicalBrownianData Ω 2 2 Unit Unit (Fin 4))
    (C : PhysicalBrownianData Ω 1 2 Unit Unit (Fin 4)) (γ : ℝ) (ε : Fin 2 → ℝ)
    (x w : ℝ) (z : Fin 2 → ℝ) (U : ℝ) : Prop extends GrainProtocol F C γ ε where
  x_pos : 0 < x
  U_nonneg : 0 ≤ U
  scores_below : ∀ i, x + z i < 1
  prepared : ∀ ω, (C.start ω).val = grainPrepared x w z
  constant_world : ∀ t h ω, C.world t h ω = fun _ ↦ 2 * U

theorem GrainWinProtocol.reference_data
    {F : PhysicalBrownianData Ω 2 2 Unit Unit (Fin 4)}
    {C : PhysicalBrownianData Ω 1 2 Unit Unit (Fin 4)} {γ : ℝ} {ε : Fin 2 → ℝ}
    {x w U : ℝ} {z : Fin 2 → ℝ} (P : GrainWinProtocol F C γ ε x w z U)
    (ω : Ω) (hC : C.Good ω) :
    GrainReferenceData ((C.globalData ω).toFinite (⟨1, by norm_num⟩ : ℝ≥0)) x w z U := by
  classical
  refine ⟨P.coarse_data,P.prepared ω,?_⟩
  funext t
  change (if C.Good ω then
    C.world (max t 0) (actionPast (max t 0) (emptyHistory (Fin 1))) ω else 0) = _
  simp only [hC,ite_true,P.constant_world]

end
end MindFormal.CompanionNoisePilot
