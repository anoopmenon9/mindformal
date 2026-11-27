import MindFormal.Run.A695LearningValue.FinitePathMap
import MindFormal.Run.A695LearningValue.PrimitiveCongruence
import MindFormal.Run.PhysicalGlobalNative

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]

/-- Identification of the compact-source functional with the existing
native global construction. All equalities concern primitive data; equality
of state paths and histories follows from the coupled construction. -/
theorem FinitePathSystem.global_binding (S : FinitePathSystem N n T Λ J)
    (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0) (w : CompactSources H J)
    (hd : G.data = S.data) (hs : G.start = S.start) (hp : G.pause = S.pause)
    (hr : G.reads = S.reads) (hw : (G.toFinite H).driver = S.driver H w)
    (hu : ∀ t h, G.read t h = S.program.read (t, h)) :
    (G.toFinite H).coupledHistory = (S.finite H w).coupledHistory ∧
      ∀ t : HorizonTime (H : ℝ), G.path ⟨t,t.property.1⟩=S.path H w t := by
  have he : G.toFinite H = S.finite H w := by
    apply physical_coupling_ext
    · exact hd
    · exact hs
    · exact hw
    · exact funext fun t ↦ funext fun h ↦ hu t h
    · exact hp
    · exact congrArg (fun r : PhysicalNativeReads N n T ↦ r.guards (Λ := Λ)) hr
    · exact congrArg (fun r : PhysicalNativeReads N n T ↦ fun c ↦ ⇑(r.scores (Λ := Λ) c)) hr
  refine ⟨congrArg PhysicalCouplingData.coupledHistory he,fun t ↦ ?_⟩
  rw [physicalGlobal_path_eq G H ⟨t,t.property.1⟩ t.property.2,he]
  rfl

end
end MindFormal.A695LearningValue
