import MindFormal.Run.NativeWriterKernel
import MindFormal.Chapters.Ch12.Writers
set_option linter.style.header false

namespace MindFormal.Judgment
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The signed acquired increment after damping of the prior relation.
This is an expression in the original history, not an assumed certificate. -/
def acquiredIncrement (G : PhysicalGlobalData N n T Λ) (i j : Fin N) (t : ℝ) : ℝ :=
  (doseRetention (nativeWriterLoss G i j) t-1)*G.W 0 i j+
    (∫ s in (0:ℝ)..t, doseKernel (nativeWriterLoss G i j) t s*nativeWriterForcing G i j s)+
    (G.driver t.toNNReal (.inl (i,j))-∫ s in (0:ℝ)..t,
      doseKernel (nativeWriterLoss G i j) t s*nativeWriterLoss G i j s*
        G.driver s.toNNReal (.inl (i,j)))

/-- PF1.5 on the complete history. The two writers, all other predictors,
current gain and own innovation remain inside the existing kernel. -/
theorem planning_history (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (t : ℝ) (ht : 0 ≤ t) (on cue : Fin N) :
    let G := E.supportHistory ω
    (G.W t on cue-G.W 0 on cue = acquiredIncrement G on cue t) ∧
    (G.W t on cue*G.x t cue-G.W 0 on cue*G.x 0 cue =
      acquiredIncrement G on cue t*G.x t cue+
        G.W 0 on cue*(G.x t cue-G.x 0 cue)) ∧
    ((0 < acquiredIncrement G on cue t ∧ 0 ≤ G.W 0 on cue ∧
        0 < G.x t cue ∧ G.x 0 cue ≤ G.x t cue) →
      G.W 0 on cue < G.W t on cue ∧
        G.W 0 on cue*G.x 0 cue < G.W t on cue*G.x t cue) := by
  dsimp only
  let G := E.supportHistory ω
  have hk := nativeWriter_kernel G on cue ht
  have hi : G.W t on cue-G.W 0 on cue = acquiredIncrement G on cue t := by
    rw [hk]
    unfold acquiredIncrement
    ring
  refine ⟨hi, ?_, ?_⟩
  · rw [← hi]
    ring
  · rintro ⟨hgain,hprior,hx,hrecent⟩
    have hW : G.W 0 on cue < G.W t on cue := by linarith [hi]
    refine ⟨hW, ?_⟩
    exact (mul_le_mul_of_nonneg_left hrecent hprior).trans_lt
      (mul_lt_mul_of_pos_right hW hx)

end
end MindFormal.Judgment
