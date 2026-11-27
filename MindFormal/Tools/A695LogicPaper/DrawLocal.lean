import MindFormal.Tools.A695LogicPaper.DrawFilter

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- The Gaussian endpoint comparison only reads its own completed window.
The arbitrary Borel extension on discontinuous paths has no physical effect. -/
theorem filteredSource_local (ν G : ℝ) (t : ℝ≥0)
    (f g : ℝ≥0 → ℝ) (hf : Continuous f) (hg : Continuous g)
    (he : ∀ s ≤ t,f s=g s) :
    filteredSource ν G t f=filteredSource ν G t g := by
  calc
    _ = endpointFilter ν G t ⟨f,hf⟩ := filteredSource_continuous ν G t ⟨f,hf⟩
    _ = endpointFilter ν G t ⟨g,hg⟩ := by
      have hi : (∫ s in (0 : ℝ)..(t : ℝ),ν*Real.exp (ν*s)*(G*(f s.toNNReal-f 0)))=
          ∫ s in (0 : ℝ)..(t : ℝ),ν*Real.exp (ν*s)*(G*(g s.toNNReal-g 0)) := by
        apply intervalIntegral.integral_congr
        intro s hs
        have hst : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr
          ((uIcc_of_le t.coe_nonneg) ▸ hs).2
        dsimp only
        rw [he _ hst,he 0 bot_le]
      unfold endpointFilter ReflectedOU.integralProcess
      dsimp only [ContinuousMap.coe_mk]
      rw [hi,he t le_rfl,he 0 bot_le]
    _ = _ := (filteredSource_continuous ν G t ⟨g,hg⟩).symm

end
end MindFormal.A695LogicPaper.PrivatePaper
