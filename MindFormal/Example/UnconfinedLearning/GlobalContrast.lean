import MindFormal.Example.UnconfinedLearning.Contrast
import MindFormal.Run.PhysicalGlobalEquations
set_option linter.style.header false

/-! The exact contrast identity on any global physical realization of
the specified drift. This conditional ingredient does not construct that
realization from the source coefficients or discharge source admission. -/

namespace MindFormal.UnconfinedLearning
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- The assembled coordinate equations and the proved writer cancellation
give the contrast's exact additive-driver identity. `G` is an explicit
primitive global realization and `hd` identifies its full drift; constructing
such a `G` from ST6--ST7 is still required for the worked-example clause. -/
theorem global_contrast (ε : ℝ) (G : PhysicalGlobalData 1 2 Unit Unit)
    (hd : G.data = (mind ε).drift) (t : ℝ) (ht : 0 ≤ t) :
    contrast (G.state t) = contrast (G.state 0) + contrast (G.driver t.toNNReal) := by
  have h0 := physicalGlobal_coordinate_equation G t ht (valueCoord 0)
  have h1 := physicalGlobal_coordinate_equation G t ht (valueCoord 1)
  have hi : (∫ r in (0 : ℝ)..t,
      assembledDrift G.data (G.input r) (G.pulse r) (G.state r) (valueCoord 0)) =
      (∫ r in (0 : ℝ)..t,
        assembledDrift G.data (G.input r) (G.pulse r) (G.state r) (valueCoord 1)) / 2 := by
    rw [← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro r _
    have h := writer_cancellation ε (G.input r) (G.pulse r) (G.state r)
    rw [← hd] at h
    change assembledDrift G.data (G.input r) (G.pulse r) (G.state r) (valueCoord 0) -
      assembledDrift G.data (G.input r) (G.pulse r) (G.state r) (valueCoord 1) / 2 = 0 at h
    linarith
  simp only [valueCoord] at h0 h1 hi
  simp only [contrast, mindValue]
  rw [hi] at h0
  linarith

end
end MindFormal.UnconfinedLearning
