import MindFormal.Run.ScalarGlobalHit
import MindFormal.Run.ScalarOUPrefix
import MindFormal.Run.ScalarResidualGeometry
import MindFormal.Tools.BrownianMaximal
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- 02.20 / SE1, B6 global construction. For rate,start>=0, arbitrary target
and any global continuous additive driver, the independently constructed
finite OU solutions agree on every closed prefix. Constant additive noise
is the stochastic application; no compatibility premise is supplied. -/
theorem scalarOU_global_compatible (ν : ℝ≥0) (target : ℝ) {start : ℝ}
    (hs : 0 ≤ start) (w : C(ℝ≥0, ℝ)) (H K : ℝ≥0) (h : H ≤ K) :
    prefixPath ⟨H,H.coe_nonneg,h⟩
      (scalarOU K.coe_nonneg ν target start (scalarRestriction w K)) =
        scalarOU H.coe_nonneg ν target start (scalarRestriction w H) := by
  exact scalarOU_prefix K.coe_nonneg ν target hs (scalarRestriction w K) ⟨H,H.coe_nonneg,h⟩

/-- 02.20 / SE1, B6: the CONSTRUCTED global reflected OU path, obtained by
gluing its independently solved finite horizons with proved compatibility. -/
def scalarGlobalOU (ν : ℝ≥0) (target : ℝ) {start : ℝ} (hs : 0 ≤ start)
    (w : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  horizonGluedPath (fun H ↦ scalarOU H.coe_nonneg ν target start (scalarRestriction w H))
    (scalarOU_global_compatible ν target hs w)

/-- 02.20 / SE1, B6 finite/global identification. Under precisely the rate,
start and driver hypotheses of scalarGlobalOU, its restriction to any
nonnegative horizon is the original finite reflected OU construction.
Both endpoints are included and no limiting probability assertion is used. -/
theorem scalarGlobalOU_restriction (ν : ℝ≥0) (target : ℝ) {start : ℝ}
    (hs : 0 ≤ start) (w : C(ℝ≥0, ℝ)) (H : ℝ≥0) :
    scalarRestriction (scalarGlobalOU ν target hs w) H =
      scalarOU H.coe_nonneg ν target start (scalarRestriction w H) := by
  ext t
  exact horizonGluedValue_eq _ (scalarOU_global_compatible ν target hs w)
    H ⟨t,t.property.1⟩ t.property.2

end
end MindFormal
