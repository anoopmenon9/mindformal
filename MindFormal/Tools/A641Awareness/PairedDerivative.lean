import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Operator.Asymptotics

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section
open Set Filter Topology Asymptotics

/-- Strict differentiability applies to the difference of two rough
continuous paths when their difference has a derivative. Individual path
derivatives are neither assumed nor inferred. -/
theorem paired_derivative {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (L : E →L[ℝ] F) (x y : ℝ → E) (z d : E)
    (hf : HasStrictFDerivAt f L z) (hx : ContinuousAt x 0) (hy : ContinuousAt y 0)
    (hx0 : x 0=z) (hy0 : y 0=z)
    (hd : HasDerivWithinAt (fun t ↦ x t-y t) d (Ici 0) 0) :
    HasDerivWithinAt (fun t ↦ f (x t)-f (y t)) (L d) (Ici 0) 0 := by
  have hp : Tendsto (fun t ↦ (x t,y t)) (𝓝[Ici 0] (0:ℝ)) (𝓝 (z,z)) := by
    simpa only [hx0,hy0] using
      (hx.tendsto.prodMk_nhds hy.tendsto).mono_left nhdsWithin_le_nhds
  have he : (fun t ↦ f (x t)-f (y t)-L (x t-y t)) =o[𝓝[Ici 0] (0:ℝ)]
      (fun t ↦ x t-y t) := hf.isLittleO.comp_tendsto hp
  have hz : x 0-y 0=0 := by rw [hx0,hy0,sub_self]
  have hb : (fun t ↦ x t-y t) =O[𝓝[Ici 0] (0:ℝ)] (fun t ↦ t) := by
    simpa only [hz,sub_zero] using hd.hasFDerivWithinAt.isBigO_sub
  have herr := he.trans_isBigO hb
  have hlin : (fun t ↦ L (x t-y t-t • d)) =o[𝓝[Ici 0] (0:ℝ)] (fun t ↦ t) := by
    apply (L.isBigO_comp _ _).trans_isLittleO
    simpa only [hz,sub_zero] using hd.isLittleO
  apply HasDerivWithinAt.of_isLittleO
  convert herr.add hlin using 1 <;> funext t
  · simp only [hx0,hy0,sub_self,sub_zero,map_sub,map_smul]
    abel
  · simp only [sub_zero]

end
end MindFormal.A641Awareness
