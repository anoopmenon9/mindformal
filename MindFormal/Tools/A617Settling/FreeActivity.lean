import MindFormal.Tools.A617Settling.PathDensity
import MindFormal.Tools.Skorokhod
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The free zero-floor activity path used only inside the equivalent
Brownian-law argument. The physical native process keeps its full drift. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory
open scoped NNReal

theorem floorReflection_continuous (H : ℝ) : Continuous (@floorReflection H) := by
  apply (show LipschitzWith 2 (@floorReflection H) from ?_).continuous
  refine LipschitzWith.of_dist_le_mul fun f g ↦ ?_
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro t
  rw [Real.dist_eq]
  apply floorReflection_error f g t (dist_nonneg (x := f) (y := g))
  intro s _
  simpa only [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := f) (g := g) s

def realHorizonNN (H : ℝ≥0) : C(HorizonTime (H : ℝ), Icc (0 : ℝ≥0) H) :=
  ⟨fun t ↦ ⟨⟨t, t.property.1⟩, bot_le, t.property.2⟩, by fun_prop⟩

def freeActivityInput (H : ℝ≥0) (x ε : ℝ) (w : C(Icc (0 : ℝ≥0) H, ℝ)) :
    C(HorizonTime (H : ℝ), ℝ) :=
  ContinuousMap.const _ x + ε • w.comp (realHorizonNN H)

def freeActivityEndpoint (H : ℝ≥0) (x ε : ℝ) (w : C(Icc (0 : ℝ≥0) H, ℝ)) : ℝ :=
  floorReflection (freeActivityInput H x ε w) ⟨H, H.coe_nonneg, le_rfl⟩

theorem freeActivityEndpoint_continuous (H : ℝ≥0) (x ε : ℝ) :
    Continuous (freeActivityEndpoint H x ε) := by
  have hc : Continuous (fun w : C(Icc (0 : ℝ≥0) H, ℝ) ↦ w.comp (realHorizonNN H)) :=
    ContinuousMap.continuous_precomp _
  apply (continuous_eval_const _).comp
    ((floorReflection_continuous H).comp (continuous_const.add (hc.const_smul ε)))

end
end MindFormal.A617Settling
