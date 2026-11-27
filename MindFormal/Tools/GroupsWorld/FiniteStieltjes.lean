import MindFormal.Tools.GroupsWorld.FinitePathIto
import MindFormal.Tools.OwnNoiseToolkit.FVParts
set_option linter.style.header false

/-! The finite-variation term in finite-state Itô is a genuine Stieltjes
integral. It includes continuous singular regulators. -/

namespace MindFormal.GroupsWorld
noncomputable section
open Filter Set
open scoped NNReal Topology

variable {I : Type*} [Fintype I] [DecidableEq I]

def finiteStieltjes (F : (I → ℝ) → ℝ) (X A : ℝ≥0 → I → ℝ) (T : ℝ≥0) : ℝ :=
  ∑ i, StieltjesParts.localIntegral T (fun s ↦ A s i) (fun s ↦ stateFirst F (X s) i)

theorem finiteFirstSum_tendsto_stieltjes {F : (I → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    (T : ℝ≥0) (X A : ℝ≥0 → I → ℝ) (hc : ContinuousOn X (Icc 0 T))
    (hAc : ∀ i, ContinuousOn (fun s ↦ A s i) (Icc 0 T))
    (hAv : ∀ i, BoundedVariationOn (fun s ↦ A s i) (Icc 0 T)) :
    Tendsto (finiteFirstSum F X A T) atTop (𝓝 (finiteStieltjes F X A T)) := by
  have h := tendsto_finsetSum Finset.univ fun i _ ↦
    OwnNoiseToolkit.tendsto_left_sums_integral_local T (fun s ↦ A s i)
      (fun s ↦ stateFirst F (X s) i) (hAv i) (hAc i)
      ((stateFirst_continuous hF i).comp_continuousOn hc)
  convert h using 1
  · funext n
    exact Finset.sum_comm
  · rfl

end
end MindFormal.GroupsWorld
