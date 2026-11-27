import MindFormal.Example.CompanionExchange.MeanSupportSources
import MindFormal.Example.CompanionExchange.MeanSupportClock

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionExchange.MeanSupport
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {singular : Bool} {B : Coord → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {r : PrimitiveGroup.NativeContinuation (group singular) hB}

/-- Actual native W/x/r paths are the uniquely constructed autonomous
closed paths driven by their own original sources. The proof retains IV,
regenerates the irrelevant V record and invokes full coupled uniqueness. -/
theorem native_projection (L : r.Regulator) (H : ℝ≥0) : ∀ᵐ ω ∂μ,
    erasePath (nativeHorizon L H ω) =
      physicalPathValue (closedData H (originalSubsystem hB ω)).coupledPath := by
  filter_upwards [native_fixed L H, projected_innovations L H] with ω hx hw
  obtain ⟨w, hwi, hs⟩ := hx
  let D := closedData H (originalSubsystem hB ω)
  let x := retractPath (erasePath (nativeHorizon L H ω))
  let hist : ClockHistories 1 := fun c ↦
    ⟨nativeActionHistory (D.observe x c), nativeActionHistory_chronological _⟩
  have hv : physicalPathValue x = erasePath (nativeHorizon L H ω) := by
    ext t c
    exact congrFun (physicalRetract_of_physical (eraseValues_physical (hs.2.1 t))) c
  have hp := erase_fixed_solution H.coe_nonneg singular
    (fun s ↦ r.rawMode s.toNNReal ω ()) start.val w (nativeHorizon L H ω) hs
  have hew := hw w hwi
  rw [hew] at hp
  have hzero : eraseValues start.val = start.val := map_zero eraseValues
  rw [hzero, ← hv] at hp
  have hm : EqOn (fun s ↦ r.rawMode s.toNNReal ω ())
      (historyPulse (D.pause true) (hist true).val) (Ico 0 (H : ℝ)) := by
    intro s hsm
    exact native_mode_projected L H ω (originalSubsystem hB ω) ⟨hsm.1, hsm.2.le⟩
  have hsol := physicalSolution_data_before_transfer H.coe_nonneg (mind singular).drift
    (fun _ ↦ 0) (fun s ↦ r.rawMode s.toNNReal ω ())
    (fun _ ↦ 0) (historyPulse (D.pause true) (hist true).val)
    (fun _ _ ↦ rfl) hm start.val (subsystemDriver H (originalSubsystem hB ω))
    (physicalPathValue x) hp
  have hc : PhysicalCoupledSolution D x hist := by
    refine ⟨?_, fun _ ↦ rfl⟩
    have hd : (mind singular).drift = (mind false).drift := rfl
    rw [hd] at hsol
    exact hsol
  exact hv.symm.trans (congrArg physicalPathValue (physical_coupled_unique D x hist hc).2)

end
end MindFormal.CompanionExchange.MeanSupport
