import MindFormal.Run.CompanionNoisePilot.GrainConjugacy
import MindFormal.Run.AccessibleOutcome.Reference
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section
open Set MeasureTheory
attribute [local instance] Classical.propDecidable

@[simp] theorem grainHistory_empty :
    grainHistory (emptyHistory (Fin 2)) = emptyHistory (Fin 1) := by
  apply Subtype.ext
  funext k
  simp [grainHistory,emptyHistory,emptyActionSlot]

@[simp] theorem grain_past_empty {I : Type*} (t : ℝ) :
    actionPast t (emptyHistory I) = emptyHistory I := by
  apply Subtype.ext
  funext k
  by_cases ht : 0 < t <;> simp [actionPast,emptyHistory,emptyActionSlot,ht]

/-- The empty-record responses obey the same complete transport as the
actual native runs. This is derived from fixed-history uniqueness. -/
theorem grain_empty_response {H : ℝ} {F : PhysicalCouplingData H 2 2 Unit Unit}
    {C : PhysicalCouplingData H 1 2 Unit Unit} (P : GrainPair F C) :
    F.response (AccessibleOutcome.emptyClocks 2) =
      grainPath (C.response (AccessibleOutcome.emptyClocks 1)) := by
  let U : ℝ → ℝ := fun t ↦ C.world.input (emptyHistory (Fin 1)) t 0 / 2
  have heC : historyPulse (C.pause true) (emptyHistory (Fin 1)) =
      fun _ _ ↦ (0 : ℝ) := by
    funext t i
    exact congrFun (AccessibleOutcome.empty_pulse (C.pause true) t) i
  have heF : historyPulse (F.pause true) (emptyHistory (Fin 2)) =
      fun _ _ ↦ (0 : ℝ) := by
    funext t i
    exact congrFun (AccessibleOutcome.empty_pulse (F.pause true) t) i
  have hu : F.world.input (emptyHistory (Fin 2)) = fun t _ ↦ U t := by
    funext t
    rw [P.world _ (emptyHistory_valid _),grainHistory_empty,grain_past_empty,
      grainHistory_empty,AccessibleOutcome.empty_pulse,AccessibleOutcome.empty_pulse]
    simp [U]
  have hC : PhysicalFixedSolution C.horizon_nonneg coarseGrainData
      (fun t _ ↦ 2 * U t) (fun _ _ ↦ 0) C.start.val C.driver
      (C.response (AccessibleOutcome.emptyClocks 1)) := by
    have hi : C.world.input (emptyHistory (Fin 1)) = fun t _ ↦ 2 * U t := by
      funext t i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      dsimp [U]
      ring
    simpa only [P.coarse_data,AccessibleOutcome.emptyClocks,heC,hi] using
      physical_response_spec C (AccessibleOutcome.emptyClocks 1)
  have hf := grain_fixed_transport C.horizon_nonneg U (fun _ ↦ 0) (fun _ _ ↦ 0)
    (fun t _ ↦ U t) (Filter.Eventually.of_forall (fun t ↦ by simp))
    C.start.val C.driver (C.response (AccessibleOutcome.emptyClocks 1)) hC
  have hd : F.driver = grainPath C.driver := by
    ext t c
    exact congrArg (fun s : FineGrain ↦ s c) (P.driver t)
  have hfixed : PhysicalFixedSolution F.horizon_nonneg F.data
      (F.world.input (emptyHistory (Fin 2))) (fun _ _ ↦ 0) F.start.val F.driver
      (grainPath (C.response (AccessibleOutcome.emptyClocks 1))) := by
    simpa only [P.fine_data,hu,P.start,hd] using hf
  exact (physical_response_exists F (AccessibleOutcome.emptyClocks 2)).unique
    (physical_response_spec F (AccessibleOutcome.emptyClocks 2)) (by
      simpa only [AccessibleOutcome.emptyClocks,heF] using hfixed)

end
end MindFormal.CompanionNoisePilot
