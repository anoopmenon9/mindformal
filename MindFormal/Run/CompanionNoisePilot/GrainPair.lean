import MindFormal.Run.CompanionNoisePilot.GrainReads
import MindFormal.Run.CompanionNoisePilot.GrainHistory
import MindFormal.Run.PhysicalCoupledUniqueness
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section
open Set

/-- Primitive data of the active pair. This specifies the printed causal
worlds, starts, coefficients, original additive driver and common instrument.
No trajectory equality, invariant-path or matching-record premise occurs. -/
structure GrainPair {H : ℝ} (F : PhysicalCouplingData H 2 2 Unit Unit)
    (C : PhysicalCouplingData H 1 2 Unit Unit) : Prop where
  fine_data : F.data = fineGrainData
  coarse_data : C.data = coarseGrainData
  fine_guard : F.guard = fineGrainReads.guards
  coarse_guard : C.guard = coarseGrainReads.guards
  fine_score : F.score = fun c (s : PhysicalState 2 2 Unit Unit) ↦ fineGrainReads.scores c s
  coarse_score : C.score = fun c (s : PhysicalState 1 2 Unit Unit) ↦ coarseGrainReads.scores c s
  fine_pause : ∀ c, F.pause c = 1
  coarse_pause : ∀ c, C.pause c = 1
  start : F.start.val = grainLift C.start.val
  driver : ∀ t, F.driver t = grainLift (C.driver t)
  world : ∀ h, ChronologicalHistory h → ∀ t,
    F.world.input h t = fun i ↦ C.world.input (grainHistory h) t 0 / 2 +
      historyPulse 1 (grainHistory (actionPast t h)) t 0 -
      historyPulse 1 (actionPast t h) t i

def grainPhysicalPath {H : ℝ} (x : C(HorizonTime H, PhysicalState 1 2 Unit Unit)) :=
  grainPhysicalLift.comp x

theorem grainPhysicalPath_extend {H : ℝ} (hH : 0 ≤ H)
    (x : C(HorizonTime H, PhysicalState 1 2 Unit Unit)) (t : ℝ) :
    (grainPhysicalPath x).IccExtend hH t = grainPhysicalLift (x.IccExtend hH t) := rfl

variable {H : ℝ} {F : PhysicalCouplingData H 2 2 Unit Unit}
  {C : PhysicalCouplingData H 1 2 Unit Unit}

/-- Projection of both native clocks on any lifted physical path. -/
theorem GrainPair.path_records (P : GrainPair F C)
    (x : C(HorizonTime H, PhysicalState 1 2 Unit Unit)) (c : Bool) :
    ∀ k, ((C.observe x c).search k).event =
      ((F.observe (grainPhysicalPath x) c).search k).event.map
        (fun e ↦ (e.1, (0 : Fin 1))) := by
  apply native_schedule_project_parameters (F.observe (grainPhysicalPath x) c)
    (C.observe x c) ((P.fine_pause c).trans (P.coarse_pause c).symm)
  intro t
  rw [P.fine_guard,P.coarse_guard,grainPhysicalPath_extend]
  exact grain_qualification _ c

/-- On every physical path in the fine member, the two clocks coincide,
because all contents are aware and Y=O with equal bars and pauses. -/
theorem GrainPair.fine_clocks (P : GrainPair F C)
    (x : C(HorizonTime H, PhysicalState 2 2 Unit Unit)) :
    nativeActionHistory (F.observe x true) = nativeActionHistory (F.observe x false) := by
  apply Subtype.ext
  funext k
  have he : ((F.observe x true).search k).event =
      ((F.observe x false).search k).event := by
    apply native_schedule_retest_parameters (F.observe x true) (F.observe x false)
      ((P.fine_pause true).trans (P.fine_pause false).symm)
    · funext t i
      rw [P.fine_score]
      rfl
    · intro t i
      rw [P.fine_guard]
      exact (fineGrain_qualification _ i false).trans
        (fineGrain_qualification _ i true).symm
  simp only [nativeActionHistory,he]

end
end MindFormal.CompanionNoisePilot
