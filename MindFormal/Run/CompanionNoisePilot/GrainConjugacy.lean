import MindFormal.Run.CompanionNoisePilot.GrainPair
import MindFormal.Run.CompanionNoisePilot.GrainForcing
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section
open Set MeasureTheory

variable {H : ℝ} {F : PhysicalCouplingData H 2 2 Unit Unit}
  {C : PhysicalCouplingData H 1 2 Unit Unit}

/-- Construct the lifted coarse path with its OWN fine native histories,
verify its full equation, and use native coupled uniqueness. Invariance and
agreement of endogenous records are conclusions. -/
theorem native_grain_conjugacy (P : GrainPair F C) :
    F.coupledPath = grainPhysicalPath C.coupledPath ∧
    (∀ c, grainHistory (F.coupledHistory c).val = (C.coupledHistory c).val) ∧
    ∀ c k, ((C.observe C.coupledPath c).search k).event =
      ((F.observe F.coupledPath c).search k).event.map (fun e ↦ (e.1, (0 : Fin 1))) := by
  let x := grainPhysicalPath C.coupledPath
  let h : ClockHistories 2 := fun c ↦
    ⟨nativeActionHistory (F.observe x c),nativeActionHistory_chronological _⟩
  have hc (c) : grainHistory (h c).val = (C.coupledHistory c).val := by
    exact (grainHistory_native (F.observe x c) (C.observe C.coupledPath c)
      (P.path_records C.coupledPath c)).trans ((physical_coupled_solution C).2 c).symm
  have hclock : (h true).val = (h false).val := P.fine_clocks x
  let U : ℝ → ℝ := fun t ↦ C.world.input (C.coupledHistory false).val t 0 / 2
  let Q : ℝ → ℝ := fun t ↦ historyPulse 1 (C.coupledHistory true).val t 0
  let q := historyPulse 1 (h true).val
  have hmax (t) : max (q t 0) (q t 1) = Q t := by
    change max (historyPulse 1 (h true).val t 0) (historyPulse 1 (h true).val t 1) = _
    rw [← grainHistory_pulse,hc true]
  have hq : ∀ᵐ t ∂volume, max (q t 0) (q t 1) = Q t ∧
      F.world.input (h false).val t = fun i ↦ U t + Q t - q t i := by
    filter_upwards [strict_history_pulse_ae (h false).val 1] with t ht
    refine ⟨hmax t,?_⟩
    rw [P.world _ (h false).property,hc false]
    funext i
    rw [grainHistory_pulse,ht,← hclock]
    change U t + max (q t 0) (q t 1) - q t i = U t + Q t - q t i
    rw [hmax t]
  have hinput : C.world.input (C.coupledHistory false).val = fun t _ ↦ 2 * U t := by
    funext t i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    dsimp [U]
    ring
  have hpulse : historyPulse (C.pause true) (C.coupledHistory true).val =
      fun t _ ↦ Q t := by
    rw [P.coarse_pause]
    funext t i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  have hC : PhysicalFixedSolution C.horizon_nonneg coarseGrainData
      (fun t _ ↦ 2 * U t) (fun t _ ↦ Q t) C.start.val C.driver
      (physicalPathValue C.coupledPath) := by
    simpa only [P.coarse_data,hinput,hpulse] using (physical_coupled_solution C).1
  have hf := grain_fixed_transport C.horizon_nonneg U Q q
    (F.world.input (h false).val) hq C.start.val C.driver
    (physicalPathValue C.coupledPath) hC
  have hd : F.driver = grainPath C.driver := by
    ext t c
    exact congrArg (fun z : FineGrain ↦ z c) (P.driver t)
  have hv : physicalPathValue x = grainPath (physicalPathValue C.coupledPath) := rfl
  have hfixed : PhysicalFixedSolution F.horizon_nonneg F.data
      (F.world.input (h false).val) (historyPulse (F.pause true) (h true).val)
      F.start.val F.driver (physicalPathValue x) := by
    simpa only [P.fine_data,P.fine_pause,P.start,hd,hv,q] using hf
  have hu := physical_coupled_unique F x h ⟨hfixed,fun _ ↦ rfl⟩
  refine ⟨hu.2.symm,?_,?_⟩
  · intro c
    rw [← hu.1]
    exact hc c
  · intro c k
    rw [← hu.2]
    exact P.path_records C.coupledPath c k

end
end MindFormal.CompanionNoisePilot
