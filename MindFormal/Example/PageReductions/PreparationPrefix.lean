import MindFormal.Example.PageReductions.PreparationWorld
import MindFormal.Run.PhysicalCausality
set_option linter.style.header false

/-! A stop changes only the future sensory schedule. Same-start,
same-driver uniqueness preserves the entire prepared state at its endpoint. -/
namespace MindFormal.PageReductions.Preparation
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N : ℕ}

theorem quiet_prefix (R S : PhysicalGlobalData N 1 Unit Unit) (T : ℝ≥0)
    (hd : R.data = S.data) (hs : R.start = S.start)
    (hw : ∀ t ≤ T, R.driver t = S.driver t)
    (hu : ∀ t ∈ Ico (0 : ℝ) T, R.input t = S.input t)
    (hq : ∀ t ∈ Ico (0 : ℝ) T, R.pulse t = 0 ∧ S.pulse t = 0) :
    ∀ t ∈ Icc (0:ℝ) T, R.state t = S.state t := by
  let D := R.toFinite T
  let D' := S.toFinite T
  have hew : D.driver = D'.driver := by
    ext t c
    exact congrFun (hw ⟨t,t.property.1⟩ t.property.2) c
  have hx := physicalSolution_data_before_transfer T.coe_nonneg R.data
    (D.world.input (D.coupledHistory false).val) (historyPulse (R.pause true) (D.coupledHistory
      true).val)
    (D'.world.input (D'.coupledHistory false).val) (historyPulse (S.pause true)
      (D'.coupledHistory true).val)
    (by
      intro t ht
      rw [← physicalGlobal_input_eq R T t ⟨ht.1,ht.2.le⟩,
        ← physicalGlobal_input_eq S T t ⟨ht.1,ht.2.le⟩]
      exact hu t ht)
    (by
      intro t ht
      funext i
      rw [← physicalGlobal_pulse_eq R T t ⟨ht.1,ht.2.le⟩,
        ← physicalGlobal_pulse_eq S T t ⟨ht.1,ht.2.le⟩,(hq t ht).1,(hq t ht).2])
    R.start.val D.driver (D.response D.coupledHistory) (physical_response_spec D D.coupledHistory)
  have hx' : PhysicalFixedSolution T.coe_nonneg D'.data (D'.world.input (D'.coupledHistory
    false).val)
      (historyPulse (D'.pause true) (D'.coupledHistory true).val) D'.start.val D'.driver
      (D.response D.coupledHistory) := by
    change PhysicalFixedSolution T.coe_nonneg S.data _ (historyPulse (S.pause true) _)
      S.start.val _ _
    simpa only [hd,hs,hew] using hx
  obtain ⟨U,hU,hbound⟩ := D'.world.bounded (D'.coupledHistory false).val (D'.coupledHistory
    false).property
  obtain ⟨x,_,hunique⟩ := physicalDrift_nonexplosion D'.data D'.regular D'.rate_nonneg
    T.coe_nonneg hU (D'.world.input (D'.coupledHistory false).val)
    (historyPulse (D'.pause true) (D'.coupledHistory true).val)
    (D'.world.measurable _ (D'.coupledHistory false).property) (historyPulse_measurable _ _)
    (fun t ht ↦ by simpa only [PhysicalWorld.input,max_eq_left ht.1] using hbound t ht)
    (fun t ht ↦ by simpa only [PhysicalWorld.input,max_eq_left ht.1] using
      D'.world.nonnegative _ (D'.coupledHistory false).property t ht)
    (fun t _ i ↦ historyPulse_binary _ _ t i) D'.start.val D'.start.property D'.driver
    D'.driver_zero D'.driver_trace
  have he := (hunique _ hx').trans (hunique _ (physical_response_spec D' D'.coupledHistory)).symm
  intro t ht
  rw [physicalGlobal_state_eq R T t ht,physicalGlobal_state_eq S T t ht]
  exact congrArg (fun p : C(HorizonTime (T:ℝ), MindState (Fin N) 1 Unit Unit) ↦ p.IccExtend
    T.coe_nonneg t) he

end
end MindFormal.PageReductions.Preparation
