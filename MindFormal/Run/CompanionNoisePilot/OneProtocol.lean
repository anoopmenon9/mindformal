import MindFormal.Run.CompanionNoisePilot.OneNoise
import MindFormal.Run.EvaluatedGlobalRun
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The printed one-content primitive protocol. The full completion D,
original independent four-source matrix, zero action-insensitive world,
native reads/pauses and deterministic start are specified. All stochastic
existence/regularity data are the primitive PhysicalBrownianData contract;
no realized event, target, path equality, record or chance is an input. -/
structure OneProtocol (D : PhysicalBrownianData Ω 1 2 Unit Unit (Fin 4))
    (a m γ : ℝ) (ε : Fin 4 → ℝ) (vstart : ℝ) : Prop where
  a_pos : 0 < a
  a_le : a ≤ 1 / 100
  m_pos : 0 < m
  m_le : m ≤ 1 / 100
  γ_pos : 0 < γ
  γ_le : γ ≤ 1 / 1000
  data : D.data = pilotData 0 a m γ (1 / 5) (by norm_num) (by norm_num)
  world : ∀ t h ω, D.world t h ω = 0
  reads : D.reads = pilotReads 1 (1 / 20) (1 / 2) (11 / 20)
  focus_pause : D.pause true = 1
  action_pause : D.pause false = 3 / 10
  matrix : D.noise.matrix = oneMatrix ε
  ε_pos : ∀ j, 0 < ε j
  ε_le : ∀ j, ε j ≤ 1 / 10000
  start : ∀ ω, D.start ω = oneStart vstart
  sources : BrownianFiltration D.μ D.filtration D.noise.brownian

variable {D : PhysicalBrownianData Ω 1 2 Unit Unit (Fin 4)}
  {a m γ vstart : ℝ} {ε : Fin 4 → ℝ}

theorem OneProtocol.path_setup (P : OneProtocol D a m γ ε vstart) (ω : Ω) :
    OneSetup (D.globalData ω) a m γ := by
  classical
  have hz : (D.globalData ω).state 0 = (oneStart vstart).val := by
    rw [physicalGlobal_state_zero]
    change (D.start ω).val = _
    rw [P.start ω]
  refine ⟨P.a_pos, P.a_le, P.m_pos, P.m_le, P.γ_pos, P.γ_le, P.data, ?_, ?_, ?_, ?_,
    P.reads, P.focus_pause, P.action_pause⟩
  · intro t
    change (if D.Good ω then D.world (max t 0) _ ω else 0) = 0
    rw [P.world]
    split_ifs <;> rfl
  · rw [hz]; norm_num [oneStart, mindActivity]
  · rw [hz]; norm_num [oneStart, mindTrace]
  · rw [hz]; rfl

theorem OneProtocol.value_start (P : OneProtocol D a m γ ε vstart) (ω : Ω) :
    mindValue ((D.globalData ω).state 0) 0 0 () = vstart ∧
      mindValue ((D.globalData ω).state 0) 0 1 () = 0 := by
  rw [physicalGlobal_state_zero]
  change mindValue (D.start ω).val 0 0 () = _ ∧ mindValue (D.start ω).val 0 1 () = _
  rw [P.start ω]
  simp [oneStart, mindValue]

theorem OneProtocol.quiet (P : OneProtocol D a m γ ε 0) :
    OneProtocol (quietData D) a m γ ε (-1 / 5) :=
  ⟨P.a_pos, P.a_le, P.m_pos, P.m_le, P.γ_pos, P.γ_le, P.data, P.world, P.reads,
    P.focus_pause, P.action_pause, P.matrix, P.ε_pos, P.ε_le, (fun _ ↦ rfl), P.sources⟩

/-- The actual presence derivative is the unit trace projection. Thus
the primitive native stochastic construction satisfies all seven complete
run fields for I--V and D4 with its original supplied noise. -/
theorem OneProtocol.complete_run (P : OneProtocol D a m γ ε vstart) : D.EvaluatedCompleteRun := by
  apply physicalBrownian_evaluatedCompleteRun
  intro r _
  simpa [P.data, pilotData, presenceDifferential] using
    (hasFDerivAt_apply () r).hasFDerivWithinAt

end
end MindFormal.CompanionNoisePilot
