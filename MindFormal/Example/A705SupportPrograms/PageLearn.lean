import MindFormal.Example.A705SupportPrograms.PageAct
import MindFormal.Example.A705SupportPrograms.PageRoute

set_option linter.style.header false
set_option linter.style.longLine false

/-! 25.7 part 2 on the lesson world: on the event that the twelve activity/relation innovations
stay within `𝔟` through `1.5`, the lesson taught at address `k` makes V's first act of the probe
window the act `k`, and the computation enters with the gate bank's entering bounds. -/
namespace MindFormal.A705SupportPrograms.Page
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] (L : Lesson) (ς : ℝ) (hς : 0 < ς)
  (G : EquationGround Ω (PageFamily.Coord 3)) (hG : CompletedEquationGround G) (H : ℝ≥0) (ω : Ω)

local notation "run" => StateExperiment.supportHistory (experiment L ς hς G hG H) ω

/-- The learned choice on the lesson world, with the entering state of the computation. -/
theorem lesson_acquires {k' : Fin 3} (hk : L.taught ≠ 0) (hk' : k' ≠ 0) (hkk : L.taught ≠ k')
    (hω : (experiment L ς hς G hG H).own.data.toPhysicalNoiseData.Good ω)
    (hn : SmallNoise (run) (3 / 2) bPrep) (B : ℝ≥0) (hB : tDead ≤ B) :
    ∃ m τ, (((run).native B false).search m).event = some (τ, L.taught) ∧ τ ∈ Icc tProbe tDead ∧
      (∀ m' < m, ∃ τ' i', (((run).native B false).search m').event = some (τ', i') ∧
        τ' < tBlank + 1 / 10) ∧
      (∀ i, mindActivity ((run).state τ) i ≤ 901 / 1000) ∧
      (∀ i, mindTrace ((run).state τ) i () ≤ 901 / 1000) ∧
      (∀ i j, |mindRelation ((run).state τ) i j| ≤ 4468 / 100) ∧
      (2182 / 100 : ℝ) ≤ mindRelation ((run).state τ) L.taught 0 := by
  obtain ⟨hD, hPu, hLt⟩ := lesson_inputs L ς hς G hG H ω hω B hB
  have hP : PulseHyp ς hς G hG H (world L ς hς G) ω L.taught k' :=
    ⟨hk, hk', hkk, hn, hD, hPu⟩
  obtain ⟨m, τ, he, hτ, hearly, hL⟩ :=
    probe_act ς hς G hG H (world L ς hς G) ω hP B hB hLt
  have hτ3 : τ ∈ Icc tBlank τ := ⟨hL.hT, le_rfl⟩
  have hτm := late_mem hL.hTd hτ3
  refine ⟨m, τ, he, hτ, hearly, fun i ↦ act_le' ς hς G hG H (world L ς hς G) ω hn hτm i,
    fun i ↦ trace_le' ς hς G hG H (world L ς hς G) ω hn hτm i, fun i j ↦ ?_,
    late_learned ς hς G hG H (world L ς hς G) ω hL hτ3⟩
  rcases fin3_cases hk hk' hkk i with rfl | rfl | rfl
  · exact (late_rows ς hς G hG H (world L ς hς G) ω hL hτ3 j).2.1.trans (by norm_num)
  · exact (late_rows ς hς G hG H (world L ς hς G) ω hL hτ3 j).1
  · exact (late_rows ς hς G hG H (world L ς hς G) ω hL hτ3 j).2.2.trans (by norm_num)

end
end MindFormal.A705SupportPrograms.Page
