import MindFormal.Example.TaskPreparations.Native
import MindFormal.Run.SupportRecords
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The numerical estimates read the original run's fields. These identities
connect the source table to its full target, native output and received world. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

section Table
variable {core : ℕ} (W : Fin (core + 2) → Fin (core + 2) → ℚ)
  (v : Fin (core + 2) → Fin 2 → ℚ) (x r : Fin (core + 2) → ℚ)
  (rewardRate costRate bar pause : ℚ) (outputs : Fin (core + 2) → Bool)
  (hD : (data core W v x r rewardRate costRate bar pause outputs).Admissible)

theorem table_target (s : MindState (Fin (core + 2)) 2 Unit Unit)
    (u q : Fin (core + 2) → ℝ) (i : Fin (core + 2)) :
    normalizedTarget
      (mind (data core W v x r rewardRate costRate bar pause outputs) hD).drift.activity.σ
      (mind (data core W v x r rewardRate costRate bar pause outputs) hD).drift.activity.g
      (assembledInputs
        (mind (data core W v x r rewardRate costRate bar pause outputs) hD).drift u q s) i =
    normalizedTarget 10 (1 / 100)
      (fun j ↦ max (drive (u j) (q j) (mindValue s j) + tiny * mindTrace s j () +
        ∑ k, mindRelation s j k * mindActivity s k) 0) i := by
  norm_num [assembledInputs, rawInput, mind, EquationInstance.drift, RationalMind.toInstance,
    data, positivePartTransform, tinyQ_cast]
  rfl

theorem table_output (s : PhysicalState (core + 2) 2 Unit Unit) (i : Fin (core + 2)) :
    (mind (data core W v x r rewardRate costRate bar pause outputs) hD).reads.scores false s i =
      mindActivity s.val i + mindValue s.val i 0 () - mindValue s.val i 1 () := by
  simp [PhysicalNativeReads.scores, physicalReadState, mind, RationalMind.toInstance,
    RationalMind.readMap, data, linearRead, Fin.sum_univ_succ]
  ring

end Table

theorem actual_input_property {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (E : StateExperiment Ω N 2 Unit Unit (Coord N)) {ω : Ω}
    (hω : E.own.data.toPhysicalNoiseData.Good ω) {t : ℝ} (ht : 0 ≤ t)
    (P : (Fin N → ℝ) → Prop)
    (hworld : ∀ h, ChronologicalHistory h → P (strictPastInput E.world.world t h ω)) :
    P ((E.supportHistory ω).input t) := by
  have he := constructed_input_formula E.own.data.toPhysicalNoiseData t.toNNReal ω
  rw [ite_eq_left hω] at he
  let h := (((E.supportHistory ω).toFinite t.toNNReal).coupledHistory false).val
  change (E.supportHistory ω).input t.toNNReal = strictPastInput E.world.world t.toNNReal h ω at he
  have hp := hworld h (((E.supportHistory ω).toFinite t.toNNReal).coupledHistory false).property
  have he' : (E.supportHistory ω).input t = strictPastInput E.world.world t h ω := by
    simpa only [Real.coe_toNNReal t ht] using he
  rwa [he']

end
end MindFormal.TaskPreparations
