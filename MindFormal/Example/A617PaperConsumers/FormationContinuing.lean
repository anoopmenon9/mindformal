import MindFormal.Example.A617PaperConsumers.FormationNaiveLearning
import MindFormal.Example.A617PaperConsumers.FormationEarlyWeak
import MindFormal.Example.A617PaperConsumers.FormationReturnWriters

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

def HasNativeEvent (P : PhysicalGlobalData 6 2 Unit Unit) (c : Bool) (L U : ℝ) : Prop :=
  ∃ k t i, t ∈ Icc L U ∧ ((P.native horizon c).search k).event = some (t, i)

def HasLearnedValues (P : PhysicalGlobalData 6 2 Unit Unit) (R : ℝ) : Prop :=
  ∃ t ∈ Icc (0 : ℝ) R, ∃ i : Fin 6, ∀ b : Fin 2,
    0 < assembledDrift P.data (P.input t) (P.pulse t) (P.state t) (valueRow (i, b, ()))

variable {Ω : Type*} [MeasurableSpace Ω]
    {B : EquationGround Ω Coord} {hB : CompletedEquationGround B}
    {stage : Fin 3} {w : Word} {ω : Ω} (Q : Tube B hB stage w ω)
local notation "G" => fixedPath B hB stage w ω
include Q

theorem actual_learned_values (h : stage ≠ 0 ∨ w.1.val ≠ 0) :
    HasLearnedValues G (readTime w) := by
  by_cases hs : stage = 0
  · subst stage
    have hn : w.1.val ≠ 0 := h.resolve_left (not_not.mpr rfl)
    let j : Fin w.1.val := ⟨0, Nat.pos_of_ne_zero hn⟩
    refine ⟨ready + 1 / 10, ⟨by norm_num [ready], ?_⟩, letter (w.2 j), ?_⟩
    · have hk : (0 : ℝ) ≤ (w.1.val - 1 : ℕ) := Nat.cast_nonneg _
      rw [readTime, ite_eq_right hn]
      dsimp [aperture]
      linarith only [hk]
    · intro b
      exact naive_first_learned_writers Q hn b
  · refine ⟨1 / 10000, ⟨by norm_num, ?_⟩, 0, ?_⟩
    · exact (by norm_num [ready] : (1 / 10000 : ℝ) ≤ ready).trans (read_time_bounds w).1
    · intro b
      exact early_learned_writers Q hs 0 (by norm_num) b

end
end MindFormal.A617PaperConsumers.Formation
