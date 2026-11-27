import MindFormal.Example.A640Arithmetic.HistoryEnclosure

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Arithmetic.History
noncomputable section
open Set MeasureTheory TaskPreparations
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem baseline_primary (taught : Bool) (t : ℝ) (b : Fin 2) :
    baseline taught t (if b=0 then 6 else 7)=(if b=0 then tiny else tiny/2) := by
  unfold baseline
  split_ifs <;> fin_cases b <;> norm_num [checkingReceived]

theorem primary_return_bound (taught : Bool) (p : ℝ × FiniteActionHistory (Fin 8)) (b : Fin 2) :
    |sourceMind.drift.reward (returned taught p) b| ≤ 2 := by
  rw [reward,abs_of_nonneg (div_nonneg (returned_bounds taught p _).1 tiny_pos.le)]
  apply (div_le_iff₀ tiny_pos).mpr
  have hb := bonus_bounds 6 checkingCode checking_code (pulseMark 10 p.1 p.2) (if b=0 then 6 else 7)
  change baseline taught p.1 (if b=0 then 6 else 7)+_ ≤ _
  rw [baseline_primary]
  fin_cases b <;> norm_num [tiny] at hb ⊢ <;> linarith

theorem core_return (taught : Bool) (p : ℝ × FiniteActionHistory (Fin 8)) (i : Fin 8) (hi : i < 6) :
    returned taught p i=baseline taught p.1 i := by
  have h6 : i≠plus 6 := by change i≠(6:Fin 8);omega
  have h7 : i≠minus 6 := by change i≠(7:Fin 8);omega
  change baseline taught p.1 i+bonus 6 checkingCode (pulseMark 10 p.1 p.2) i=_
  cases pulseMark 10 p.1 p.2 <;> simp [bonus,h6,h7]

variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
  (taught : Bool)

theorem actual_bounds {z : Ω} (hz : (experiment B hB taught).own.data.toPhysicalNoiseData.Good z)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 111) :
    let G := (experiment B hB taught).supportHistory z
    (∀ i,G.input t i∈Icc (0:ℝ) (164/tiny)) ∧
      (∀ b,|G.data.reward (G.input t) b| ≤ 2) ∧
      ∀ i : Fin 8,i < 6 → G.input t i=baseline taught t i := by
  dsimp only
  rw [actual_return B hB taught hz ht]
  exact ⟨returned_bounds taught _,primary_return_bound taught _,core_return taught _⟩

theorem actual_preliminary {z : Ω} (hz : (experiment B hB taught).own.data.toPhysicalNoiseData.Good z)
    (hb : ∀ t∈Icc (0:ℝ) 111,∀ c,|((experiment B hB taught).supportHistory z).driver t.toNNReal c| ≤ tiny) :
    let G := (experiment B hB taught).supportHistory z
    ∀ t∈Icc (0:ℝ) 111,
      (∀ i,mindActivity (G.state t) i∈Icc (0:ℝ) (1001/1000)) ∧
      (∀ i,mindTrace (G.state t) i ()∈Icc (0:ℝ) 2) ∧
      ‖relationBank (G.state t)‖ < 120000 ∧ ‖valueBank (G.state t)‖ < 10000*tiny := by
  apply preliminary _ rfl (actual_initial B hB taught z)
    (fun t ht ↦ (actual_bounds B hB taught hz ht).1)
    (fun t ht ↦ (actual_bounds B hB taught hz ht).2.1) hb

end
end MindFormal.A640Arithmetic.History
