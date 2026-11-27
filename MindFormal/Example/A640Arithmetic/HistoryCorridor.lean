import MindFormal.Example.A640Arithmetic.HistoryInputs
import MindFormal.Example.A640Arithmetic.HistoryNoise

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Arithmetic.History
noncomputable section
open Set MeasureTheory TaskPreparations
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

structure Corridor (G : PhysicalGlobalData 8 2 Unit Unit) (taught : Bool) : Prop where
  data : G.data=sourceMind.drift
  reads : G.reads=sourceMind.reads
  pause : G.pause false=20
  initial : G.state 0=History.initial.val
  activity : ∀ t∈Icc (0:ℝ) 111,∀ i,mindActivity (G.state t) i∈Icc (0:ℝ) (1001/1000)
  trace : ∀ t∈Icc (0:ℝ) 111,∀ i,mindTrace (G.state t) i ()∈Icc (0:ℝ) 2
  relation : ∀ t∈Icc (0:ℝ) 111,‖relationBank (G.state t)‖ < 120000
  value : ∀ t∈Icc (0:ℝ) 111,‖valueBank (G.state t)‖ < 10000*tiny
  input : ∀ t∈Icc (0:ℝ) 111,∃ mark,G.input t=baseline taught t+bonus 6 checkingCode mark
  noise : ∀ t∈Icc (0:ℝ) 111,∀ c,|G.driver t.toNNReal c| ≤ tiny

theorem actual_corridor {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
    (hB : CompletedEquationGround B) (taught : Bool) {z : Ω}
    (hz : (experiment B hB taught).own.data.toPhysicalNoiseData.Good z)
    (hb : ∀ t∈Icc (0:ℝ) 111,∀ c,|((experiment B hB taught).supportHistory z).driver t.toNNReal c| ≤ tiny) :
    Corridor ((experiment B hB taught).supportHistory z) taught := by
  have he := actual_preliminary B hB taught hz hb
  refine ⟨rfl,rfl,?_,actual_initial B hB taught z,
    fun t ht ↦ (he t ht).1,fun t ht ↦ (he t ht).2.1,
    fun t ht ↦ (he t ht).2.2.1,fun t ht ↦ (he t ht).2.2.2,?_,hb⟩
  · change sourceMind.pause false=20
    norm_num [sourceMind,TaskPreparations.mind,RationalMind.toInstance,sourceData,TaskPreparations.data]
  · intro t ht
    rw [actual_return B hB taught hz ht]
    exact ⟨_,rfl⟩

namespace Corridor
variable {G : PhysicalGlobalData 8 2 Unit Unit} {taught : Bool} (C : Corridor G taught)
include C

theorem core {t : ℝ} (ht : t∈Icc (0:ℝ) 111) (i : Fin 8) (hi : i < 6) :
    G.input t i=baseline taught t i := by
  obtain ⟨mark,hm⟩ := C.input t ht
  have h6 : i≠plus 6 := by change i≠(6:Fin 8);omega
  have h7 : i≠minus 6 := by change i≠(7:Fin 8);omega
  rw [hm]
  cases mark <;> simp [bonus,h6,h7]

/-- D4 preserves the old h trace on the teaching unit and makes every
other sender presence small; neither relation writer is held. -/
theorem teaching_trace {t : ℝ} (ht : t∈Icc (0:ℝ) 1) (i : Fin 8) :
    |mindTrace (G.state t) i ()-(if i=1 then 1 else 0)| ≤ 2*tiny := by
  have hs : mindTrace (G.state 0) i ()=(if i=1 then 1 else 0) := by
    rw [C.initial]
    fin_cases i <;> norm_num [History.initial,prepared,mindTrace,checkingTrace]
  have hh := physical_trace_window G i () (X:=1001/1000) le_rfl ht.1
    (fun r hr ↦ (C.activity r ⟨hr.1,by linarith [hr.2,ht.2]⟩ i).2)
  rw [C.data,History.rate,hs] at hh
  have he := Real.add_one_le_exp (-tiny*(t-0))
  have heps := tiny_pos
  rw [sub_zero] at he hh
  simp only [neg_mul] at he
  have hmul : tiny*t ≤ tiny := by nlinarith [mul_le_mul_of_nonneg_left ht.2 heps.le]
  have hmul0 : 0 ≤ tiny*t := mul_nonneg heps.le ht.1
  apply abs_le.mpr
  split_ifs at hs hh ⊢ <;> norm_num at hs hh ⊢ <;>
    constructor <;> nlinarith

theorem value_coordinate {t : ℝ} (ht : t∈Icc (0:ℝ) 111) (i : Fin 8) (b : Fin 2) :
    |mindValue (G.state t) i b ()| < 10000*tiny := by
  exact (show |mindValue (G.state t) i b ()| ≤ ‖valueBank (G.state t)‖ by
    simpa only [valueBank,Real.norm_eq_abs] using norm_le_pi_norm (valueBank (G.state t)) (i,b)).trans_lt
      (C.value t ht)

end Corridor
end
end MindFormal.A640Arithmetic.History
