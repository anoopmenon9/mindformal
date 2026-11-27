import MindFormal.Run.ActualWriting
import MindFormal.Run.OwnCorridor

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- The integrated native D4 equation retains the entering trace.
There is no independent trace innovation in the original construction. -/
theorem trace_activity_dose (P : PhysicalGlobalData 6 2 Unit Unit) (i : Fin 6)
    {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (hrate : P.data.rate () = 10) :
    (∫ s in a..t, P.r s i ()) ≤ P.r a i () / 10 + (∫ s in a..t, P.x s i) := by
  have hx : Continuous (fun s ↦ mindActivity (P.state s) i) := by
    unfold mindActivity
    fun_prop
  have hr : Continuous (fun s ↦ mindTrace (P.state s) i ()) := by
    unfold mindTrace
    fun_prop
  have he := physicalGlobal_increment P (.inr (.inr (.inr (i, ())))) rfl ha hat
  change mindTrace (P.state t) i () - mindTrace (P.state a) i () =
    (∫ s in a..t, P.data.rate () * (mindActivity (P.state s) i - mindTrace (P.state s) i ())) +
      (mindTrace (P.driver t.toNNReal) i () - mindTrace (P.driver a.toNNReal) i ()) at he
  rw [P.driver_trace, P.driver_trace, hrate] at he
  simp only [sub_self, add_zero] at he
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hx.intervalIntegrable a t) (hr.intervalIntegrable a t)] at he
  have hn : 0 ≤ mindTrace (P.state t) i () := (P.realPath t).property.2 i ()
  change _ ≤ mindTrace (P.state a) i () / 10 + (∫ s in a..t, mindActivity (P.state s) i)
  change (∫ s in a..t, mindTrace (P.state s) i ()) ≤ _
  linarith only [he, hn]

end
end MindFormal.A617PaperConsumers.Formation
