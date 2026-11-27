import MindFormal.Example.AstraCarried.Experiment
import MindFormal.Run.PhysicalShift

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ}

/-- Unqualified native focus is derived on the actual history at all
times. The action record is still generated and retained by the run. -/
theorem native_focus_zero (C : Calendar N) (hn : 1 ≤ n) (P : Parameters)
    {e : ℝ} (he : 0 < e) (G : EquationGround Ω (Sources N n))
    (hG : CompletedEquationGround G) (H : ℝ≥0) (ω : Ω)
    (hg : (C.experiment hn P e he G hG H).own.data.toPhysicalNoiseData.Good ω)
    (t : ℝ) : ((C.experiment hn P e he G hG H).supportHistory ω).pulse t = 0 := by
  let E := C.experiment hn P e he G hG H
  let R := E.supportHistory ω
  have hread : R.reads = (mind N n hn P e).reads := by
    simp only [R, E, PhysicalNoiseData.globalData,
      hg, ite_true]
    rfl
  have hnativ (k : ℕ) (s : ℝ) (i : Fin N) :
      ((R.native t true).search k).event ≠ some (s, i) := by
    intro h
    have hb := ((R.native t true).search k).attained s i h |>.2.2
    change 0 ≤ R.reads.guards true (R.realPath s) i at hb
    rw [hread] at hb
    exact (not_le_of_gt (focus_guard_negative N n hn P e _ i)) hb
  funext i
  change nativeFocusPulse (R.native t true) t i = 0
  simp only [nativeFocusPulse]
  split_ifs with h
  · obtain ⟨k, s, hk, _⟩ := h
    exact False.elim (hnativ k s i hk)
  · rfl

end
end MindFormal.AstraCarried
