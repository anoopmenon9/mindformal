import MindFormal.Example.AstraCarried.Coefficients
import MindFormal.Example.AstraCarried.Experiment
import MindFormal.Run.AstraCarried.GainComparison
import MindFormal.Run.RestartedActivity

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N : ℕ}

/-- Constructed deterministic comparison, with a held bank and moving
I/III/D4. It is used only inside the proved slow-learning error bound;
the admitted actual experiment always has positive gain and innovations. -/
def Calendar.reference (C : Calendar N) (P : Parameters)
    (z : PhysicalState N 1 Unit Unit) : PhysicalGlobalData N 1 Unit Unit where
  data := gainComparison (coefficients N P 1) 0
  regular := gainComparison_regular _ (coefficientRegular N P) 0
  rate_nonneg := fun _ ↦ by
    change (0 : ℝ) ≤ (P.rate : ℝ)
    exact_mod_cast P.rate_pos.le
  start := z
  driver := 0
  driver_zero := rfl
  driver_trace := fun _ _ _ ↦ rfl
  read := fun t _ ↦ C.input t
  measurable := fun _ _ ↦ C.measurable.comp (continuous_id.max continuous_const).measurable
  nonnegative := fun _ _ t _ i ↦ C.nonnegative t i
  bounded := fun _ _ _ _ ↦ ⟨C.bound, C.bound.coe_nonneg, fun t _ ↦ C.bounded t⟩
  pause := fun _ ↦ 1
  pause_pos := fun _ ↦ by norm_num
  reads := (mind N 1 (by omega) P 1).reads

theorem reference_input (C : Calendar N) (P : Parameters)
    (z : PhysicalState N 1 Unit Unit) {t : ℝ} (ht : 0 ≤ t) :
    (C.reference P z).input t = C.input t := by
  simp only [PhysicalGlobalData.input, Calendar.reference, max_eq_left ht]

theorem reference_focus (C : Calendar N) (P : Parameters)
    (z : PhysicalState N 1 Unit Unit) (t : ℝ) : (C.reference P z).pulse t = 0 := by
  let R := C.reference P z
  have hnativ (k : ℕ) (s : ℝ) (i : Fin N) :
      ((R.native t true).search k).event ≠ some (s, i) := by
    intro h
    have hb := ((R.native t true).search k).attained s i h |>.2.2
    change 0 ≤ (mind N 1 (by omega) P 1).reads.guards true (R.realPath s) i at hb
    exact (not_le_of_gt (focus_guard_negative N 1 (by omega) P 1 _ i)) hb
  funext i
  change nativeFocusPulse (R.native t true) t i = 0
  simp only [nativeFocusPulse]
  split_ifs with h
  · obtain ⟨k, s, hk, _⟩ := h
    exact False.elim (hnativ k s i hk)
  · rfl

theorem reference_bank (C : Calendar N) (P : Parameters)
    (z : PhysicalState N 1 Unit Unit) {t : ℝ} (ht : 0 ≤ t) (i j : Fin N) :
    mindRelation ((C.reference P z).state t) i j = mindRelation z.val i j := by
  let R := C.reference P z
  have hd (s : ℝ) : assembledDrift R.data (R.input s) (R.pulse s) (R.state s)
      (.inl (i, j)) = 0 := by
    simp [R, Calendar.reference, gainComparison, assembledDrift]
  have he := physicalGlobal_coordinate_equation R t ht (.inl (i, j))
  simp only [hd, intervalIntegral.integral_zero, add_zero,
    physicalGlobal_state_zero] at he
  change R.state t (.inl (i, j)) = z.val (.inl (i, j))
  change R.state t (.inl (i, j)) = z.val (.inl (i, j)) + 0 at he
  simpa only [add_zero] using he

theorem reference_activity_le_one (C : Calendar N) (P : Parameters)
    (z : PhysicalState N 1 Unit Unit) (hz : ∀ i, mindActivity z.val i ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    mindActivity ((C.reference P z).state t) i ≤ 1 := by
  let R := C.reference P z
  have hT (s : ℝ) (_ : s ∈ Ioc 0 t) : 0 ≤ R.target i s ∧ R.target i s ≤ 1 := by
    have h := assembledTarget_bounds R.data (R.input s) (R.pulse s) (R.state s) i
    change 0 ≤ R.target i s ∧ R.target i s < 1 - R.data.activity.g at h
    exact ⟨h.1, h.2.le.trans (by linarith [R.data.activity.g_pos])⟩
  have h := R.activity_from_bounds i (a := 0) le_rfl ht (by norm_num) (by norm_num)
    (by norm_num) (by norm_num : (0 : ℝ) ≤ 0) hT (by intro s _; simp [R, Calendar.reference])
  have hx0 : mindActivity (R.state 0) i ≤ 1 := by
    rw [physicalGlobal_state_zero]
    exact hz i
  have hp := Real.exp_pos (-R.data.activity.ν * t)
  have hu := h.2
  simp only [referenceActivity, sub_zero, mul_zero, add_zero] at hu
  nlinarith

end
end MindFormal.AstraCarried
