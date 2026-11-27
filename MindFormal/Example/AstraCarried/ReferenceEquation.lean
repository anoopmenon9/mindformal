import MindFormal.Example.AstraCarried.NativePulse
import MindFormal.Example.AstraCarried.ActivityReference

set_option linter.style.header false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
variable {N : ℕ}

/-- The constructed zero-driver comparison has the exact I convolution.
Its ordinary activity floor contributes no extra term for this
nonnegative target. Actual noisy paths retain their original floor push. -/
theorem reference_convolution (C : Calendar N) (P : Parameters)
    (z : PhysicalState N 1 Unit Unit) (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    mindActivity ((C.reference P z).state t) i =
      (C.reference P z).targetConv i t := by
  have h := (C.reference P z).activity_near_targetConv i (ϖ := 0) (t1 := t)
    (by intro s hs; change |(0 : ℝ)| ≤ 0; norm_num) t ⟨ht, le_rfl⟩
  have hh : |mindActivity ((C.reference P z).state t) i -
      (C.reference P z).targetConv i t| = 0 := le_antisymm (by simpa using h) (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp hh)

theorem reference_activity_integral (C : Calendar N) (P : Parameters)
    (z : PhysicalState N 1 Unit Unit) (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    mindActivity ((C.reference P z).state t) i = mindActivity z.val i +
      ∫ s in (0 : ℝ)..t, (P.ν : ℝ) *
        (heldTarget (fun ij ↦ mindRelation z.val ij.1 ij.2) (C.input s)
          (mindActivity ((C.reference P z).state s)) i -
            mindActivity ((C.reference P z).state s) i) := by
  let R := C.reference P z
  have hi : R.targetConv i t - R.targetConv i 0 =
      ∫ s in (0 : ℝ)..t, R.data.activity.ν * (R.target i s - R.targetConv i s) :=
    (expConv_integral (ν := R.data.activity.ν)
      (x₀ := mindActivity (R.state 0) i) ht (R.target_integrable i ht)).2
      0 t le_rfl ht le_rfl
  have h0 : R.targetConv i 0 = mindActivity z.val i := by
    rw [← reference_convolution C P z i le_rfl, physicalGlobal_state_zero]
    rfl
  rw [h0] at hi
  have hf : (∫ s in (0 : ℝ)..t, R.data.activity.ν *
      (R.target i s - R.targetConv i s)) = ∫ s in (0 : ℝ)..t, (P.ν : ℝ) *
      (heldTarget (fun ij ↦ mindRelation z.val ij.1 ij.2) (C.input s)
        (mindActivity (R.state s)) i - mindActivity (R.state s) i) := by
    apply intervalIntegral.integral_congr_Ioo_of_le ht
    intro s hs
    dsimp only [R]
    rw [← reference_convolution C P z i hs.1.le, reference_target C P z hs.1.le]
    rfl
  rw [hf] at hi
  rw [← reference_convolution C P z i ht] at hi
  linarith

end
end MindFormal.AstraCarried
