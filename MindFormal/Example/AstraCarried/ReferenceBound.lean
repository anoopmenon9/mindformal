import MindFormal.Example.AstraCarried.ValueZero
import MindFormal.Run.TraceWindowBounds

set_option linter.style.header false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N : ℕ}

/-- A uniform full-state bound, including the carried trace at entrance.
It is independent of the actual positive learning gain and the probe's
innovation amplitude. The value identity uses the full III equation. -/
theorem reference_bound (C : Calendar N) (P : Parameters)
    (z : PhysicalState N 1 Unit Unit) (H : ℝ≥0) {K X B : ℝ}
    (hK : K ≤ B) (h1 : 1 ≤ B) (htrace : X + (P.rate : ℝ) * H ≤ B)
    (hzW : ∀ i j, |mindRelation z.val i j| ≤ K)
    (hzx : ∀ i, mindActivity z.val i ≤ 1)
    (hzv : ∀ i b a, mindValue z.val i b a = 0)
    (hzr : ∀ i l, mindTrace z.val i l ≤ X) :
    ∀ t, ‖referencePath C P z H t‖ ≤ B := by
  intro t
  have hB : 0 ≤ B := (by norm_num : (0 : ℝ) ≤ 1).trans h1
  apply (pi_norm_le_iff_of_nonneg hB).mpr
  intro j
  rcases j with ij | (i | (⟨i,b,a⟩ | ⟨i,l⟩))
  · rw [referencePath_eval]
    change |mindRelation ((C.reference P z).state t) ij.1 ij.2| ≤ B
    rw [reference_bank C P z t.2.1]
    exact (hzW ij.1 ij.2).trans hK
  · rw [referencePath_eval]
    change |mindActivity ((C.reference P z).state t) i| ≤ B
    rw [abs_of_nonneg (((physicalGlobal_coordinate_fields (C.reference P z)).2 t t.2.1).1 i)]
    exact (reference_activity_le_one C P z hzx t.2.1 i).trans h1
  · change |mindValue (referencePath C P z H t) i b a| ≤ B
    rw [reference_value_zero C P z hzv, abs_zero]
    exact hB
  · rw [referencePath_eval]
    change |mindTrace ((C.reference P z).state t) i l| ≤ B
    rw [abs_of_nonneg (((physicalGlobal_coordinate_fields (C.reference P z)).2 t t.2.1).2 i l)]
    have hh := physical_trace_window (C.reference P z) i l (a := 0) (X := 1)
      le_rfl t.2.1 (fun s hs ↦ reference_activity_le_one C P z hzx hs.1 i)
    rw [physicalGlobal_state_zero, sub_zero, mul_one] at hh
    have hr : (0 : ℝ) ≤ (P.rate : ℝ) := by exact_mod_cast P.rate_pos.le
    have hh' : mindTrace ((C.reference P z).state t) i l ≤
        mindTrace z.val i l + (P.rate : ℝ) * t := hh.2
    exact hh'.trans ((add_le_add (hzr i l)
      (mul_le_mul_of_nonneg_left t.2.2 hr)).trans htrace)

end
end MindFormal.AstraCarried
