import MindFormal.Example.ReceptionExtension.Reference

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceptionExtension
noncomputable section
open Set
open scoped NNReal

def strength (extended : Bool) : ℝ := if extended then 20 else 0

theorem strength_nonnegative (extended : Bool) : 0 ≤ strength extended := by
  cases extended <;> norm_num [strength]

def fieldLipschitz (extended : Bool) : ℝ≥0 :=
  fullBoxLipschitz (mind (strength extended) 1 1).drift
    (physical_regular (strength_nonnegative extended) (by norm_num)) 3 3

def fieldBound (extended : Bool) : ℝ :=
  fullBoxDriftBound (mind (strength extended) 1 1).drift
    (physical_regular (strength_nonnegative extended) (by norm_num)) 3 3

/-- Common finite constants for all twelve coordinates and both phases.
They come from the already proved physical coefficient regularity. -/
def commonL : ℝ≥0 := max 1 (max (fieldLipschitz false) (fieldLipschitz true))

def commonB : ℝ := max 1 (max (fieldBound false) (fieldBound true))

theorem common_bounds : (1:ℝ) ≤ commonL ∧ 1 ≤ commonB ∧
    ∀ extended, (fieldLipschitz extended:ℝ) ≤ commonL ∧ fieldBound extended ≤ commonB := by
  refine ⟨by exact_mod_cast le_max_left (1:ℝ≥0) _,le_max_left _ _,?_⟩
  intro extended
  cases extended <;> constructor
  · exact_mod_cast (le_max_left _ _).trans (le_max_right (1:ℝ≥0) _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact_mod_cast (le_max_right _ _).trans (le_max_right (1:ℝ≥0) _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

theorem start_norm : ‖start.val‖ ≤ 2 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).mpr
  intro c
  rcases c with ij | (i | (iba | il))
  · rcases ij with ⟨i,j⟩
    fin_cases i <;> norm_num [start,data]
  · norm_num [start,data]
  · rcases iba with ⟨i,b,a⟩
    fin_cases b <;> norm_num [start,data]
  · norm_num [start,data]

theorem ball_norm {r : ℝ} (hr : r ≤ 1/24)
    {s : MindState (Fin 2) 2 Unit Unit} (hs : ‖s-start.val‖ ≤ r) : ‖s‖ ≤ 3 := by
  have hh := norm_add_le (s-start.val) start.val
  rw [sub_add_cancel] at hh
  linarith [start_norm]

/-- On every source radius at most 1/24, the complete reference fields
have proved common bounds. Neither writer nor trace row is omitted. -/
theorem complete_field_bound (extended : Bool) (ε h t : ℝ) {r : ℝ} (hr : r ≤ 1/24)
    (s : MindState (Fin 2) 2 Unit Unit) (phys : PhysicalMindState s)
    (hs : ‖s-start.val‖ ≤ r) :
    ‖assembledDrift (mind (strength extended) ε h).drift
      (calendar h t) firstFocus s‖ ≤ commonB := by
  apply le_trans ?_ (common_bounds.2.2 extended).2
  exact physicalDrift_box_bound (mind (strength extended) 1 1).drift
    (physical_regular (strength_nonnegative extended) (by norm_num)) (by norm_num) (by norm_num)
    _ _ _ (calendar_bounds h t).2 (binary_array_norm _ focus_binary) (ball_norm hr hs)
    (calendar_bounds h t).1 focus_binary phys.2

/-- The full field is Lipschitz on this entire physical ball, including
all signed relations/values and either actual comparison state. -/
theorem complete_field_lipschitz (extended : Bool) (ε h t : ℝ) {r : ℝ} (hr : r ≤ 1/24)
    (s z : MindState (Fin 2) 2 Unit Unit) (phys : PhysicalMindState s)
    (physz : PhysicalMindState z) (hs : ‖s-start.val‖ ≤ r) (hz : ‖z-start.val‖ ≤ r) :
    ‖assembledDrift (mind (strength extended) ε h).drift (calendar h t) firstFocus s-
      assembledDrift (mind (strength extended) ε h).drift (calendar h t) firstFocus z‖ ≤
      commonL*‖s-z‖ := by
  have hi := (physicalDrift_box_lipschitz (mind (strength extended) 1 1).drift
    (physical_regular (strength_nonnegative extended) (by norm_num))
    (R := 3) _ _ (calendar_bounds h t).2 (calendar_bounds h t).1 focus_binary).dist_le_mul
    s ⟨ball_norm hr hs,phys.2⟩ z ⟨ball_norm hr hz,physz.2⟩
  rw [dist_eq_norm,dist_eq_norm] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right (common_bounds.2.2 extended).1 (norm_nonneg _))

/-- Every point in the source ball has strictly positive activities,
so on a closed path prefix inside it the normal regulator is constant. -/
theorem ball_activity_positive {r : ℝ} (hr : r < 1/24)
    {s : MindState (Fin 2) 2 Unit Unit} (hs : ‖s-start.val‖ ≤ r) (i : Fin 2) :
    0 < mindActivity s i := by
  have hh := (norm_le_pi_norm (s-start.val) (.inr (.inl i))).trans hs
  have hh0 : |mindActivity s i-(1/4:ℝ)| ≤ r := by
    simpa [Real.norm_eq_abs,Pi.sub_apply,start,data,mindActivity] using hh
  have hh' := (abs_le.mp hh0).1
  linarith

end
end MindFormal.ReceptionExtension
