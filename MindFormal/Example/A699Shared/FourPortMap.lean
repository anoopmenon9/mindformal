import MindFormal.Example.AstraCarried.PulseRead
set_option linter.style.header false

namespace MindFormal.A699Shared.FourPort
noncomputable section
open AstraCarried

/-- The fixed physical encoder of CC5, before and after learning.
Only the four feature ports receive input. Fine and parent wholes are
unfed; their later activity must be produced by the learned full bank. -/
def triangle (z : ℝ) (j : Fin 4) : ℝ := max (1 - |z - (j : ℝ)|) 0

theorem triangle_bounds (z : ℝ) (j : Fin 4) : triangle z j ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨le_max_right _ _, max_le ?_ (by norm_num)⟩
  linarith [abs_nonneg (z - (j : ℝ))]

theorem triangle_continuous (j : Fin 4) : Continuous (fun z ↦ triangle z j) := by
  unfold triangle
  fun_prop

def feature (j : Fin 4) : Fin 10 := ⟨j, by omega⟩
def fine (j : Fin 4) : Fin 10 := ⟨j + 4, by omega⟩
def parent (j : Fin 4) : Fin 10 := if (j : ℕ) < 2 then 8 else 9

def physicalInput (U z : ℝ) (i : Fin 10) : ℝ :=
  if hi : (i : ℕ) < 4 then U * triangle z ⟨i, hi⟩ else 0

theorem physicalInput_nonnegative {U : ℝ} (hU : 0 ≤ U) (z : ℝ) (i : Fin 10) :
    0 ≤ physicalInput U z i := by
  unfold physicalInput
  split_ifs
  · exact mul_nonneg hU (triangle_bounds _ _).1
  · exact le_rfl

theorem physicalInput_bound {U : ℝ} (hU : 0 ≤ U) (z : ℝ) :
    ‖physicalInput U z‖ ≤ U := by
  apply (pi_norm_le_iff_of_nonneg hU).mpr
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg (physicalInput_nonnegative hU z i)]
  unfold physicalInput
  split_ifs
  · exact (mul_le_mul_of_nonneg_left (triangle_bounds _ _).2 hU).trans_eq (mul_one U)
  · exact hU

theorem physicalInput_integer (U : ℝ) (j : Fin 4) :
    physicalInput U (j : ℝ) = cueActivity {feature j} U := by
  funext i
  fin_cases j <;> fin_cases i <;>
    norm_num [physicalInput, triangle, cueActivity, feature]

/-- One common finite pulse amplitude and duration define all views.
The map is action independent, measurable, nonnegative and bounded. -/
def probe (U : ℝ) (hU : 0 ≤ U) (τ z : ℝ) : Calendar 10 :=
  Calendar.pulseThen (physicalInput U z) (physicalInput (1/20) z)
    (physicalInput_nonnegative hU z) (physicalInput_nonnegative (by norm_num) z) τ

theorem probe_integer (U : ℝ) (hU : 0 ≤ U) (τ : ℝ) (j : Fin 4) :
    probe U hU τ (j : ℝ) = Calendar.pulseThen (cueActivity {feature j} U)
      (cueActivity {feature j} (1/20)) (cueActivity_nonnegative _ hU)
      (cueActivity_nonnegative _ (by norm_num)) τ := by
  unfold probe
  simp only [physicalInput_integer]

theorem equal_physical_distances : |(1 : ℝ)-2| = |(0 : ℝ)-1| := by norm_num

end
end MindFormal.A699Shared.FourPort
