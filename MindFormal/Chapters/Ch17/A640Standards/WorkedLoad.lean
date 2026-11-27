import MindFormal.Chapters.Ch17.A640Standards.HeldPool
set_option linter.style.header false

namespace MindFormal.A640Standards.HeldPool.Worked
noncomputable section
open Set

/-- RM1.18's explicitly held two-port supports. -/
def exampleSupport : Fin 2 → ℝ := ![8/5, 1]
/-- RM1.18's positive requirements, fixed before the comparison. -/
def exampleNeed : Fin 2 → ℝ := ![1/5, 1/10]

/-- A rational enclosure of the comparison's exponential, obtained
from Mathlib's proved exponential bounds, not numerical evaluation. -/
theorem example_decay : (497870 : ℝ) / 10000000 < Real.exp (-3) ∧
    Real.exp (-3) < (497871 : ℝ) / 10000000 := by
  have hlo := Real.exp_neg_one_gt_d9
  have hhi := Real.exp_neg_one_lt_d9
  have he : Real.exp (-3) = Real.exp (-1) ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [he]
  have hl : (0.36787944116 : ℝ)^3 < Real.exp (-1)^3 := by gcongr
  have hu : Real.exp (-1)^3 < (0.3678794412 : ℝ)^3 := by gcongr
  constructor <;> norm_num at * <;> linarith

/-- RM1.18's weak-content awareness boundary, to five decimal places. -/
theorem example_awareness_cutoff :
    (3.22082 : ℝ) < 1 / (1/10 + 1/(5 * rise 1 3)) ∧
      1 / (1/10 + 1/(5 * rise 1 3)) < (3.22084 : ℝ) := by
  have hd := example_decay
  have hh := rise_bounds (ν := 1) (H := 3) (by norm_num) (by norm_num)
  have hh0 := hh.1
  have he : rise 1 3 = 1 - Real.exp (-3) := by norm_num [rise]
  have ht : 0 < 1/10 + 1/(5 * rise 1 3) := by positivity
  rw [lt_div_iff₀ ht, div_lt_iff₀ ht]
  have hden : 0 < 5 * rise 1 3 := by positivity
  have hid : 1 / (5 * rise 1 3) * (5 * rise 1 3) = 1 := div_mul_cancel₀ _ hden.ne'
  constructor <;> nlinarith

/-- RM1.18's stronger cutoff is exactly 8/5 of the weak one, and
the pair boundary is exactly four. -/
theorem example_boundaries (P : ℝ) :
    (8/5 : ℝ) / (1/10 + 1/(5 * rise 1 3)) =
      (8/5 : ℝ) * (1 / (1/10 + 1/(5 * rise 1 3))) ∧
    raceMargin (1/10) P (8/5) 1 (1/5) (1/10) = (P - 4)/100 := by
  constructor
  · ring
  · unfold raceMargin
    ring

/-- RM1.19's four endpoint activities on the same comparison. -/
theorem example_activities :
    activity (1/10) 3 (rise 1 3) (8/5) = rise 1 3 * (13/30) ∧
    activity (1/10) 3 (rise 1 3) 1 = rise 1 3 * (7/30) ∧
    activity (1/10) (9/2) (rise 1 3) (8/5) = rise 1 3 * (23/90) ∧
    activity (1/10) (9/2) (rise 1 3) 1 = rise 1 3 * (11/90) := by
  norm_num [activity]

/-- RM1.19's majority-free comparison awareness bits at both ends. -/
theorem example_bits :
    (1/5 : ℝ) ≤ activity (1/10) 3 (rise 1 3) (8/5) ∧
    (1/5 : ℝ) ≤ activity (1/10) 3 (rise 1 3) 1 ∧
    (1/5 : ℝ) ≤ activity (1/10) (9/2) (rise 1 3) (8/5) ∧
    activity (1/10) (9/2) (rise 1 3) 1 < (1/5 : ℝ) := by
  have hd := example_decay
  have he : rise 1 3 = 1 - Real.exp (-3) := by norm_num [rise]
  obtain ⟨h1,h2,h3,h4⟩ := example_activities
  rw [h1,h2,h3,h4]
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- RM1.19's exact four hit times, with the original passage formula. -/
theorem example_hits :
    passageTime 1 (max ((8/5 : ℝ)/3 - 1/10) 0) 0 (1/5) = Real.log (13/7) ∧
    passageTime 1 (max ((1 : ℝ)/3 - 1/10) 0) 0 (1/10) = Real.log (7/4) ∧
    passageTime 1 (max ((8/5 : ℝ)/(9/2) - 1/10) 0) 0 (1/5) = Real.log (23/5) ∧
    passageTime 1 (max ((1 : ℝ)/(9/2) - 1/10) 0) 0 (1/10) = Real.log (11/2) := by
  norm_num [passageTime]

/-- RM1.19: the diffuse endpoint first selects port 2 and the focused
endpoint port 1; both are actual first hits of their declared comparison. -/
theorem example_winners :
    (∃ t ≤ (3 : ℝ), FirstAt
      (fun j ↦ referenceActivity 1 (max (exampleSupport j / 3 - 1/10) 0) 0)
      exampleNeed t 1) ∧
    (∃ t ≤ (3 : ℝ), FirstAt
      (fun j ↦ referenceActivity 1 (max (exampleSupport j / (9/2) - 1/10) 0) 0)
      exampleNeed t 0) := by
  have hn : ∀ j, 0 < exampleNeed j := by intro j; fin_cases j <;> norm_num [exampleNeed]
  have hd := example_decay
  have he : rise 1 3 = 1 - Real.exp (-3) := by norm_num [rise]
  constructor
  · rw [Choice.held_first_iff _ _ (by norm_num) (by norm_num) hn]
    constructor
    · rw [activity_reference]
      norm_num [exampleSupport, exampleNeed, activity]
      linarith
    · intro j hj
      fin_cases j <;> norm_num [exampleSupport, exampleNeed] at *
  · rw [Choice.held_first_iff _ _ (by norm_num) (by norm_num) hn]
    constructor
    · rw [activity_reference]
      norm_num [exampleSupport, exampleNeed, activity]
      linarith
    · intro j hj
      fin_cases j <;> norm_num [exampleSupport, exampleNeed] at *

/-- RM1.18–19: the one fixed diffuse unit and frequency pair calibrate
on this load line exactly at pool three. Neither unit nor p is refitted. -/
theorem example_calibration {P : ℝ} (hP : 0 < P) :
    (activity (1/10) P (rise 1 3) (8/5) / (2 * rise 1 3 / 3) = (13/20 : ℝ) ∧
      activity (1/10) P (rise 1 3) 1 / (2 * rise 1 3 / 3) = (7/20 : ℝ)) ↔ P = 3 := by
  have hh := (rise_bounds (ν := 1) (H := 3) (by norm_num) (by norm_num)).1
  have hχ : 0 < 2 * rise 1 3 / 3 := by positivity
  constructor
  · rintro ⟨ha,_⟩
    have hp := (exact_pool (by norm_num) hP hh hχ (by norm_num)).mp ha
    have he : (8/5 : ℝ) / (1/10 + (2 * rise 1 3 / 3) * (13/20) / rise 1 3) = 3 := by
      field_simp
      ring
    exact hp.trans he
  · intro hp
    subst P
    obtain ⟨h1,h2,_,_⟩ := example_activities
    rw [h1,h2]
    constructor <;> field_simp <;> ring

end
end MindFormal.A640Standards.HeldPool.Worked
