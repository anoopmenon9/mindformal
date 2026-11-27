import MindFormal.Chapters.Ch17.A640Standards.WorkedLoad
import MindFormal.Chapters.Ch17.A640Standards.NativeRace

set_option linter.style.header false

namespace MindFormal.A640Standards.HeldPool.Worked
noncomputable section
open Set
open scoped BigOperators

/-- UO1.17: for any real uniform score allowance E, the two specified
race inequalities hold exactly below 1/200 and 1/340 respectively.
The chosen allowance 1/1000 is strictly below both prices. -/
@[clause "19.22" 46]
theorem result_race_prices_19_22_46_L641 (E : ℝ) :
    (((1/10 : ℝ)+E)*(13/30) < ((1/5 : ℝ)-E)*(7/30) ↔ E < 1/200) ∧
    (((1/5 : ℝ)+E)*(11/90) < ((1/10 : ℝ)-E)*(23/90) ↔ E < 1/340) ∧
    (1/1000 : ℝ) < 1/200 ∧ (1/1000 : ℝ) < 1/340 := by
  constructor
  · constructor <;> intro h <;> linarith
  constructor
  · constructor <;> intro h <;> linarith
  norm_num

/-- UO1.17: with the displayed supports 8/5 and 1, offset 1/10,
rate 1 and time 3, all four declared awareness clearances exceed 1/50
at pools 3 and 9/2. This is the fixed held comparison's numeric margin. -/
@[clause "19.22" 46]
theorem result_awareness_clearance_19_22_46_L641 :
    (1/50 : ℝ) < activity (1/10) 3 (rise 1 3) (8/5)-1/5 ∧
    (1/50 : ℝ) < activity (1/10) 3 (rise 1 3) 1-1/5 ∧
    (1/50 : ℝ) < activity (1/10) (9/2) (rise 1 3) (8/5)-1/5 ∧
    (1/50 : ℝ) < 1/5-activity (1/10) (9/2) (rise 1 3) 1 := by
  obtain ⟨h1,h2,h3,h4⟩ := example_activities
  rw [h1,h2,h3,h4]
  have hd := example_decay
  have he : rise 1 3 = 1-Real.exp (-3) := by norm_num [rise]
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- UO1.17: the single fixed unit 2 rise(1,3)/3 is positive. The two
held reads are 13/20 and 7/20 at pool 3, then 23/60 and 11/60 at pool
9/2, whose sum is 17/30. No subsequent renormalization is performed. -/
@[clause "19.22" 46]
theorem result_normalized_reads_19_22_46_L641 :
    let χ := 2*rise 1 3/3
    0 < χ ∧
    activity (1/10) 3 (rise 1 3) (8/5)/χ = (13/20 : ℝ) ∧
    activity (1/10) 3 (rise 1 3) 1/χ = (7/20 : ℝ) ∧
    activity (1/10) (9/2) (rise 1 3) (8/5)/χ = (23/60 : ℝ) ∧
    activity (1/10) (9/2) (rise 1 3) 1/χ = (11/60 : ℝ) ∧
    (23/60 : ℝ)+11/60 = 17/30 := by
  have hh := (rise_bounds (ν := 1) (H := 3) (by norm_num) (by norm_num)).1
  obtain ⟨h1,h2,h3,h4⟩ := example_activities
  dsimp only
  rw [h1,h2,h3,h4]
  refine ⟨by positivity,?_,?_,?_,?_,by norm_num⟩ <;> field_simp <;> ring

/-- The original eligible two-output native search uses the printed
independently certified uniform score allowance. Its winner is an output
of the race theorem, with all eligible earlier times retained. -/
@[clause "19.22" 46]
theorem result_worked_native_search_19_22_46_L641 (bar : ℝ)
    (score₀ score₁ : ℝ → Fin 2 → ℝ)
    (S₀ : NativeSearch (fun t i ↦ if (true : Bool) then score₀ t i - bar else -1) score₀ 0 3)
    (S₁ : NativeSearch (fun t i ↦ if (true : Bool) then score₁ t i - bar else -1) score₁ 0 3)
    (enclosure₀ : ∀ t ∈ Icc (0 : ℝ) 3, ∀ j,
      |score₀ t j - (activity (1 / 10) 3 (rise 1 t) (exampleSupport j) +
        bar - exampleNeed j)| ≤ 1 / 1000)
    (enclosure₁ : ∀ t ∈ Icc (0 : ℝ) 3, ∀ j,
      |score₁ t j - (activity (1 / 10) (9 / 2) (rise 1 t) (exampleSupport j) +
        bar - exampleNeed j)| ≤ 1 / 1000) :
    (∃ t ∈ Icc (0:ℝ) 3,S₀.event = some (t,1)) ∧
      (∃ t ∈ Icc (0:ℝ) 3,S₁.event = some (t,0)) := by
  have hn : ∀ j, (1/1000 : ℝ) < exampleNeed j := by
    intro j; fin_cases j <;> norm_num [exampleNeed]
  have hd := example_decay
  have he : rise 1 3 = 1-Real.exp (-3) := by norm_num [rise]
  constructor
  · apply inner_region (fun _ ↦ true) bar 1 3 (1/1000) (1/10) 3
      exampleSupport exampleNeed score₀ S₀ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hn enclosure₀ 1 rfl
    · norm_num [exampleNeed,exampleSupport,activity]
      linarith
    · intro j hj _ _
      fin_cases j <;> norm_num [exampleNeed,exampleSupport] at *
  · apply inner_region (fun _ ↦ true) bar 1 3 (1/1000) (1/10) (9/2)
      exampleSupport exampleNeed score₁ S₁ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hn enclosure₁ 0 rfl
    · norm_num [exampleNeed,exampleSupport,activity]
      linarith
    · intro j hj _ _
      fin_cases j <;> norm_num [exampleNeed,exampleSupport] at *

/-- UO1.17: if the two actual activities are within E of the displayed
reference activities at a fixed positive unit chi, their normalized sum
is within 2 E/chi of 17/30. The two activity error bounds are the premises. -/
@[clause "19.22" 46]
theorem result_actual_normalization_error_19_22_46_L641 {x₁ x₂ E χ : ℝ}
    (hχ : 0 < χ) (h₁ : |x₁ - χ * (23 / 60)| ≤ E) (h₂ : |x₂ - χ * (11 / 60)| ≤ E) :
    |x₁/χ+x₂/χ-17/30| ≤ 2*E/χ := by
  have he : x₁/χ+x₂/χ-17/30 = ((x₁-χ*(23/60))+(x₂-χ*(11/60)))/χ := by
    field_simp; ring
  rw [he,abs_div,abs_of_pos hχ]
  apply (div_le_div_iff_of_pos_right hχ).mpr
  exact (abs_add_le _ _).trans (by linarith)

end
end MindFormal.A640Standards.HeldPool.Worked
