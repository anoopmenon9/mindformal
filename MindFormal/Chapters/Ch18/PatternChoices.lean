import MindFormal.Chapters.Ch18.Patterns
set_option linter.style.header false

namespace MindFormal.ReadPatterns
noncomputable section
open LoadRegions

/-- On the neighbourhood the residual is exactly P times the two-target
cross-product, using the original clipped targets. -/
theorem utility_cross {α P δ : ℝ} (h : neighbourhood α P δ) :
    utilityResidual P δ = P *
      (need δ 1 * max (exampleSupport 0 / P - 1 / 10) 0 -
       need δ 0 * max (exampleSupport 1 / P - 1 / 10) 0) := by
  have hP := (neighbourhood_holds h).1
  rw [← utility_margin]
  exact raceMargin_target hP (by linarith [h.2.1.2]) (by linarith [h.2.1.2])

/-- KM1.2's utility bit is exactly the first-act event in the existing held
race. At equality the declared priority selects port zero. -/
theorem first_zero_iff {α P δ : ℝ} (h : neighbourhood α P δ) :
    (∃ t ≤ (3 : ℝ), FirstAt
      (fun j ↦ referenceActivity 1 (max (exampleSupport j / P - 1 / 10) 0) 0)
      (need δ) t 0) ↔ 0 ≤ utilityResidual P δ := by
  obtain ⟨hP, _, _, ht, hn, hd⟩ := neighbourhood_holds h
  have hm := utility_cross h
  rw [Choice.held_first_iff _ _ (by norm_num) (by norm_num) hn]
  constructor
  · rintro ⟨_, hp⟩
    rw [hm]
    exact mul_nonneg hP.le (sub_nonneg.mpr (hp 1 (ht 1)).1)
  · intro hu
    rw [hm] at hu
    have hc := (mul_nonneg_iff_of_pos_left hP).mp hu
    refine ⟨?_, ?_⟩
    · rw [activity_reference]
      exact (hd 0).le
    · intro j _
      fin_cases j
      · exact ⟨le_rfl, fun _ ↦ le_rfl⟩
      · exact ⟨sub_nonneg.mp hc, fun _ ↦ by decide⟩

/-- The complementary strict residual gives port one, including the fact
that a tie cannot defeat port zero's priority. -/
theorem first_one_iff {α P δ : ℝ} (h : neighbourhood α P δ) :
    (∃ t ≤ (3 : ℝ), FirstAt
      (fun j ↦ referenceActivity 1 (max (exampleSupport j / P - 1 / 10) 0) 0)
      (need δ) t 1) ↔ utilityResidual P δ < 0 := by
  obtain ⟨hP, _, _, ht, hn, hd⟩ := neighbourhood_holds h
  have hm := utility_cross h
  rw [Choice.held_first_iff _ _ (by norm_num) (by norm_num) hn]
  constructor
  · rintro ⟨_, hp⟩
    obtain ⟨hle, he⟩ := hp 0 (ht 0)
    have hlt : need δ 1 * max (exampleSupport 0 / P - 1 / 10) 0 <
        need δ 0 * max (exampleSupport 1 / P - 1 / 10) 0 :=
      lt_of_le_of_ne hle (fun hEq ↦ by have := he hEq; norm_num at this)
    rw [hm]
    exact mul_neg_of_pos_of_neg hP (sub_neg.mpr hlt)
  · intro hu
    rw [hm] at hu
    have hc := neg_of_mul_neg_right hu hP.le
    refine ⟨?_, ?_⟩
    · rw [activity_reference]
      exact (hd 1).le
    · intro j _
      fin_cases j
      · exact ⟨(sub_neg.mp hc).le, fun hEq ↦ False.elim ((sub_neg.mp hc).ne hEq)⟩
      · exact ⟨le_rfl, fun _ ↦ le_rfl⟩

/-- A convenient label for the computed comparison winner, justified below;
it is not a second native record read. -/
def winner (P δ : ℝ) : Fin 2 := if 0 ≤ utilityResidual P δ then 0 else 1

/-- The label is always the original held race's first selected port by H. -/
theorem winner_actual {α P δ : ℝ} (h : neighbourhood α P δ) :
    ∃ t ≤ (3 : ℝ), FirstAt
      (fun j ↦ referenceActivity 1 (max (exampleSupport j / P - 1 / 10) 0) 0)
      (need δ) t (winner P δ) := by
  by_cases hu : 0 ≤ utilityResidual P δ
  · rw [winner, ite_eq_left hu]
    exact (first_zero_iff h).2 hu
  · rw [winner, ite_eq_right hu]
    exact (first_one_iff h).2 (lt_of_not_ge hu)

/-- The fixed comparison game gives every participant strictly dominant act
zero, independently of every other participant's act. -/
def dominantPayoff {J : Type*} (j : J) (s : J → Fin 2) : ℝ := if s j = 0 then 1 else 0

/-- The repeated profile's computed point law is Nash exactly when every
player selects the declared dominant act. -/
theorem dominant_nash_iff {J : Type*} [Fintype J] [DecidableEq J] (a : J → Fin 2) :
    Games.NashTest (point a) (fun j ↦ point (a j))
      (Games.gamePayoff (fun j ↦ point (a j)) dominantPayoff) ↔ ∀ j, a j = 0 := by
  classical
  rw [point_nash_iff]
  constructor
  · intro h j
    have hj := h j 0
    by_contra ha
    norm_num [dominantPayoff, ha] at hj
  · intro h j d
    fin_cases d <;> norm_num [dominantPayoff, h j]

/-- KM1.4: on any nonempty finite repeated comparison group, the Nash bit
equals the utility bit. Its joint law is the computed product point law. -/
theorem nash_utility_iff {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J] (P δ : ℝ) :
    Games.NashTest (point (fun _ : J ↦ winner P δ)) (fun _ : J ↦ point (winner P δ))
      (Games.gamePayoff (fun _ : J ↦ point (winner P δ)) dominantPayoff) ↔
      0 ≤ utilityResidual P δ := by
  rw [dominant_nash_iff]
  simp [winner]

end
end MindFormal.ReadPatterns
