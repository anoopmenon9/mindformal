import MindFormal.Example.A630TwoRaces.RouteFamily
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem raceRoute_prediction {s : MindState (Fin 3) 2 Unit Unit}
    (hs : RaceBox raceRouteInitial.val s) (i : Fin 3) :
    |(∑ k, mindRelation s i k * mindActivity s k) -
      (if i = 1 then 12 * mindActivity s 0 else 0)| ≤ 3 := by
  have hc : (∑ k, mindRelation raceRouteInitial.val i k * mindActivity s k) =
      (if i = 1 then 12 * mindActivity s 0 else 0) := by
    fin_cases i <;> norm_num [raceRouteInitial,mindRelation,Fin.sum_univ_succ]
  rw [← hc,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k, |mindRelation s i k * mindActivity s k -
        mindRelation raceRouteInitial.val i k * mindActivity s k| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin 3, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      rw [← sub_mul,abs_mul,abs_of_nonneg (hs.1 k).1]
      exact (mul_le_mul_of_nonneg_right (hs.2.2.1 i k) (hs.1 k).1).trans
        (by simpa using (hs.1 k).2)
    _ = 3 := by norm_num

/-- A coarse bound on the entire certified box suffices. It retains the
complete shared pool and every relation entry, including their motion. -/
theorem raceRoute_targets (noise : ℝ) {s : MindState (Fin 3) 2 Unit Unit}
    (hs : RaceBox raceRouteInitial.val s) :
    let J := assembledInputs (raceRouteMind noise).drift
      (![4 / 5,0,1] : Fin 3 → ℝ) (fun j ↦ if j = 1 then 1 else 0) s
    normalizedTarget 1 (1 / 10) J 0 = 0 ∧
      3 / 5 ≤ normalizedTarget 1 (1 / 10) J 1 := by
  let R := fun i : Fin 3 ↦ raceDrive raceSmall 100
      ((![4 / 5,0,1] : Fin 3 → ℝ) i) (if i = 1 then 1 else 0) (mindValue s i) +
    (raceSmall : ℝ) * mindTrace s i () + ∑ k, mindRelation s i k * mindActivity s k
  let J := assembledInputs (raceRouteMind noise).drift
    (![4 / 5,0,1] : Fin 3 → ℝ) (fun j ↦ if j = 1 then 1 else 0) s
  have hJ (i) : J i = max (R i) 0 := by
    change max ((raceMind noise 100 (9 / 10)).drive _ _ _ +
      (raceMind noise 100 (9 / 10)).residue (mindTrace s i) +
        ∑ k, mindRelation s i k * mindActivity s k) 0 = _
    rw [race_residue]
    rfl
  have hr (i : Fin 3) : 0 ≤ (raceSmall : ℝ) * mindTrace s i () ∧
      (raceSmall : ℝ) * mindTrace s i () ≤ 1 := by
    constructor
    · exact mul_nonneg (by norm_num [raceSmall]) (hs.2.1 i ()).1
    · exact (mul_le_mul_of_nonneg_left (hs.2.1 i ()).2
        (by norm_num [raceSmall] : 0 ≤ (raceSmall : ℝ))).trans (by norm_num [raceSmall])
  have hd0 : 0 ≤ raceDrive raceSmall 100 (4 / 5) 0 (mindValue s 0) ∧
      raceDrive raceSmall 100 (4 / 5) 0 (mindValue s 0) ≤ 1 := by
    have hv := magnitudeSum_bounds (mindValue s 0)
    constructor
    · exact (raceDrive_bounds (e := (raceSmall : ℝ)) (by norm_num [raceSmall])
        (by norm_num : (0 : ℝ) ≤ 100) (by norm_num) (by simp) _).1
    · change ((4 / 5 : ℝ) + 100 * 0) *
        (1 + (raceSmall : ℝ) * magnitudeSum (mindValue s 0)) ≤ 1
      have hh := mul_le_mul_of_nonneg_left hv.2.le
        (by norm_num [raceSmall] : 0 ≤ (raceSmall : ℝ))
      norm_num [raceSmall] at hh ⊢
      linarith
  have hd1 : 100 ≤ raceDrive raceSmall 100 0 1 (mindValue s 1) ∧
      raceDrive raceSmall 100 0 1 (mindValue s 1) ≤ 102 := by
    have hv := magnitudeSum_bounds (mindValue s 1)
    constructor
    · change 100 ≤ (0 + (100 : ℝ) * 1) *
        (1 + (raceSmall : ℝ) * magnitudeSum (mindValue s 1))
      have hh := mul_nonneg (by norm_num [raceSmall] : 0 ≤ (raceSmall : ℝ)) hv.1
      nlinarith
    · exact (raceDrive_bounds (e := (raceSmall : ℝ)) (by norm_num [raceSmall])
        (by norm_num : (0 : ℝ) ≤ 100) (by norm_num) (by simp) _).2.trans
        (by norm_num [raceSmall])
  have hd2 : 0 ≤ raceDrive raceSmall 100 1 0 (mindValue s 2) ∧
      raceDrive raceSmall 100 1 0 (mindValue s 2) ≤ 2 := by
    have hv := magnitudeSum_bounds (mindValue s 2)
    constructor
    · exact (raceDrive_bounds (e := (raceSmall : ℝ)) (by norm_num [raceSmall])
        (by norm_num : (0 : ℝ) ≤ 100) (by norm_num) (by simp) _).1
    · change ((1 : ℝ) + 100 * 0) *
        (1 + (raceSmall : ℝ) * magnitudeSum (mindValue s 2)) ≤ 2
      have hh := mul_le_mul_of_nonneg_left hv.2.le
        (by norm_num [raceSmall] : 0 ≤ (raceSmall : ℝ))
      norm_num [raceSmall] at hh ⊢
      linarith
  have hR0 : R 0 ≤ 5 := by
    have hp := (abs_le.mp (raceRoute_prediction hs 0)).2
    norm_num at hp
    change raceDrive raceSmall 100 (4 / 5) 0 (mindValue s 0) + _ + _ ≤ 5
    linarith [(hr 0).2]
  have hR1 : 97 ≤ R 1 ∧ R 1 ≤ 118 := by
    have hp := abs_le.mp (raceRoute_prediction hs 1)
    norm_num only [Fin.isValue,ite_true] at hp
    change 97 ≤ raceDrive raceSmall 100 0 1 (mindValue s 1) + _ + _ ∧
      raceDrive raceSmall 100 0 1 (mindValue s 1) + _ + _ ≤ 118
    constructor <;> linarith [(hr 1).1,(hr 1).2,(hs.1 0).1,(hs.1 0).2]
  have hR2 : R 2 ≤ 6 := by
    have hp := (abs_le.mp (raceRoute_prediction hs 2)).2
    norm_num at hp
    change raceDrive raceSmall 100 1 0 (mindValue s 2) + _ + _ ≤ 6
    linarith [(hr 2).2]
  have h0 : 0 ≤ J 0 ∧ J 0 ≤ 5 := by rw [hJ]; exact ⟨le_max_right _ _,max_le hR0 (by norm_num)⟩
  have h1 : 97 ≤ J 1 ∧ J 1 ≤ 118 := by
    rw [hJ,max_eq_left (by linarith [hR1.1])]; exact hR1
  have h2 : 0 ≤ J 2 ∧ J 2 ≤ 6 := by rw [hJ]; exact ⟨le_max_right _ _,max_le hR2 (by norm_num)⟩
  have hp : pool 1 J = 1 + J 0 + J 1 + J 2 := by
    norm_num [pool,Fin.sum_univ_succ]; ring
  have hp0 : 0 < pool 1 J := by rw [hp]; linarith
  have hH : J 0 / pool 1 J - 1 / 10 ≤ 0 := by
    have hh : J 0 ≤ (1 / 10) * pool 1 J := by rw [hp]; linarith
    linarith [(div_le_iff₀ hp0).mpr hh]
  have hL : (7 / 10 : ℝ) ≤ J 1 / pool 1 J := by
    apply (le_div_iff₀ hp0).mpr
    rw [hp]
    linarith
  constructor
  · exact max_eq_right hH
  · exact (by linarith : (3 / 5 : ℝ) ≤ J 1 / pool 1 J - 1 / 10).trans
      (le_max_left _ _)

end
end MindFormal.A630TwoRaces
