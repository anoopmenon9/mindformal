import MindFormal.Example.A695LearningValue.OverlapReference

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open Set OverlapSource

def overlapRead : HorizonTime H :=
  ⟨readDelay, by have := read_delay_bounds.1; linarith, read_delay_bounds.2.le⟩

theorem overlap_norm_at_201 (d : Fin 4) (hd : 0 < d.val) {A P : ℝ}
    (hA : A ∈ Icc (19 / 20 : ℝ) (107 / 100))
    (hP : P ∈ Icc (7 / 2 : ℝ) (43 / 10))
    (hF : poolEquation A ((d.val : ℝ) - 1) P = 0) :
    ‖overlapState d A 201 - overlapCenter A ((d.val : ℝ) - 1) P‖ < 1 / 100000 := by
  have hn := overlap_convergence d hd hA hP hF 201 (by norm_num [H])
  refine hn.trans_lt ?_
  norm_num
  exact overlap_exp_margin

theorem overlap_competitor_lower (d : Fin 4) (hd : 0 < d.val) {A P : ℝ}
    (hA : A ∈ Icc (19 / 20 : ℝ) (107 / 100))
    (hP : P ∈ Icc (7 / 2 : ℝ) (43 / 10))
    (hF : poolEquation A ((d.val : ℝ) - 1) P = 0) :
    (11 / 10) / P - 3 / 50 - 3 / 100000 <
      nineFlow (nineCue d A) 201 (d.castLE (by decide : 4 ≤ 9)) := by
  have hn := overlap_norm_at_201 d hd hA hP hF
  have hi (j : Fin 3) :
      |overlapState d A 201 j - overlapCenter A ((d.val : ℝ) - 1) P j| < 1 / 100000 := by
    have hh : |overlapState d A 201 j - overlapCenter A ((d.val : ℝ) - 1) P j| ≤
        ‖overlapState d A 201 - overlapCenter A ((d.val : ℝ) - 1) P‖ := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using
        norm_le_pi_norm (overlapState d A 201 - overlapCenter A ((d.val : ℝ) - 1) P) j
    exact hh.trans_lt hn
  have he : nineFlow (nineCue d A) 201 (d.castLE (by decide : 4 ≤ 9)) -
      ((11 / 10) / P - 3 / 50) =
      (overlapState d A 201 0 - overlapCenter A ((d.val : ℝ) - 1) P 0) -
      (overlapState d A 201 1 - overlapCenter A ((d.val : ℝ) - 1) P 1) -
      (overlapState d A 201 2 - overlapCenter A ((d.val : ℝ) - 1) P 2) := by
    dsimp [overlapState, overlapCenter, sourceX, sourceS, reducedS, equilibriumTarget]
    ring
  have h0 := (abs_lt.mp (hi 0)).1
  have h1 := (abs_lt.mp (hi 1)).2
  have h2 := (abs_lt.mp (hi 2)).2
  linarith

/-- The finite cue and blank interval give every entry of the four-point
table with a strict margin exceeding the actual activity error. -/
theorem overlap_target_margin (d i : Fin 4) (b : Fin 2) :
    (d.val ≤ i.val → 9 / 100 + 46 / 100000 <
      (testReference d i).path overlapRead (named 0 b)) ∧
    (i.val < d.val → (testReference d i).path overlapRead (named 0 b) <
      9 / 100 - 46 / 100000) := by
  rw [show (testReference d i).path overlapRead (named 0 b) =
    (18 / 19) * (nineFlow (nineCue d (testAmplitude i)) 201 0 / 2) from
      test_reference_blank d i 0 (by decide) b]
  by_cases hd : d.val = 0
  · have hd0 : d = 0 := Fin.ext hd
    subst d
    have hh := alone_source_at_201 (amplitude_bounds i)
    constructor
    · intro _
      linarith
    · intro hi
      omega
  · have hdpos : 0 < d.val := Nat.pos_of_ne_zero hd
    have hk : ((d.val : ℝ) - 1) ∈ Icc (0 : ℝ) 2 := by
      fin_cases d <;> norm_num at *
    obtain ⟨P, ⟨hP, hF⟩, _⟩ := equilibrium_pool_exists_unique (amplitude_bounds i) hk
    let k : Fin 3 := ⟨d.val - 1, by omega⟩
    have hcast : (k.val : ℝ) = (d.val : ℝ) - 1 := by
      dsimp [k]
      rw [Nat.cast_sub (by omega : 1 ≤ d.val)]
      norm_num
    have hFk : poolEquation (testAmplitude i) k.val P = 0 := by rwa [hcast]
    have hx := overlap_source_at_201 d hdpos (amplitude_bounds i) hP hF
    constructor
    · intro hdi
      have hp := equilibrium_pass (k := k) (by dsimp [k]; omega) hP hFk
      have hm := retained_pass_margin (x := nineFlow (nineCue d (testAmplitude i)) 201 0)
        (by linarith [(abs_lt.mp hx).1])
      linarith
    · intro hid
      have hp := equilibrium_fail (k := k) (by dsimp [k]; omega) hP hFk
      have hm := retained_fail_margin (x := nineFlow (nineCue d (testAmplitude i)) 201 0)
        (by linarith [(abs_lt.mp hx).2])
      linarith

theorem overlap_competitor_margin (d i : Fin 4) (hd : 0 < d.val) (b : Fin 2) :
    9 / 100 + 46 / 100000 < (testReference d i).path overlapRead
      (named (d.castLE (by decide : 4 ≤ 9)) b) := by
  have hk : ((d.val : ℝ) - 1) ∈ Icc (0 : ℝ) 2 := by fin_cases d <;> norm_num at *
  obtain ⟨P, ⟨hP, hF⟩, _⟩ := equilibrium_pool_exists_unique (amplitude_bounds i) hk
  have hx := overlap_competitor_lower d hd (amplitude_bounds i) hP hF
  have hp0 : 0 < P := by linarith [hP.1]
  have hratio : (11 / 43 : ℝ) ≤ (11 / 10) / P :=
    (le_div_iff₀ hp0).mpr (by linarith [hP.2])
  rw [show (testReference d i).path overlapRead (named (d.castLE (by decide : 4 ≤ 9)) b) =
    (18 / 19) * (nineFlow (nineCue d (testAmplitude i)) 201 (d.castLE (by decide : 4 ≤ 9)) / 2) from
      test_reference_blank d i _ d.isLt b]
  linarith

end
end MindFormal.A695LearningValue
