import MindFormal.Example.ChoicePreparations.CycleRise

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ChoicePreparations.Cycle
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω]
variable (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (m : Fin 3)
variable {z : Ω} (hz : (experiment G hG m).own.data.toPhysicalNoiseData.Good z)
variable (hb : ∀ t ∈ Icc (0:ℝ) (3/10), InBox (((experiment G hG m).supportHistory z).state t))
variable (hn : ∀ t ∈ Icc (0:ℝ) (3/10), ∀ c,
      |((experiment G hG m).supportHistory z).driver t.toNNReal c| < allowance c)
include hz hb hn

theorem loser_decay {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 3/10)
    (hstart : 53/200 ≤ ((experiment G hG m).supportHistory z).targetConv (right m) s) :
    ((experiment G hG m).supportHistory z).targetConv (left m) t =
      Real.exp (-100*(t-s))*((experiment G hG m).supportHistory z).targetConv (left m) s := by
  let D := (experiment G hG m).supportHistory z
  have he := convolution_restart (ν := 100) (x0 := 0) hs hst
    (D.target_integrable (left m) (hs.trans hst))
  have hi : (∫ w in s..t, Real.exp (-100*(t-w))*D.target (left m) w) = 0 := by
    calc
      _ = ∫ _w in s..t, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro w hw
        rw [uIcc_of_le hst] at hw
        have hw0 : D.target (left m) w=0 :=
          (actual_loser_zero G hG m hz hb hn hs hw.1 (hw.2.trans ht) hstart).2
        dsimp only
        rw [hw0,mul_zero]
      _ = 0 := by simp
  rw [hi,mul_zero,add_zero] at he
  simpa only [filter_eq] using he

theorem loser_small {s t : ℝ} (hs : 0 ≤ s) (hst : s+3/100 ≤ t) (ht : t ≤ 3/10)
    (hstart : 53/200 ≤ ((experiment G hG m).supportHistory z).targetConv (right m) s) :
    ((experiment G hG m).supportHistory z).x t (left m) ≤ 1/100 := by
  let D := (experiment G hG m).supportHistory z
  have hst' : s ≤ t := by linarith
  have htH : t ∈ Icc (0:ℝ) (3/10) := ⟨hs.trans hst',ht⟩
  have hsH : s ∈ Icc (0:ℝ) (3/10) := ⟨hs,hst'.trans ht⟩
  have hexp3 : (97/5:ℝ) ≤ Real.exp 3 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤3) 7
    norm_num [Finset.sum_range_succ] at h
    linarith
  have hexp : Real.exp (-100*(t-s)) ≤ 5/97 := by
    have h1 : Real.exp (-100*(t-s)) ≤ Real.exp (-3) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-3) ≤ 5/97 := by
      rw [Real.exp_neg, ← one_div]
      have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<97/5) hexp3
      norm_num at h
      simpa only [one_div] using h
    exact h1.trans h2
  have hA := (invariant G hG m hz hb hn s hsH).1
  have hdecay := loser_decay G hG m hz hb hn hs hst' ht hstart
  have hmul := mul_le_mul_of_nonneg_left hA (Real.exp_pos (-100*(t-s))).le
  have he := D.activity_near_targetConv (left m) (ϖ := 3/10000000) (t1 := 3/10)
    (fun r hr ↦ (hn r hr (.inr (.inl (left m)))).le) t htH
  change D.targetConv (left m) t = _ at hdecay
  have hx := (abs_le.mp he).2
  change D.x t (left m)-D.targetConv (left m) t ≤ _ at hx
  change D.x t (left m) ≤ _
  nlinarith

theorem late_target {s t : ℝ} (hs : 0 ≤ s) (hst : s+3/100 ≤ t) (ht : t ≤ 3/10)
    (hstart : 53/200 ≤ ((experiment G hG m).supportHistory z).targetConv (right m) s) :
    19/50 ≤ ((experiment G hG m).supportHistory z).target (right m) t := by
  let D := (experiment G hG m).supportHistory z
  have hst' : s ≤ t := by linarith
  have htH : t ∈ Icc (0:ℝ) (3/10) := ⟨hs.trans hst',ht⟩
  have hload := loads (hb t htH) m (D.pulse t) (D.pulse_mem t)
    (fun i hi ↦ inactive_activity G hG m hz hb hn htH i hi)
    (a := D.x t (left m)) (b := D.x t (right m))
    (by change |D.x t (left m)-D.x t (left m)| ≤ activityError; norm_num [activityError])
    (by change |D.x t (right m)-D.x t (right m)| ≤ activityError; norm_num [activityError])
  have hJ : D.J t = assembledInputs mind.drift (input m) (D.pulse t) (D.state t) := by
    change assembledInputs mind.drift (D.input t) (D.pulse t) (D.state t) = _
    rw [run_input G hG m hz]
  have hlo : lowerB (D.x t (left m)) (D.x t (right m)) ≤ D.J t (right m) := by
    rw [hJ]
    exact hload.2.2.1
  have hJA : D.J t (left m)=0 :=
    (actual_loser_zero G hG m hz hb hn hs hst' ht hstart).1
  have h := late_winner (loser_small G hG m hz hb hn hs hst ht hstart)
    ((hb t htH).1 (right m)).2 hlo
    ⟨rest_nonneg m (D.J t) (fun i ↦ load_nonnegative G hG m z i t),
      rest_bound G hG m hz hb hn htH⟩
  rw [target_formula]
  change 19/50 ≤ max (D.J t (right m)/(1+D.J t (left m)+D.J t (right m)+rest m (D.J t))-1/10) 0
  simpa only [hJA,add_zero] using h

/-- By .04 after the derived .265 passage, the winner's actual activity
exceeds .3224994. Moving values still have their separate .003 read bill. -/
theorem winner_activity {s : ℝ} (hs : s ∈ Icc (0:ℝ) (1/4))
    (hstart : 53/200 ≤ ((experiment G hG m).supportHistory z).targetConv (right m) s) :
    129/400-activityError ≤ ((experiment G hG m).supportHistory z).x (s+1/25) (right m) := by
  let D := (experiment G hG m).supportHistory z
  let a : ℝ := s+3/100
  let t : ℝ := s+1/25
  have ha : 0 ≤ a := by dsimp [a]; linarith [hs.1]
  have hat : a ≤ t := by dsimp [a,t]; linarith
  have ht : t ≤ 3/10 := by dsimp [t]; linarith [hs.2]
  have hba : 53/200 ≤ D.targetConv (right m) a :=
    stays_above G hG m hz hb hn hs.1 (by dsimp [a]; linarith) (hat.trans ht) hstart
  have hconv := convolution_lower (ν := 100) (x0 := 0) (c := 19/50)
    (by norm_num) ha hat (D.target_integrable (right m) (ha.trans hat))
    (fun w hw ↦ late_target G hG m hz hb hn hs.1 hw.1 (hw.2.trans ht) hstart)
  have hfil := filter_eq G hG m z (right m)
  change D.targetConv (right m) = _ at hfil
  rw [← hfil] at hconv
  have hdt : -100*(t-a)= -1 := by dsimp [t,a]; ring
  rw [hdt] at hconv
  have he : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (1:ℝ)])
  have hm := mul_nonneg (sub_nonneg.mpr hba) (Real.exp_pos (-1)).le
  have hfilter : 129/400 ≤ D.targetConv (right m) t := by nlinarith
  have hx := D.activity_near_targetConv (right m) (ϖ := 3/10000000) (t1 := 3/10)
    (fun r hr ↦ (hn r hr (.inr (.inl (right m)))).le) t ⟨ha.trans hat,ht⟩
  have hl := (abs_le.mp hx).1
  change 129/400-activityError ≤ mindActivity (D.state t) (right m)
  norm_num [activityError] at *
  linarith

end
end MindFormal.ChoicePreparations.Cycle
