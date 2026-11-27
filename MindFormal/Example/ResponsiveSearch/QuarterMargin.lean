import MindFormal.Example.ResponsiveSearch.LossGain

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! The printed tenth-unit time-one clearance for the quarter-time return. -/
namespace MindFormal.ResponsiveSearch
noncomputable section
open Set MeasureTheory

/-- A sufficiently tight rational enclosure follows from the two existing
exponential certificates, without numerical evaluation of the solution. -/
theorem exp_neg_three_quarters_lt : Real.exp (-(3/4:ℝ)) < 4752/10000 := by
  have he : Real.exp (-(3/4:ℝ)) = Real.exp (-(1/2:ℝ))*Real.exp (-(1/4:ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  have hh := mul_lt_mul exp_neg_half_lt exp_quarter_bounds.2.le
    (Real.exp_pos (-(1/4:ℝ))) (by norm_num : (0:ℝ) ≤ 61/100)
  linarith

variable (R : PhysicalGlobalData 3 2 Unit Unit) (χ : ℝ) (a : ℚ)
  (hdata : R.data = (mind χ a).drift)
  (hn : ∀ t ∈ Icc (0:ℝ) 1, ∀ c, |R.driver t.toNNReal c| ≤ 1/1000)

include hdata hn in
/-- The source's specified response at one quarter has clearance above .30. -/
theorem quarter_hit (hT : ∀ s ∈ Icc (1/4:ℝ) 1, 58/100 ≤ R.target 0 s) :
    30/100 < mindActivity (R.state 1) 0 := by
  have hc := R.activity_near_targetConv 0 (fun s hs ↦ hn s hs _) 1 ⟨by norm_num,le_rfl⟩
  have hν : R.data.activity.ν = 1 := by
    rw [hdata]
    norm_num [mind,EquationInstance.drift,RationalMind.toInstance,data]
  have hh := expConv_mono (ν := 1) (x₀ := 0) (x₀' := mindActivity (R.state 0) 0)
    (t := 1) (T := Page.stepJump (1/4) (58/100)) (T' := R.target 0)
    (by norm_num) (by norm_num) ((R.realPath 0).property.1 0)
    (Page.stepJump_integrable _ _ _ _) (R.target_integrable 0 (by norm_num)) (by
      intro s hs
      dsimp only [Page.stepJump]
      split_ifs with hh
      · exact hT s ⟨hh.le,hs.2⟩
      · exact (R.target_bounds 0 s).1)
  rw [Page.expConv_stepJump (by norm_num) (by norm_num) (by norm_num)] at hh
  norm_num only [show (1/4:ℝ)<1 by norm_num,ite_true,show -(1:ℝ)*(1-1/4) = -(3/4) by norm_num] at hh
  have hconv : expConv 1 (mindActivity (R.state 0) 0) (R.target 0) 1 = R.targetConv 0 1 := by
    simp [PhysicalGlobalData.targetConv,hν]
  rw [hconv] at hh
  linarith [exp_neg_three_quarters_lt,(abs_le.mp hc).1]

include hdata hn in
/-- The full-pool source coefficient bound supplies the preceding margin. -/
theorem quarter_hit_of_input (xj : ℝ)
    (hb : ∀ t ∈ Icc (0:ℝ) 1,
      InCorridorBox (start xj).val 1 1 (9/1000) (4/5) (R.state t))
    (hu : ∀ t ∈ Icc (0:ℝ) 1, R.input t ∈ inputRange)
    (hu4 : ∀ t ∈ Icc (1/4:ℝ) 1, R.input t 0 = 4) :
    30/100 < mindActivity (R.state 1) 0 := by
  apply quarter_hit R χ a hdata hn
  intro t ht
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.1],ht.2⟩
  obtain ⟨hx,hr,hW,_⟩ := box_coefficients xj _ (hb t ht')
  have hh := useful_target χ a _ hx hr hW _ _ (hu t ht') (R.pulse_mem t) 0 (hu4 t ht)
  have he : R.target 0 t = normalizedTarget 1 (1/20)
      (assembledInputs (mind χ a).drift (R.input t) (R.pulse t) (R.state t)) 0 := by
    simp only [PhysicalGlobalData.target,hdata,mind,EquationInstance.drift,
      RationalMind.toInstance,data,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat]
  rw [he]
  linarith

end
end MindFormal.ResponsiveSearch
