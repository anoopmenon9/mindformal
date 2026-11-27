import MindFormal.Example.ResponsiveSearch.Certificate
import MindFormal.Example.ResponsiveSearch.Targets
import MindFormal.Tools.StepConvolution
import Mathlib.Analysis.Complex.ExponentialBounds

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! Source path margins from the actual-target convolution, with activity
reflection retained. The certificate premises here are discharged by finite_event. -/
namespace MindFormal.ResponsiveSearch
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

/-- A rational exponential enclosure used by the printed half-horizon margin. -/
theorem exp_neg_half_lt : Real.exp (-(1/2:ℝ)) < 61/100 := by
  have hp := Real.exp_pos (-(1/2:ℝ))
  have he := Real.exp_one_gt_d9
  have hid : Real.exp (-(1/2:ℝ))^2 * Real.exp 1 = 1 := by
    rw [pow_two,← Real.exp_add,← Real.exp_add]
    norm_num
  by_contra h
  have hl : 61/100 ≤ Real.exp (-(1/2:ℝ)) := not_lt.mp h
  have hs : (61/100:ℝ)^2 ≤ Real.exp (-(1/2:ℝ))^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hs (Real.exp_pos 1).le]

/-- A lower enclosure sufficient for the persistent output margin. -/
theorem exp_neg_one_gt : 367/1000 < Real.exp (-1:ℝ) := by
  have hid : Real.exp (-1:ℝ)*Real.exp 1 = 1 := by
    rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_one_lt_d9,Real.exp_pos (-1:ℝ)]

variable (R : PhysicalGlobalData 3 2 Unit Unit) (χ : ℝ) (a : ℚ) (xj : ℝ)
  (hdata : R.data = (mind χ a).drift) (hstart : R.state 0 = (start xj).val)
  (hb : ∀ t ∈ Icc (0 : ℝ) 1,
    InCorridorBox (start xj).val 1 1 (9/1000) (4/5) (R.state t))
  (hn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, |R.driver t.toNNReal c| ≤ 1/1000)
  (hu : ∀ t ∈ Icc (0 : ℝ) 1, R.input t ∈ inputRange)

include hdata hstart hb hn hu in
/-- Full III yields the refined .223 bound, for both unequal learning rates. -/
theorem values_refined (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (i : Fin 3) (b : Fin 2) :
    |mindValue (R.state t) i b ()| ≤ 223/1000 := by
  have hc := R.coord_bound (.inr (.inr (.inl (i,b,())))) rfl ht.1
    (K := 22/1000) (by
      intro s hs
      have hs1 : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2.le.trans ht.2⟩
      obtain ⟨hx,hr,hW,hv⟩ := box_coefficients xj _ (hb s hs1)
      rw [hdata]
      exact (writer_bounds χ a _ hx hr hW hv _ _ (hu s hs1) (R.pulse_mem s)).2 i b)
  have hn' := hn t ht (.inr (.inr (.inl (i,b,()))))
  have hmove : |mindValue (R.state t) i b ()-mindValue (start xj).val i b ()| ≤ 23/1000 := by
    rw [hstart] at hc
    change |mindValue (R.state t) i b ()-mindValue (start xj).val i b ()| ≤ _ at hc
    linarith [ht.2]
  have hs : |mindValue (start xj).val i b ()| ≤ 1/5 := by
    fin_cases b <;> norm_num [start,mindValue]
  calc
    _ ≤ |mindValue (R.state t) i b ()-mindValue (start xj).val i b ()|+
        |mindValue (start xj).val i b ()| := by
          have hh := abs_add_le
            (mindValue (R.state t) i b ()-mindValue (start xj).val i b ())
            (mindValue (start xj).val i b ())
          simpa only [sub_add_cancel] using hh
    _ ≤ 223/1000 := by linarith

include hdata hstart hn in
/-- No lower target assumption is needed for the persistent output's activity. -/
theorem activity_lower (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (i : Fin 3) :
    mindActivity (start xj).val i*Real.exp (-t)-2/1000 ≤ mindActivity (R.state t) i := by
  have hc := R.activity_near_targetConv i (fun s hs ↦ hn s hs _) t ht
  have hlow : mindActivity (start xj).val i*Real.exp (-t) ≤ R.targetConv i t := by
    unfold PhysicalGlobalData.targetConv
    rw [hdata,hstart]
    have hrate : (mind χ a).drift.activity.ν = 1 := by
      norm_num [mind,EquationInstance.drift,RationalMind.toInstance,data]
    rw [hrate,expConv_eq]
    have hi : 0 ≤ ∫ w in (0:ℝ)..t, Real.exp (-1*(t-w))*R.target i w :=
      intervalIntegral.integral_nonneg ht.1 fun w _ ↦
        mul_nonneg (Real.exp_pos _).le (R.target_bounds i w).1
    simp only [neg_mul,one_mul] at hi ⊢
    nlinarith
  linarith [(abs_le.mp hc).1]

include hstart hn in
/-- A below-bar target throughout a prefix excludes awareness there. -/
theorem no_hit_prefix (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (hT : ∀ s ∈ Icc (0 : ℝ) t, R.target 0 s ≤ 1/100) :
    mindActivity (R.state t) 0 ≤ 24/1000 := by
  have hc := R.activity_near_targetConv 0 (fun s hs ↦ hn s hs _) t ht
  have hx : mindActivity (R.state 0) 0 = 1/50 := by
    rw [hstart]; norm_num [start,mindActivity]
  have hm := (expConv_bounds (ν := R.data.activity.ν) (x₀ := mindActivity (R.state 0) 0)
    R.data.activity.ν_pos ht.1 ((R.realPath 0).property.1 0) (R.target_integrable 0 ht.1)
    (fun s _ ↦ (R.target_bounds 0 s).1) hT).2
  change R.targetConv 0 t ≤ _ at hm
  rw [hx] at hm
  norm_num at hm
  linarith [(abs_le.mp hc).2]

include hdata hn in
/-- A useful return by one half leaves a strict time-one awareness clearance. -/
theorem useful_hit (hT : ∀ s ∈ Icc (1/2:ℝ) 1, 58/100 ≤ R.target 0 s) :
    22/100 < mindActivity (R.state 1) 0 := by
  have hc := R.activity_near_targetConv 0 (fun s hs ↦ hn s hs _) 1 ⟨by norm_num,le_rfl⟩
  have hν : R.data.activity.ν = 1 := by
    rw [hdata]
    norm_num [mind,EquationInstance.drift,RationalMind.toInstance,data]
  have hh := expConv_mono (ν := 1) (x₀ := 0) (x₀' := mindActivity (R.state 0) 0)
    (t := 1) (T := Page.stepJump (1/2) (58/100)) (T' := R.target 0)
    (by norm_num) (by norm_num) ((R.realPath 0).property.1 0)
    (Page.stepJump_integrable _ _ _ _) (R.target_integrable 0 (by norm_num)) (by
      intro s hs
      dsimp only [Page.stepJump]
      split_ifs with hh
      · exact hT s ⟨hh.le,hs.2⟩
      · exact (R.target_bounds 0 s).1)
  rw [Page.expConv_stepJump (by norm_num) (by norm_num) (by norm_num)] at hh
  norm_num only [show (1/2:ℝ)<1 by norm_num,ite_true,show -(1:ℝ)*(1-1/2) = -(1/2) by norm_num] at hh
  have hconv : expConv 1 (mindActivity (R.state 0) 0) (R.target 0) 1 = R.targetConv 0 1 := by
    simp [PhysicalGlobalData.targetConv,hν]
  rw [hconv] at hh
  linarith [exp_neg_half_lt,(abs_le.mp hc).1]

end
end MindFormal.ResponsiveSearch
