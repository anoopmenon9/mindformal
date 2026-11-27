import MindFormal.Chapters.Ch17.NumericalCode
import MindFormal.Chapters.Ch08.ValueWriter
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.NumericalCode
noncomputable section
open Set MeasureTheory

/-- A fixed-length rectangular display gives exactly G8's curvature. -/
theorem display_integral {ν H h cue d : ℝ} (hν : 0 < ν) (hh : 0 < h)
    (hd : 0 ≤ d) (hwindow : d+h ≤ H) (b : ℝ → ℝ)
    (display : ∀ t ∈ Ioc 0 H, b t = (Ioc d (d+h)).indicator (fun _ ↦ cue) t) :
    ν*(∫ t in (0 : ℝ)..H, Real.exp (-ν*(H-t))*b t) = delayedCurvature ν H h cue d := by
  rw [integral_rectangular (by fun_prop) hd hh.le hwindow display]
  have hint : (∫ t in d..d+h, Real.exp (-ν*(H-t))) =
      (Real.exp (-ν*(H-(d+h)))-Real.exp (-ν*(H-d)))/ν := by
    have hder (t : ℝ) : HasDerivAt (fun t ↦ Real.exp (-ν*(H-t))/ν)
        (Real.exp (-ν*(H-t))) t := by
      have ht := (((hasDerivAt_id t).const_sub H).const_mul (-ν)).exp.div_const ν
      convert ht using 1
      · rfl
      · dsimp only [id_eq]
        field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hder t)
      ((by fun_prop : Continuous (fun t : ℝ ↦ Real.exp (-ν*(H-t)))).intervalIntegrable _ _)]
    ring
  rw [hint]
  have hex : Real.exp (-ν*(H-d)) =
      Real.exp (-ν*(H-d-h))*Real.exp (-ν*h) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hex]
  unfold delayedCurvature
  have heq : H-(d+h) = H-d-h := by ring
  rw [heq]
  field_simp

/-- Later equal-length displays have strictly more retained curvature and a
larger adjustment weight, with opportunity and entering curvature fixed. -/
theorem later_weight {ν H h cue q₀ d₀ d₁ : ℝ}
    (hν : 0 < ν) (hh : 0 < h) (hc : 0 < cue) (h₀ : 0 < q₀) (hd : d₀ < d₁) :
    delayedCurvature ν H h cue d₀ < delayedCurvature ν H h cue d₁ ∧
    weight q₀ (delayedCurvature ν H h cue d₀) <
      weight q₀ (delayedCurvature ν H h cue d₁) := by
  have hf : 0 < 1-Real.exp (-ν*h) := by
    have h := Real.exp_lt_one_iff.mpr (by nlinarith : -ν*h < 0)
    linarith
  have hq (d) : 0 < delayedCurvature ν H h cue d := by
    unfold delayedCurvature
    positivity
  have he := Real.exp_lt_exp.mpr (by nlinarith : -ν*(H-d₀-h) < -ν*(H-d₁-h))
  have hcurv : delayedCurvature ν H h cue d₀ < delayedCurvature ν H h cue d₁ :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left he hc) hf
  refine ⟨hcurv,?_⟩
  unfold weight
  apply (div_lt_div_iff₀ (add_pos h₀ (hq d₀)) (add_pos h₀ (hq d₁))).mpr
  nlinarith

/-- Disjoint G7 intervals suffice for a strict finite contrast of selected
coordinates. Either target direction is covered by reversing this inequality. -/
theorem separated_responses {early late c₀ c₁ r₀ r₁ : ℝ}
    (h₀ : |early-c₀| ≤ r₀) (h₁ : |late-c₁| ≤ r₁)
    (separated : c₀+r₀ < c₁-r₁) : early < late := by
  have hu := (abs_le.mp h₀).2
  have hl := (abs_le.mp h₁).1
  linarith

end
end MindFormal.NumericalCode
