import MindFormal.Tools.ActivityConvolution
import Mathlib.Analysis.Calculus.Deriv.Inv

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.RedundantPrice
noncomputable section
open Set MeasureTheory

/-- The complete entering activity is retained, also at a clipped target. -/
def held (ν H x c : ℝ) : ℝ := Real.exp (-ν*H)*x+(1-Real.exp (-ν*H))*c

theorem convolution_held {ν : ℝ} (hν : 0 < ν) (H x c : ℝ) :
    expConv ν x (fun _ ↦ c) H=held ν H x c := by
  rw [expConv_eq,intervalIntegral.integral_mul_const]
  have hh := expKernel_integral hν H
  dsimp [held]
  linear_combination c*hh

/-- Clipping is part of the exact formula before a positive-branch simplification. -/
def displayContrast (ν H xA xR zA zR P g V : ℝ) : ℝ :=
  held ν H xA (max (zA/P-g) 0)-held ν H xR (max (zR/P-g) 0)+V

/-- Unequal starts keep their exponentially decayed correction. -/
theorem positive_branch (ν H xA xR zA zR P g V : ℝ)
    (hA : g ≤ zA/P) (hR : g ≤ zR/P) :
    displayContrast ν H xA xR zA zR P g V =
      Real.exp (-ν*H)*(xA-xR)+V-(1-Real.exp (-ν*H))*(zR-zA)/P := by
  unfold displayContrast held
  rw [max_eq_left (sub_nonneg.mpr hA),max_eq_left (sub_nonneg.mpr hR)]
  ring

/-- (3.1), at exactly equal entering activities and positive targets. -/
theorem matched_formula (ν H x zA zR P0 L g V : ℝ)
    (hA : g ≤ zA/(P0+L)) (hR : g ≤ zR/(P0+L)) :
    displayContrast ν H x x zA zR (P0+L) g V =
      V-(1-Real.exp (-ν*H))*(zR-zA)/(P0+L) := by
  rw [positive_branch ν H x x zA zR (P0+L) g V hA hR]
  ring

theorem strict_load_iff (ν H d P0 L V : ℝ) (hp : 0 < P0+L) (hV : 0 < V) :
    0 < V-(1-Real.exp (-ν*H))*d/(P0+L) ↔
      (1-Real.exp (-ν*H))*d/V-P0 < L := by
  rw [sub_pos,div_lt_iff₀ hp]
  constructor
  · intro h
    have hh : (1-Real.exp (-ν*H))*d/V < P0+L :=
      (div_lt_iff₀ hV).mpr (by nlinarith)
    linarith
  · intro h
    have hh := (div_lt_iff₀ hV).mp (show (1-Real.exp (-ν*H))*d/V < P0+L by linarith)
    nlinarith

/-- Positive on the nondegenerate exposure branch, zero at H=0. -/
theorem load_derivative (ν H d P0 L V : ℝ) (hp : P0+L ≠ 0) :
    HasDerivAt (fun l ↦ V-(1-Real.exp (-ν*H))*d/(P0+l))
      ((1-Real.exp (-ν*H))*d/(P0+L)^2) L := by
  convert (hasDerivAt_const L V).sub
    ((hasDerivAt_const L ((1-Real.exp (-ν*H))*d)).div
      ((hasDerivAt_const L P0).add (hasDerivAt_id L)) hp) using 1
  · rfl
  · dsimp; ring

theorem load_derivative_positive {ν H d P0 L : ℝ} (hν : 0 < ν) (hH : 0 < H)
    (hd : 0 < d) (hp : 0 < P0+L) :
    0 < (1-Real.exp (-ν*H))*d/(P0+L)^2 := by
  have he : Real.exp (-ν*H) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  exact div_pos (mul_pos (by linarith) hd) (sq_pos_of_pos hp)

/-- Interchanging the roles negates the full clipped contrast, including the entering term. -/
theorem opposed_roles (ν H xA xR zA zR P g V : ℝ) :
    displayContrast ν H xR xA zR zA P g (-V)=
      -displayContrast ν H xA xR zA zR P g V := by
  unfold displayContrast
  ring

/-- (3.2) uses the actual positive part and the complete entering term. -/
theorem cue_formula (ν H x z P0 L g : ℝ) (hν : 0 < ν) :
    expConv ν x (fun _ ↦ max (z/(P0+L)-g) 0) H=
      Real.exp (-ν*H)*x+(1-Real.exp (-ν*H))*max (z/(P0+L)-g) 0 :=
  convolution_held hν H x _

theorem awareness_transfer {x xb E α : ℝ} (he : |x-xb| ≤ E) :
    (α+E ≤ xb → α ≤ x) ∧ (xb+E < α → x < α) := by
  exact ⟨fun h ↦ by linarith [(abs_le.mp he).1],
    fun h ↦ by linarith [(abs_le.mp he).2]⟩

end
end MindFormal.RedundantPrice
