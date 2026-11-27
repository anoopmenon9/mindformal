import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
open Set

/-- Elementary bounds on the two curves in (15), with enough room to
keep the native activity away from its reflecting floor. -/
theorem one_reference_bounds {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    1 / 15 < 3 / 5 * Real.exp (-t) ∧
    3 / 5 * Real.exp (-t) ≤ 3 / 5 ∧
    0 ≤ 3 / 5 * (1 + t) * Real.exp (-t) ∧
    3 / 5 * (1 + t) * Real.exp (-t) ≤ 3 / 5 ∧
    3 / 5 * Real.exp (-t) - 2 * (3 / 5 * (1 + t) * Real.exp (-t)) < -1 / 15 := by
  have hp := Real.exp_pos (-t)
  have he : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he2 : Real.exp 2 < 9 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  have het : Real.exp t < 9 := (Real.exp_le_exp.mpr ht.2).trans_lt he2
  have hel : 1 / 15 < 3 / 5 * Real.exp (-t) := by
    nlinarith [mul_lt_mul_of_pos_right het hp]
  have heu : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
  have hru : (1 + t) * Real.exp (-t) ≤ 1 := by
    have ha := Real.add_one_le_exp t
    nlinarith [mul_le_mul_of_nonneg_right ha hp.le]
  have htp : 0 ≤ 1 + t := by linarith [ht.1]
  refine ⟨hel, by nlinarith, by positivity, by nlinarith, ?_⟩
  nlinarith [mul_nonneg ht.1 hp.le]

/-- The zero-target bootstrap's sharp errors imply stable III damping;
this estimate is pathwise and does not condition on the random coefficient. -/
theorem one_damping_bounds {t x r : ℝ} (ht : t ∈ Icc (0 : ℝ) 2)
    (hx : |x - 3 / 5 * Real.exp (-t)| ≤ 1 / 500)
    (hr : |r - 3 / 5 * (1 + t) * Real.exp (-t)| ≤ 1 / 500) :
    0 < x ∧ 0 < r ∧ x ≤ 301 / 500 ∧ r ≤ 301 / 500 ∧
      0 ≤ -(r * (x - 2 * r)) ∧ -(r * (x - 2 * r)) ≤ 11 / 10 := by
  have hb := one_reference_bounds ht
  have hx' := abs_le.mp hx
  have hr' := abs_le.mp hr
  have hp : 0 < x := by linarith [hb.1]
  have hxU : x ≤ 301 / 500 := by linarith [hb.2.1]
  have hrU : r ≤ 301 / 500 := by linarith [hb.2.2.2.1]
  have hx2r : x - 2 * r < 0 := by linarith [hb.2.2.2.2]
  have hrP : 0 < r := by linarith
  refine ⟨hp, hrP, hxU, hrU, ?_, ?_⟩
  · nlinarith
  · nlinarith [mul_nonneg hrP.le hp.le, sq_nonneg (r - 301 / 500)]

/-- The minimum of the reference trace before the end of the pulse is
its endpoint 6/(5e), as used in the relation mark's lower bound. -/
theorem one_reference_trace_lower {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    6 / (5 * Real.exp 1) ≤ 3 / 5 * (1 + s) * Real.exp (-s) := by
  let f : ℝ → ℝ := fun t ↦ 3 / 5 * (1 + t) * Real.exp (-t)
  have hd (t : ℝ) : HasDerivAt f (-(3 / 5) * t * Real.exp (-t)) t := by
    convert ((((hasDerivAt_id t).const_add 1).const_mul (3 / 5)).mul
      (hasDerivAt_id t).neg.exp) using 1
    · ext u
      dsimp [f]
    · dsimp
      ring
  have hm : AntitoneOn f (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0) (by fun_prop)
    · intro t _; exact (hd t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd t).deriv]
      rw [interior_Ici] at ht
      have ht0 : 0 ≤ t := ht.le
      have hp := Real.exp_pos (-t)
      nlinarith
  have hh := hm hs.1 (by norm_num : (1 : ℝ) ∈ Ici 0) hs.2
  change 3 / 5 * (1 + 1) * Real.exp (-1) ≤ _ at hh
  rw [Real.exp_neg] at hh
  convert hh using 1
  ring

end MindFormal.CompanionNoisePilot
