import MindFormal.Tools.A630TwoRaces.Calculus
import MindFormal.Tools.ActivityConvolution
set_option linter.style.header false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory

def pulseWeight (ν z ρ : ℝ) : ℝ :=
  if 0 < z then (1 - Real.exp (-ν * min z ρ)) * Real.exp (-ν * max (z-ρ) 0) else 0

theorem pulseWeight_eq {ν z ρ : ℝ} (hz : 0 ≤ z) (hρ : 0 ≤ ρ) :
    pulseWeight ν z ρ = Real.exp (-ν * (z-min z ρ)) - Real.exp (-ν*z) := by
  have hm : max (z-ρ) 0 = z-min z ρ := by
    rcases le_total z ρ with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
  by_cases hp : 0 < z
  · rw [pulseWeight, ite_eq_left hp, hm, sub_mul, one_mul, ← Real.exp_add]
    congr 1
    congr 1
    ring
  · have h0 : z = 0 := le_antisymm (le_of_not_gt hp) hz
    subst z
    simp [pulseWeight, hρ]

theorem pulseWeight_nonnegative {ν z ρ : ℝ} (hν : 0 ≤ ν) (hρ : 0 ≤ ρ) :
    0 ≤ pulseWeight ν z ρ := by
  by_cases hz : 0 < z
  · rw [pulseWeight, ite_eq_left hz]
    have hn : -ν * min z ρ ≤ 0 := by nlinarith [mul_nonneg hν (le_min hz.le hρ)]
    exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr hn)) (Real.exp_pos _).le
  · simp [pulseWeight, hz]

theorem pulseWeight_positive {ν z ρ : ℝ} (hν : 0 < ν) (hz : 0 < z) (hρ : 0 < ρ) :
    0 < pulseWeight ν z ρ := by
  rw [pulseWeight, ite_eq_left hz]
  have hn : -ν * min z ρ < 0 := by nlinarith [mul_pos hν (lt_min hz hρ)]
  exact mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr hn)) (Real.exp_pos _)

theorem pulseWeight_mono {ν z ρ ρ' : ℝ} (hν : 0 ≤ ν) (hρ : 0 ≤ ρ) (h : ρ ≤ ρ') :
    pulseWeight ν z ρ ≤ pulseWeight ν z ρ' := by
  by_cases hz : 0 ≤ z
  · rw [pulseWeight_eq hz hρ, pulseWeight_eq hz (hρ.trans h)]
    apply sub_le_sub_right
    apply Real.exp_le_exp.mpr
    have hm := min_le_min_left z h
    nlinarith
  · have hn : ¬ 0 < z := fun hz' ↦ hz hz'.le
    simp [pulseWeight, hn]

theorem pulseWeight_derivative {ν z ρ : ℝ} (hz : 0 < z) (hρz : ρ < z) :
    HasDerivAt (fun r ↦ pulseWeight ν z r) (ν * Real.exp (-ν*(z-ρ))) ρ := by
  have he : (fun r ↦ pulseWeight ν z r) =ᶠ[nhds ρ]
      (fun r ↦ Real.exp (-ν*(z-r)) - Real.exp (-ν*z)) := by
    filter_upwards [eventually_lt_nhds hρz] with r hr
    rw [pulseWeight, ite_eq_left hz, min_eq_right hr.le,
      max_eq_left (sub_nonneg.mpr hr.le), sub_mul, one_mul, ← Real.exp_add]
    congr 1
    congr 1
    ring
  have hd := ((((hasDerivAt_id ρ).const_sub z).const_mul (-ν)).exp).sub_const
    (Real.exp (-ν*z))
  apply (hd.congr_of_eventuallyEq he).congr_deriv
  dsimp
  ring

theorem rectangular_contribution {ν F ρ t : ℝ} (hν : 0 < ν) (hρ : 0 ≤ ρ)
    (ht : F ≤ t) (d : ℝ) :
    ν * (∫ s in F..min t (F+ρ), Real.exp (-ν*(t-s)) * d) =
      d * pulseWeight ν (t-F) ρ := by
  have hd (s : ℝ) : HasDerivAt (fun s ↦ Real.exp (-ν*(t-s)) / ν)
      (Real.exp (-ν*(t-s))) s := by
    have h := (((hasDerivAt_id s).const_sub t).const_mul (-ν)).exp.div_const ν
    convert h using 1 <;> simp [hν.ne']
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    ((by fun_prop : Continuous (fun s : ℝ ↦ Real.exp (-ν*(t-s)))).intervalIntegrable
      F (min t (F+ρ)))
  rw [intervalIntegral.integral_mul_const, hi, pulseWeight_eq (sub_nonneg.mpr ht) hρ]
  have hm : min t (F+ρ) = F + min (t-F) ρ := by
    rcases le_total (t-F) ρ with h | h
    · rw [min_eq_left h, min_eq_left (by linarith : t ≤ F+ρ)]; ring
    · rw [min_eq_right h, min_eq_right (by linarith : F+ρ ≤ t)]
  rw [hm]
  have he : t - (F + min (t-F) ρ) = t-F-min (t-F) ρ := by ring
  rw [he]
  field_simp

end
end MindFormal.A630TwoRaces
