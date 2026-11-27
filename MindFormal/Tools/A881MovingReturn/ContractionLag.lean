import MindFormal.Tools.ActivityConvolution
import Mathlib.Analysis.SpecialFunctions.Exp
set_option linter.style.header false

/-! Exact fading-force convolution. Both rates are arbitrary positive reals;
the resonance is evaluated before any division by their difference. -/
namespace MindFormal.A881MovingReturn
noncomputable section
open Set MeasureTheory

def fadingKernel (a δ t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.exp (-a * (t - s)) * Real.exp (-δ * s)

def lag (a δ d C t : ℝ) : ℝ :=
  d * Real.exp (-a * t) + C * fadingKernel a δ t

theorem fadingKernel_resonant (a t : ℝ) :
    fadingKernel a a t = t * Real.exp (-a * t) := by
  unfold fadingKernel
  have he (s : ℝ) : Real.exp (-a * (t - s)) * Real.exp (-a * s) =
      Real.exp (-a * t) := by rw [← Real.exp_add]; congr 1; ring
  simp_rw [he]
  simp

theorem fadingKernel_nonresonant {a δ : ℝ} (h : a ≠ δ) (t : ℝ) :
    fadingKernel a δ t = (Real.exp (-δ * t) - Real.exp (-a * t)) / (a - δ) := by
  have hn : a - δ ≠ 0 := sub_ne_zero.mpr h
  have hd (s : ℝ) : HasDerivAt
      (fun s => Real.exp (-a * t) * (Real.exp ((a - δ) * s) / (a - δ)))
      (Real.exp (-a * (t - s)) * Real.exp (-δ * s)) s := by
    have hd₀ := ((((hasDerivAt_id s).const_mul (a - δ)).exp.div_const (a - δ)).const_mul
      (Real.exp (-a * t)))
    dsimp only [id_eq] at hd₀
    apply hd₀.congr_deriv
    rw [show -a * (t - s) = -a * t + a * s by ring, Real.exp_add]
    rw [mul_assoc, ← Real.exp_add]
    field_simp
    congr 1
    ring
  rw [fadingKernel, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hd s) ((by fun_prop : Continuous
      (fun s => Real.exp (-a * (t - s)) * Real.exp (-δ * s))).intervalIntegrable _ _)]
  simp only [mul_zero, Real.exp_zero]
  have he : Real.exp (-a * t) * Real.exp ((a - δ) * t) = Real.exp (-δ * t) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    _ = (Real.exp (-a * t) * Real.exp ((a - δ) * t) - Real.exp (-a * t)) /
        (a - δ) := by ring
    _ = _ := by rw [he]

theorem lag_resonant (a d C t : ℝ) :
    lag a a d C t = d * Real.exp (-a * t) + C * t * Real.exp (-a * t) := by
  rw [lag, fadingKernel_resonant]; ring

theorem lag_nonresonant {a δ : ℝ} (h : a ≠ δ) (d C t : ℝ) :
    lag a δ d C t = d * Real.exp (-a * t) +
      C * ((Real.exp (-δ * t) - Real.exp (-a * t)) / (a - δ)) := by
  rw [lag, fadingKernel_nonresonant h]

theorem fadingKernel_nonnegative {a δ t : ℝ} (ht : 0 ≤ t) :
    0 ≤ fadingKernel a δ t :=
  intervalIntegral.integral_nonneg ht (fun s _ => by positivity)

theorem fadingKernel_le_min {a δ t : ℝ} (ht : 0 ≤ t) :
    fadingKernel a δ t ≤ t * Real.exp (-min a δ * t) := by
  calc
    _ ≤ ∫ _s in (0 : ℝ)..t, Real.exp (-min a δ * t) := by
      apply intervalIntegral.integral_mono_on ht
        ((by fun_prop : Continuous (fun s : ℝ =>
          Real.exp (-a * (t - s)) * Real.exp (-δ * s))).intervalIntegrable _ _)
        intervalIntegrable_const
      intro s hs
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h₁ := mul_le_mul_of_nonneg_right (min_le_left a δ)
        (sub_nonneg.mpr hs.2)
      have h₂ := mul_le_mul_of_nonneg_right (min_le_right a δ) hs.1
      linarith
    _ = _ := by simp

theorem fadingKernel_le_half_rate {a δ t : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (ht : 0 ≤ t) :
    fadingKernel a δ t ≤ (2 / (Real.exp 1 * min a δ)) *
      Real.exp (-min a δ * t / 2) := by
  have hm : 0 < min a δ := lt_min ha hδ
  have hb := Real.mul_exp_neg_le_exp_neg_one (min a δ * t / 2)
  rw [show -(min a δ * t / 2) = -min a δ * t / 2 by ring] at hb
  have hi : Real.exp (-1) = (Real.exp 1)⁻¹ := by rw [Real.exp_neg]
  rw [hi] at hb
  have he : Real.exp (-min a δ * t) =
      Real.exp (-min a δ * t / 2) * Real.exp (-min a δ * t / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  apply (fadingKernel_le_min ht).trans
  rw [he]
  have hb' : t * Real.exp (-min a δ * t / 2) ≤ 2 / (Real.exp 1 * min a δ) := by
    apply (le_div_iff₀ (mul_pos (Real.exp_pos _) hm)).mpr
    have hp := mul_le_mul_of_nonneg_right hb (Real.exp_pos 1).le
    rw [inv_mul_cancel₀ (Real.exp_ne_zero 1)] at hp
    nlinarith
  nlinarith [Real.exp_pos (-min a δ * t / 2)]

theorem lag_le_half_rate {a δ d C t : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hd : 0 ≤ d) (hC : 0 ≤ C) (ht : 0 ≤ t) :
    lag a δ d C t ≤ (d + 2 * C / (Real.exp 1 * min a δ)) *
      Real.exp (-min a δ * t / 2) := by
  have hb := fadingKernel_le_half_rate ha hδ ht
  have he : Real.exp (-a * t) ≤ Real.exp (-min a δ * t / 2) := by
    apply Real.exp_le_exp.mpr
    have hmin := min_le_left a δ
    have hm : 0 < min a δ := lt_min ha hδ
    nlinarith
  have h₁ := mul_le_mul_of_nonneg_left he hd
  have h₂ := mul_le_mul_of_nonneg_left hb hC
  dsimp [lag]
  calc
    _ ≤ d * Real.exp (-min a δ * t / 2) +
        C * ((2 / (Real.exp 1 * min a δ)) * Real.exp (-min a δ * t / 2)) :=
      add_le_add h₁ h₂
    _ = _ := by ring

/-- The log is truncated at zero. A zero prefactor needs no logarithm. -/
def clearanceHorizon (rate amplitude ε : ℝ) : ℝ :=
  (2 / rate) * max 0 (Real.log (amplitude / ε))

theorem clearanceHorizon_nonnegative {rate amplitude ε : ℝ} (hr : 0 < rate) :
    0 ≤ clearanceHorizon rate amplitude ε := by
  unfold clearanceHorizon
  positivity

theorem exp_clearance {rate amplitude ε H : ℝ} (hr : 0 < rate)
    (hA : 0 ≤ amplitude) (hε : 0 < ε) (_hH : 0 ≤ H)
    (h : clearanceHorizon rate amplitude ε ≤ H) :
    amplitude * Real.exp (-rate * H / 2) ≤ ε := by
  by_cases hzero : amplitude = 0
  · simp [hzero, hε.le]
  have hpos : 0 < amplitude := lt_of_le_of_ne hA (Ne.symm hzero)
  have hlog : Real.log (amplitude / ε) ≤ rate * H / 2 := by
    have hm := le_max_right 0 (Real.log (amplitude / ε))
    have hh : max 0 (Real.log (amplitude / ε)) ≤ rate * H / 2 := by
      dsimp [clearanceHorizon] at h
      have hx := mul_le_mul_of_nonneg_left h hr.le
      field_simp at hx
      linarith
    exact hm.trans hh
  have hex := Real.exp_le_exp.mpr (neg_le_neg hlog)
  rw [Real.exp_neg (Real.log (amplitude / ε)),
    Real.exp_log (div_pos hpos hε)] at hex
  have hprod := mul_le_mul_of_nonneg_left hex hA
  have heq : amplitude * (amplitude / ε)⁻¹ = ε := by field_simp
  rw [show -rate * H / 2 = -(rate * H / 2) by ring]
  exact hprod.trans_eq heq

theorem lag_clearance {a δ d C ε H : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hd : 0 ≤ d) (hC : 0 ≤ C) (hε : 0 < ε) (hH : 0 ≤ H)
    (hh : clearanceHorizon (min a δ) (d + 2 * C / (Real.exp 1 * min a δ)) ε ≤ H) :
    lag a δ d C H ≤ ε := by
  apply (lag_le_half_rate ha hδ hd hC hH).trans
  exact exp_clearance (lt_min ha hδ) (by positivity) hε hH hh

structure LagFormulaFacts : Prop where
  formula : ∀ (a δ d C t : ℝ), lag a δ d C t =
    if a = δ then d * Real.exp (-a * t) + C * t * Real.exp (-a * t)
    else d * Real.exp (-a * t) +
      C * ((Real.exp (-δ * t) - Real.exp (-a * t)) / (a - δ))
  zero_prefactor : ∀ rate ε, clearanceHorizon rate 0 ε = 0

theorem lag_formula_facts : LagFormulaFacts where
  formula a δ d C t := by
    split_ifs with h
    · subst δ
      exact lag_resonant a d C t
    · exact lag_nonresonant h d C t
  zero_prefactor rate ε := by simp [clearanceHorizon]

end
end MindFormal.A881MovingReturn
