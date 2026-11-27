import Mathlib
set_option linter.style.header false

/-! Scalar calculations for the held comparisons and complete writer coefficients.
These lemmas contain no stochastic or native-event assumptions. -/
namespace MindFormal.A630TwoRaces
noncomputable section
open scoped BigOperators

theorem clip_increment {a b : ℝ} (h : a ≤ b) :
    0 ≤ max b 0 - max a 0 ∧ max b 0 - max a 0 ≤ b - a := by
  constructor
  · exact sub_nonneg.mpr (max_le_max h le_rfl)
  · by_cases ha : 0 ≤ a
    · rw [max_eq_left ha, max_eq_left (ha.trans h)]
    · rw [max_eq_right (le_of_not_ge ha)]
      by_cases hb : 0 ≤ b
      · rw [max_eq_left hb]; linarith
      · rw [max_eq_right (le_of_not_ge hb)]; linarith

theorem focus_fractions {P J d g : ℝ} (hP : 0 < P) (hJ : 0 ≤ J)
    (hJP : J ≤ P) (hd : 0 ≤ d) :
    (0 ≤ max ((J + d) / (P + d) - g) 0 - max (J / P - g) 0 ∧
      max ((J + d) / (P + d) - g) 0 - max (J / P - g) 0 ≤
        d * (P - J) / (P * (P + d))) ∧
    (-J * d / (P * (P + d)) ≤
        max (J / (P + d) - g) 0 - max (J / P - g) 0 ∧
      max (J / (P + d) - g) 0 - max (J / P - g) 0 ≤ 0) := by
  have hPd : 0 < P + d := by linarith
  have hown : (J + d) / (P + d) - J / P = d * (P - J) / (P * (P + d)) := by
    field_simp; ring
  have hrival : J / P - J / (P + d) = J * d / (P * (P + d)) := by
    field_simp; ring
  have ho : J / P ≤ (J + d) / (P + d) := by
    rw [← sub_nonneg, hown]; positivity
  have hr : J / (P + d) ≤ J / P := by
    rw [← sub_nonneg, hrival]; positivity
  have hc := clip_increment (sub_le_sub_right ho g)
  have hd' := clip_increment (sub_le_sub_right hr g)
  refine ⟨⟨hc.1, ?_⟩, ⟨?_, by linarith [hd'.1]⟩⟩
  · calc
      _ ≤ ((J + d) / (P + d) - g) - (J / P - g) := hc.2
      _ = _ := by rw [sub_sub_sub_cancel_right, hown]
  · have he : -J * d / (P * (P + d)) = -(J * d / (P * (P + d))) := by ring
    rw [he]
    have he' : (J / P - g) - (J / (P + d) - g) = J * d / (P * (P + d)) := by
      rw [sub_sub_sub_cancel_right, hrival]
    rw [he'] at hd'
    linarith [hd'.2]

theorem crossing_target_derivative {ν T z h : ℝ} (hν : 0 < ν)
    (hzh : z < h) (hhT : h < T) :
    HasDerivAt (fun s : ℝ ↦ Real.log ((s - z) / (s - h)) / ν)
      ((z - h) / (ν * (T - z) * (T - h))) T := by
  have hTz : T - z ≠ 0 := ne_of_gt (by linarith)
  have hTh : T - h ≠ 0 := ne_of_gt (by linarith)
  convert ((((hasDerivAt_id T).sub_const z).div
    ((hasDerivAt_id T).sub_const h) hTh).log (div_ne_zero hTz hTh)).div_const ν using 1
  · ext s; rfl
  · dsimp; field_simp [hTz, hTh, hν.ne']; ring

theorem crossing_start_derivative {ν T z h : ℝ} (hν : 0 < ν)
    (hzh : z < h) (hhT : h < T) :
    HasDerivAt (fun s : ℝ ↦ Real.log ((T - s) / (T - h)) / ν)
      (-1 / (ν * (T - z))) z := by
  have hTz : T - z ≠ 0 := ne_of_gt (by linarith)
  have hTh : T - h ≠ 0 := ne_of_gt (by linarith)
  convert ((((hasDerivAt_const z T).sub (hasDerivAt_id z)).div_const
    (T - h)).log (div_ne_zero hTz hTh)).div_const ν using 1
  · ext s; rfl
  · dsimp; field_simp [hTz, hTh, hν.ne']; ring

theorem crossing_requirement_derivative {ν T z h : ℝ} (hν : 0 < ν)
    (hzh : z < h) (hhT : h < T) :
    HasDerivAt (fun s : ℝ ↦ Real.log ((T - z) / (T - s)) / ν)
      (1 / (ν * (T - h))) h := by
  have hTz : T - z ≠ 0 := ne_of_gt (by linarith)
  have hTh : T - h ≠ 0 := ne_of_gt (by linarith)
  convert (((hasDerivAt_const h (T - z)).div
    ((hasDerivAt_const h T).sub (hasDerivAt_id h)) hTh).log
      (div_ne_zero hTz hTh)).div_const ν using 1
  · ext s; rfl
  · dsimp; field_simp [hTz, hTh, hν.ne']; ring

def solvedRow (β x C χ e : ℝ) := C * ((1 - β) * e + β * x) / (β * x + (1 - β) * χ)

theorem solvedRow_drive_derivative (β x C χ e : ℝ) :
    HasDerivAt (solvedRow β x C χ)
      (C * (1 - β) / (β * x + (1 - β) * χ)) e := by
  convert ((((hasDerivAt_id e).const_mul (1 - β)).add_const
    (β * x)).const_mul C).div_const (β * x + (1 - β) * χ) using 1
  · rfl
  · ring

theorem solvedRow_beta_derivative {β x C χ e : ℝ}
    (hD : β * x + (1 - β) * χ ≠ 0) :
    HasDerivAt (fun b ↦ solvedRow b x C χ e)
      (C * x * (χ - e) / (β * x + (1 - β) * χ)^2) β := by
  have hn : HasDerivAt (fun b : ℝ ↦ C * ((1 - b) * e + b * x))
      (C * (-e + x)) β := by
    convert ((((hasDerivAt_const β 1).sub (hasDerivAt_id β)).mul_const e).add
      ((hasDerivAt_id β).mul_const x)).const_mul C using 1
    · ext b; rfl
    · ring
  have hd : HasDerivAt (fun b : ℝ ↦ b * x + (1 - b) * χ) (x - χ) β := by
    convert (((hasDerivAt_id β).mul_const x).add
      (((hasDerivAt_const β 1).sub (hasDerivAt_id β)).mul_const χ)) using 1
    · ext b; rfl
    · ring
  convert hn.div hd hD using 1
  · rfl
  · ring

theorem complete_writer_beta_derivative (x C W E M β : ℝ) :
    HasDerivAt (fun b : ℝ ↦ ((1 - b) * C * E + b * x * (C - W)) * M)
      ((x * (C - W) - C * E) * M) β := by
  convert (((((hasDerivAt_const β 1).sub (hasDerivAt_id β)).mul_const C).mul_const E).add
    (((hasDerivAt_id β).mul_const x).mul_const (C - W))).mul_const M using 1
  · ext b; rfl
  · ring

theorem signed_scale {a b e : ℝ} (ha : 0 < a) (hb : a ≤ b) :
    b * e = (b / a) * (a * e) ∧
      (0 ≤ e → a * e ≤ b * e) ∧ (e ≤ 0 → b * e ≤ a * e) := by
  refine ⟨?_, fun he ↦ mul_le_mul_of_nonneg_right hb he,
    fun he ↦ mul_le_mul_of_nonpos_right hb he⟩
  field_simp

theorem crossing_target_strictAnti {ν z h : ℝ} (hν : 0 < ν) (hzh : z < h) :
    StrictAntiOn (fun T : ℝ ↦ Real.log ((T - z) / (T - h)) / ν) (Set.Ioi h) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi h)
  · intro T hT
    exact (crossing_target_derivative hν hzh hT).continuousAt.continuousWithinAt
  · intro T hT
    have hhT : h < T := interior_subset hT
    rw [(crossing_target_derivative hν hzh hhT).deriv]
    exact div_neg_of_neg_of_pos (sub_neg.mpr hzh)
      (mul_pos (mul_pos hν (sub_pos.mpr (hzh.trans hhT))) (sub_pos.mpr hhT))

theorem crossing_start_strictAnti {ν T h : ℝ} (hν : 0 < ν) (hhT : h < T) :
    StrictAntiOn (fun z : ℝ ↦ Real.log ((T - z) / (T - h)) / ν) (Set.Iio h) := by
  apply strictAntiOn_of_deriv_neg (convex_Iio h)
  · intro z hz
    exact (crossing_start_derivative hν hz hhT).continuousAt.continuousWithinAt
  · intro z hz
    have hzh : z < h := show z ∈ Set.Iio h from interior_subset hz
    rw [(crossing_start_derivative hν hzh hhT).deriv]
    exact div_neg_of_neg_of_pos (by norm_num) (mul_pos hν (sub_pos.mpr (hzh.trans hhT)))

theorem crossing_requirement_strictMono {ν T z : ℝ} (hν : 0 < ν) :
    StrictMonoOn (fun h : ℝ ↦ Real.log ((T - z) / (T - h)) / ν) (Set.Ioo z T) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo z T)
  · intro h hh
    exact (crossing_requirement_derivative hν hh.1 hh.2).continuousAt.continuousWithinAt
  · intro h hh
    have hh' : h ∈ Set.Ioo z T := interior_subset hh
    rw [(crossing_requirement_derivative hν hh'.1 hh'.2).deriv]
    exact one_div_pos.mpr (mul_pos hν (sub_pos.mpr hh'.2))

theorem solved_row_balance {ι : Type*} [Fintype ι] {β x e : ℝ}
    (C W X : ι → ℝ) (hβ : 0 < β) (hβ1 : β < 1) (hx : 0 < x)
    (hχ : 0 ≤ ∑ j, C j * X j) :
    (∀ j, (1 - β) * C j * (e - ∑ l, W l * X l) + β * x * (C j - W j) = 0) ↔
      ∀ j, W j = solvedRow β x (C j) (∑ l, C l * X l) e := by
  have hD : 0 < β * x + (1 - β) * ∑ l, C l * X l := by positivity
  constructor
  · intro h
    have h1 (j) : β * x * W j = C j * ((1 - β) * (e - ∑ l, W l * X l) + β * x) := by
      linear_combination -(h j)
    have h2 : β * x * ∑ l, W l * X l =
        ((1 - β) * (e - ∑ l, W l * X l) + β * x) * ∑ l, C l * X l := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by linear_combination X l * h1 l
    have hS : (∑ l, W l * X l) * (β * x + (1 - β) * ∑ l, C l * X l) =
        (∑ l, C l * X l) * ((1 - β) * e + β * x) := by linear_combination h2
    intro j
    rw [solvedRow, eq_div_iff hD.ne']
    apply mul_left_cancel₀ (mul_pos hβ hx).ne'
    linear_combination (β * x + (1 - β) * ∑ l, C l * X l) * h1 j - C j * (1 - β) * hS
  · intro h j
    let D := β * x + (1 - β) * ∑ l, C l * X l
    let K := ((1 - β) * e + β * x) / D
    have hW (l) : W l = K * C l := by rw [h l]; dsimp [solvedRow, K, D]; ring
    have hSW : ∑ l, W l * X l = K * ∑ l, C l * X l := by
      simp_rw [hW, mul_assoc]; rw [Finset.mul_sum]
    have hK : K * D = (1 - β) * e + β * x := by
      exact div_mul_cancel₀ _ hD.ne'
    rw [hW, hSW]
    dsimp [D] at hK
    linear_combination -C j * hK

end
end MindFormal.A630TwoRaces
