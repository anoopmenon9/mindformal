import MindFormal.Tools.PiecewiseComparison
set_option linter.style.header false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory

/-- The response to two constant targets, with the second starting at F.
The cut is truncated at the observation time, so the same expression
also covers times before the switch. -/
def twoStage (ν a b F t : ℝ) : ℝ :=
  a * (1 - Real.exp (-ν * t)) +
    (b - a) * (1 - Real.exp (-ν * (t - min t F)))

theorem twoStage_before {ν a b F t : ℝ} (ht : t ≤ F) :
    twoStage ν a b F t = a * (1 - Real.exp (-ν * t)) := by
  simp [twoStage, min_eq_left ht]

theorem twoStage_after {ν a b F t : ℝ} (ht : F ≤ t) :
    twoStage ν a b F t = a * (1 - Real.exp (-ν * t)) +
      (b - a) * (1 - Real.exp (-ν * (t-F))) := by
  rw [twoStage, min_eq_right ht]

/-- The two cell errors pay a total exponential mass at most one.
Only open cells are used, so switching the native pulse at its endpoint
does not impose a false pointwise comparison there. -/
theorem twoStage_error {ν a b F t d : ℝ} (hν : 0 < ν)
    (hF : 0 ≤ F) (ht : 0 ≤ t) (hd : 0 ≤ d) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 t)
    (hbefore : ∀ s ∈ Ioo 0 (min t F), |f s - a| ≤ d)
    (hafter : ∀ s ∈ Ioo (min t F) t, |f s - b| ≤ d) :
    |expConv ν 0 f t - twoStage ν a b F t| ≤ d := by
  let c := min t F
  have hc0 : 0 ≤ c := le_min ht hF
  have hct : c ≤ t := min_le_left _ _
  have hi0 : IntervalIntegrable f volume 0 c :=
    hf.mono_set (by
      rw [uIcc_of_le hc0, uIcc_of_le ht]
      exact Icc_subset_Icc le_rfl hct)
  have hi1 : IntervalIntegrable f volume c t :=
    hf.mono_set (by
      rw [uIcc_of_le hct, uIcc_of_le ht]
      exact Icc_subset_Icc hc0 le_rfl)
  have e0 := expKernel_cell_error (t := t) hν hc0 hi0 hbefore
  have e1 := expKernel_cell_error (t := t) hν hct hi1 hafter
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hi0.continuousOn_mul (by fun_prop :
      ContinuousOn (fun s : ℝ ↦ Real.exp (-ν*(t-s))) (uIcc 0 c)))
    (hi1.continuousOn_mul (by fun_prop :
      ContinuousOn (fun s : ℝ ↦ Real.exp (-ν*(t-s))) (uIcc c t)))
  have he : expConv ν 0 f t - twoStage ν a b F t =
      (ν * (∫ s in (0 : ℝ)..c, Real.exp (-ν*(t-s))*f s) -
        (Real.exp (-ν*(t-c))-Real.exp (-ν*t))*a) +
      (ν * (∫ s in c..t, Real.exp (-ν*(t-s))*f s) -
        (1-Real.exp (-ν*(t-c)))*b) := by
    rw [expConv_eq, ← hsplit]
    dsimp [twoStage, c]
    ring
  have hab := (abs_add_le _ _).trans (add_le_add e0 e1)
  rw [he]
  simp only [sub_zero, sub_self, mul_zero, Real.exp_zero] at hab
  have hm := mul_nonneg (Real.exp_pos (-ν*t)).le hd
  nlinarith

theorem twoStage_switch_antitone {ν a b t : ℝ} (hν : 0 ≤ ν) (hab : a ≤ b) :
    Antitone (fun F ↦ twoStage ν a b F t) := by
  intro F G hFG
  have hc := min_le_min_left t hFG
  have he : Real.exp (-ν*(t-min t F)) ≤ Real.exp (-ν*(t-min t G)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  dsimp only [twoStage]
  nlinarith

theorem twoStage_switch_monotone {ν a b t : ℝ} (hν : 0 ≤ ν) (hab : b ≤ a) :
    Monotone (fun F ↦ twoStage ν a b F t) := by
  intro F G hFG
  have hc := min_le_min_left t hFG
  have he : Real.exp (-ν*(t-min t F)) ≤ Real.exp (-ν*(t-min t G)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  dsimp only [twoStage]
  nlinarith

theorem twoStage_time_monotone {ν a b F : ℝ} (hν : 0 ≤ ν)
    (ha : 0 ≤ a) (hab : a ≤ b) : Monotone (twoStage ν a b F) := by
  intro t u htu
  have hc : t - min t F ≤ u - min u F := by
    rcases le_total t F with ht | ht <;> rcases le_total u F with hu | hu <;>
      simp only [min_eq_left ht, min_eq_right ht, min_eq_left hu, min_eq_right hu] <;> linarith
  have h0 : Real.exp (-ν * u) ≤ Real.exp (-ν * t) := Real.exp_le_exp.mpr (by nlinarith)
  have h1 : Real.exp (-ν * (u-min u F)) ≤ Real.exp (-ν * (t-min t F)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  dsimp only [twoStage]
  nlinarith

theorem twoStage_zero_after_upper {ν a F t : ℝ} (hν : 0 ≤ ν)
    (ha : 0 ≤ a) (hF : 0 ≤ F) (ht : 0 ≤ t) :
    twoStage ν a 0 F t ≤ a * (1-Real.exp (-ν*F)) := by
  let c := min t F
  have hc : 0 ≤ c := le_min ht hF
  have hcF : c ≤ F := min_le_right _ _
  have hct : c ≤ t := min_le_left _ _
  have he : Real.exp (-ν*(t-c)) * Real.exp (-ν*c) = Real.exp (-ν*t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h0 : Real.exp (-ν*(t-c)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h1 : Real.exp (-ν*c) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h2 : Real.exp (-ν*F) ≤ Real.exp (-ν*c) := Real.exp_le_exp.mpr (by nlinarith)
  have hprod := mul_nonneg (show 0 ≤ a*(1-Real.exp (-ν*c)) by positivity)
    (show 0 ≤ 1-Real.exp (-ν*(t-c)) by linarith)
  dsimp only [twoStage]
  change a * (1-Real.exp (-ν*t)) + (0-a)*(1-Real.exp (-ν*(t-c))) ≤ _
  nlinarith

theorem log_le_one_of_le_nine_fourths {r : ℝ} (hr : 0 < r) (h : r ≤ 9 / 4) :
    Real.log r ≤ 1 := by
  apply (Real.log_le_iff_le_exp hr).mpr
  have hh := Real.add_one_le_exp (1/2 : ℝ)
  have he : Real.exp (1:ℝ) = Real.exp (1/2 : ℝ) * Real.exp (1/2 : ℝ) := by
    rw [← Real.exp_add]
    norm_num
  rw [he]
  nlinarith

theorem twoStage_upper {ν a b F t M : ℝ} (hν : 0 ≤ ν)
    (hF : 0 ≤ F) (ht : 0 ≤ t) (hM : 0 ≤ M) (ha : a ≤ M) (hb : b ≤ M) :
    twoStage ν a b F t ≤ M := by
  have hc0 : 0 ≤ min t F := le_min ht hF
  have hct : min t F ≤ t := min_le_left _ _
  have h0 : Real.exp (-ν*t) ≤ Real.exp (-ν*(t-min t F)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h1 : Real.exp (-ν*(t-min t F)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have he0 := (Real.exp_pos (-ν*t)).le
  have ha' := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr h0)
  have hb' := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr h1)
  have hm := mul_nonneg hM he0
  dsimp only [twoStage]
  nlinarith

theorem twoStage_after_lower {ν a b F t : ℝ} (hν : 0 ≤ ν)
    (ha : 0 ≤ a) (hF : 0 ≤ F) (ht : F ≤ t) :
    b * (1-Real.exp (-ν*(t-F))) ≤ twoStage ν a b F t := by
  have he : Real.exp (-ν*t) ≤ Real.exp (-ν*(t-F)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  rw [twoStage_after ht]
  nlinarith

theorem twoStage_log_value (a b : ℝ) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hrs : r ≤ s) :
    twoStage 1 a b (Real.log r) (Real.log s) =
      a * (1-1/s) + (b-a) * (1-r/s) := by
  rw [twoStage_after (Real.log_le_log hr hrs)]
  simp only [neg_one_mul, Real.exp_neg, Real.exp_sub, Real.exp_log hr,
    Real.exp_log hs, inv_div, one_div]

theorem twoStage_le_baseline {ν a b F t : ℝ} (hν : 0 ≤ ν) (hab : b ≤ a) :
    twoStage ν a b F t ≤ a * (1-Real.exp (-ν*t)) := by
  have he : Real.exp (-ν*(t-min t F)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by have := min_le_left t F; nlinarith)
  have hh := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hab) (sub_nonneg.mpr he)
  dsimp only [twoStage]
  linarith


end
end MindFormal.A630TwoRaces
