import MindFormal.Example.A695LearningValue.NeutralGapDynamics
import MindFormal.Tools.A695LearningValue.NeutralKernels

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Neutral
noncomputable section
open Set MeasureTheory ValueWitnesses.NeutralFocus
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

def creditGap (eps : ℝ) (winner other : Fin 2) (a : ℝ≥0) (t : ℝ) : ℝ :=
  cap (r eps winner a winner t)-cap (r eps winner a other t)

def contrast (eps : ℝ) (winner other : Fin 2) (a : ℝ≥0) (t : ℝ) : ℝ :=
  v eps winner a winner t-v eps winner a other t

def contrastDrift (eps : ℝ) (winner other : Fin 2) (a : ℝ≥0) (t : ℝ) : ℝ :=
  vd eps winner a winner t-vd eps winner a other t

theorem contrastDrift_eq (eps : ℝ) (winner other : Fin 2) (a : ℝ≥0) (t : ℝ) :
    contrastDrift eps winner other a t =
      (1 / 10000)*creditGap eps winner other a t*residual eps winner a t := by
  unfold contrastDrift vd creditGap
  ring

theorem contrastDrift_continuous (eps : ℝ) (winner other : Fin 2) (a : ℝ≥0) :
    Continuous (contrastDrift eps winner other a) :=
  (vd_continuous eps winner a winner).sub (vd_continuous eps winner a other)

theorem contrast_integral (eps : ℝ) (winner other : Fin 2) (a : ℝ≥0)
    {t : ℝ} (ht : 0 ≤ t) :
    contrast eps winner other a t = ∫ s in (0 : ℝ)..t,contrastDrift eps winner other a s := by
  have hw := v_increment eps winner a winner le_rfl ht
  have ho := v_increment eps winner a other le_rfl ht
  rw [initial_v,sub_zero] at hw ho
  unfold contrast contrastDrift
  rw [intervalIntegral.integral_sub
    ((vd_continuous eps winner a winner).intervalIntegrable 0 t)
    ((vd_continuous eps winner a other).intervalIntegrable 0 t)]
  rw [hw,ho]

theorem creditGap_nonneg (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    (hzero : a = 0 → winner = 0) (other : Fin 2) (hne : other ≠ winner)
    {t : ℝ} (ht : t ∈ Icc 0 2) : 0 ≤ creditGap eps winner other a t := by
  have hr := r_pair_lower eps winner a ha hzero other hne ht.1 (by linarith [ht.2])
  have hk := NeutralKernels.shape_nonneg ht.1
  have hp := mul_nonneg (mul_nonneg a.coe_nonneg ht.1) (Real.exp_pos (-t)).le
  have horder : r eps winner a other t ≤ r eps winner a winner t := by
    dsimp [NeutralKernels.shape] at hk
    nlinarith
  exact sub_nonneg.mpr (cap_monotone
    (r_bounds eps winner a ha other ht.1).1 (r_bounds eps winner a ha winner ht.1).1 horder)

theorem creditGap_lower (eps : ℝ) (winner : Fin 2) (a : ℝ≥0)
    (ha : (a : ℝ) ≤ 1 / 1000) (hzero : a = 0 → winner = 0)
    (other : Fin 2) (hne : other ≠ winner) {t : ℝ} (ht : t ∈ Icc 0 (1 / 10)) :
    (273 / 850)*t^2 ≤ creditGap eps winner other a t := by
  have ha1 : (a : ℝ) ≤ 1 := ha.trans (by norm_num)
  have hb (i : Fin 2) : r eps winner a i t ≤ 51 / 10000 := by
    have hh := r_quadratic_upper eps winner a ha1 i ht.1
    have hm := mul_le_mul_of_nonneg_right ha ht.1
    nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hr := r_pair_lower eps winner a ha1 hzero other hne ht.1 (by linarith [ht.2])
  have hk := NeutralKernels.shape_lower ht.1 ht.2
  have hp := mul_nonneg (mul_nonneg a.coe_nonneg ht.1) (Real.exp_pos (-t)).le
  have hdiff : (819 / 10200)*t^2 ≤ r eps winner a winner t-r eps winner a other t := by
    dsimp [NeutralKernels.shape] at hk
    nlinarith
  have hdn : 0 ≤ r eps winner a winner t-r eps winner a other t := by nlinarith [sq_nonneg t]
  have hfac : 4 ≤ 5-(125 / 2)*(r eps winner a winner t+r eps winner a other t) := by
    linarith [hb winner,hb other]
  have hm := mul_le_mul_of_nonneg_left hfac hdn
  unfold creditGap
  rw [cap_polynomial ((hb winner).trans (by norm_num)),
    cap_polynomial ((hb other).trans (by norm_num))]
  nlinarith

theorem contrastDrift_nonneg (eps : ℝ) (winner : Fin 2) (a : ℝ≥0)
    (ha : (a : ℝ) ≤ 1) (hzero : a = 0 → winner = 0)
    (other : Fin 2) (hne : other ≠ winner) {t : ℝ} (ht : t ∈ Icc 0 2) :
    0 ≤ contrastDrift eps winner other a t := by
  rw [contrastDrift_eq]
  exact mul_nonneg (mul_nonneg (by norm_num)
    (creditGap_nonneg eps winner a ha hzero other hne ht))
    (by linarith [(surprise_window eps winner a ha ht).1])

theorem contrastDrift_lower (eps : ℝ) (winner : Fin 2) (a : ℝ≥0)
    (ha : (a : ℝ) ≤ 1 / 1000) (hzero : a = 0 → winner = 0)
    (other : Fin 2) (hne : other ≠ winner) {t : ℝ} (ht : t ∈ Icc 0 (1 / 10)) :
    (27027 / 850000000)*t^2 ≤ contrastDrift eps winner other a t := by
  have ha1 : (a : ℝ) ≤ 1 := ha.trans (by norm_num)
  have hgap := creditGap_lower eps winner a ha hzero other hne ht
  have hgn := creditGap_nonneg eps winner a ha1 hzero other hne ⟨ht.1,by linarith [ht.2]⟩
  have hd := (surprise_window eps winner a ha1 ⟨ht.1,by linarith [ht.2]⟩).1.le
  have hm := mul_le_mul hgap hd (by norm_num : (0 : ℝ) ≤ 99 / 100) hgn
  rw [contrastDrift_eq]
  nlinarith

theorem residual_window_upper (eps : ℝ) (winner : Fin 2) (a : ℝ≥0)
    (ha : (a : ℝ) ≤ 1) {t : ℝ} (ht : t ∈ Icc 0 2) :
    residual eps winner a t ≤ Real.exp (51 / 250000 : ℝ) := by
  have he := (abs_le.mp (residual_error eps winner a ha ht.1)).2
  have hv := value_bound eps winner a ha ht.1
  have hx := Real.exp_le_exp.mpr (show (51 / 500000:ℝ)*t ≤ 51 / 250000 by linarith [ht.2])
  nlinarith

theorem contrast_bounds (eps : ℝ) (winner : Fin 2) (a : ℝ≥0)
    (ha : (a : ℝ) ≤ 1 / 1000) (hzero : a = 0 → winner = 0)
    (other : Fin 2) (hne : other ≠ winner) :
    1 / 100000000 < contrast eps winner other a 2 ∧
      contrast eps winner other a 2 < 2001 / 100000000 := by
  have ha1 : (a : ℝ) ≤ 1 := ha.trans (by norm_num)
  have hc := contrastDrift_continuous eps winner other a
  have hlow := intervalIntegral.integral_mono_on (μ := volume)
    (by norm_num : (0 : ℝ) ≤ 1 / 10)
    ((show Continuous (fun s : ℝ ↦ (27027 / 850000000)*s^2) by
      fun_prop).intervalIntegrable 0 (1 / 10))
    (hc.intervalIntegrable 0 (1 / 10))
    (fun s hs ↦ contrastDrift_lower eps winner a ha hzero other hne hs)
  rw [intervalIntegral.integral_const_mul,integral_pow] at hlow
  norm_num at hlow
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 (1 / 10)) (hc.intervalIntegrable (1 / 10) 2)
  have hrest := intervalIntegral.integral_nonneg (μ := volume)
    (by norm_num : (1 / 10 : ℝ) ≤ 2) (f := contrastDrift eps winner other a) (by
      intro s hs
      exact contrastDrift_nonneg eps winner a ha1 hzero other hne ⟨by linarith [hs.1],hs.2⟩)
  have hupp := intervalIntegral.integral_mono_on (μ := volume)
    (by norm_num : (0 : ℝ) ≤ 2) (hc.intervalIntegrable 0 2)
    (intervalIntegrable_const (c := (1 / 100000 : ℝ)*Real.exp (51 / 250000 : ℝ))) (by
      intro s hs
      have hg := creditGap_nonneg eps winner a ha1 hzero other hne hs
      have hgu : creditGap eps winner other a s ≤ 1 / 10 := by
        unfold creditGap
        linarith [(presence_bounds eps winner a winner s).2,
          (presence_bounds eps winner a other s).1]
      have hd := residual_window_upper eps winner a ha1 hs
      have hdn : 0 ≤ residual eps winner a s := by
        linarith [(surprise_window eps winner a ha1 hs).1]
      have hm := mul_le_mul hgu hd hdn (by norm_num : (0 : ℝ) ≤ 1 / 10)
      rw [contrastDrift_eq]
      nlinarith)
  rw [intervalIntegral.integral_const] at hupp
  norm_num only [sub_zero,smul_eq_mul] at hupp
  rw [contrast_integral eps winner other a (by norm_num)]
  constructor <;> nlinarith [exp_value_window]

end
end MindFormal.A695LearningValue.Neutral
