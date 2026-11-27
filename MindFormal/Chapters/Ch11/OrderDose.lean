import MindFormal.Chapters.Ch11.RoleDoses
import MindFormal.Example.PageOrder
set_option linter.style.header false

/-! Display order changes the comparison dose while retaining the actual gain. -/
namespace MindFormal.Page
noncomputable section
open Set MeasureTheory

/-- A nonnegative forcing cannot erase an earlier filter value faster than
its exact exponential decay. This is the entry's surviving instruction trace. -/
theorem expConv_survives {ν a t : ℝ} {f : ℝ → ℝ} (hν : 0 < ν)
    (ha : 0 ≤ a) (hat : a ≤ t) (hf : IntervalIntegrable f volume 0 t)
    (hn : ∀ s ∈ Icc a t, 0 ≤ f s) :
    Real.exp (-ν * (t - a)) * expConv ν 0 f a ≤ expConv ν 0 f t := by
  have hi := hf.continuousOn_mul (by fun_prop : ContinuousOn (fun s ↦ Real.exp (ν * s)) _)
  have hia := hi.mono_set (by
    rw [uIcc_of_le ha, uIcc_of_le (ha.trans hat)]
    exact Icc_subset_Icc le_rfl hat)
  have hit := hi.mono_set (by
    rw [uIcc_of_le hat, uIcc_of_le (ha.trans hat)]
    exact Icc_subset_Icc ha le_rfl)
  have hn' : 0 ≤ ∫ s in a..t, Real.exp (ν * s) * f s :=
    intervalIntegral.integral_nonneg hat (fun s hs ↦ mul_nonneg (Real.exp_pos _).le (hn s hs))
  have he : Real.exp (-ν * (t - a)) * Real.exp (-ν * a) = Real.exp (-ν * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold expConv
  rw [← intervalIntegral.integral_add_adjacent_intervals hia hit]
  simp only [zero_add]
  calc
    _ = Real.exp (-ν * t) * (ν * ∫ s in (0 : ℝ)..a, Real.exp (ν * s) * f s) := by
      rw [← he]; ring
    _ ≤ _ := by nlinarith [mul_nonneg (Real.exp_pos (-ν * t)).le (mul_nonneg hν.le hn')]

end
end MindFormal.Page

namespace MindFormal.PageOrder
noncomputable section
open Set MeasureTheory Page PageFamily
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω (Coord 2))
  (hB : CompletedEquationGround B) (ω : Ω)

local notation "P" => parameters
local notation "E" r => experimentWorld P B hB horizon (world r B)

/-- In the forward order, the surviving cue trace throughout the command
pulse is at least Te/6. Both rates are positive and finite. -/
theorem forward_trace {s : ℝ} (hs : s ∈ Icc (1 : ℝ) 2) :
    plateauTarget / 6 ≤ expConv (P).rate 0 (fun t ↦ target true t 0) s := by
  have href := role_reference_bounds P cut (inputJump true) (targetJump true) (t := s)
    (X := 1) (by norm_num [parameters, PageRole.parameters])
    (fun t _ i ↦ (display_bounds true t i).1)
    (fun t _ i ↦ congrFun (display_model true t) i)
  have hn t (ht : t ∈ Icc (0 : ℝ) s) : 0 ≤ target true t 0 := (href t ht 0).1.1
  have hr := expConv_plateau_lower (P).rate_pos (a := 0) (b := 1) (s := 1)
    (by norm_num) ⟨by norm_num, le_rfl⟩ (stepSignal_integrable cut (targetJump true) 0 0 1)
    (fun t ht ↦ hn t ⟨ht.1, ht.2.trans hs.1⟩)
    (fun t ht ↦ by
      change plateauTarget ≤ target true t 0
      simpa [atom] using congrFun (plateau true false ht).2 0 |>.ge)
  have hv := expConv_survives (P).rate_pos (by norm_num : (0 : ℝ) ≤ 1) hs.1
    (stepSignal_integrable cut (targetJump true) 0 0 s)
    (fun t ht ↦ hn t ⟨by linarith [ht.1], ht.2⟩)
  have he : (1 / 3 : ℝ) ≤ Real.exp (-1) ∧ Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    rw [← one_div (Real.exp 1)]
    exact ⟨(div_le_div_iff₀ (by norm_num) (Real.exp_pos 1)).mpr
      (by linarith [Real.exp_one_lt_three]),
      (div_le_div_iff₀ (Real.exp_pos 1) (by norm_num)).mpr
        (by linarith [Real.exp_one_gt_two])⟩
  have he' : Real.exp (-1) ≤ Real.exp (- (P).rate * (s - 1)) :=
    Real.exp_le_exp.mpr (by norm_num [parameters]; linarith [hs.2])
  have hr0 : 0 ≤ expConv (P).rate 0 (fun t ↦ target true t 0) 1 :=
    (href 1 ⟨by norm_num, hs.1⟩ 0).2.1
  norm_num only [parameters, sub_zero, neg_mul, one_mul] at hr
  change plateauTarget * (1 - Real.exp (-1)) ≤
    expConv (P).rate 0 (fun t ↦ target true t 0) 1 at hr
  change Real.exp (-(P).rate * (s - 1)) * expConv (P).rate 0
    (fun t ↦ target true t 0) 1 ≤ expConv (P).rate 0 (fun t ↦ target true t 0) s at hv
  have hh : plateauTarget / 2 ≤ expConv (P).rate 0 (fun t ↦ target true t 0) 1 := by
    nlinarith [show 0 ≤ plateauTarget by norm_num [plateauTarget, parameters, PageRole.parameters]]
  have hh' := mul_le_mul_of_nonneg_right (he.1.trans he') hr0
  nlinarith

/-- At least ℓ/20 of the actual-gain comparison is written in the forward
order. This lower bound holds for every value/noise path of the original run. -/
theorem forward_dose : learnedDose ≤
    roleDose P B hB horizon (world true B) ω cut
      (inputJump true) (targetJump true) 1 0 trainEnd := by
  let G := (E true).supportHistory ω
  let f := fun s ↦ actualGain G s * expConv (P).rate 0 (fun t ↦ target true t 0) s *
    ((1 - (P).β) * display true s 1 + (P).β * target true s 1)
  have hi : IntervalIntegrable f volume 0 trainEnd :=
    role_dose_integrable P B hB horizon (world true B) ω cut (inputJump true) (targetJump true)
      1 0 trainEnd.coe_nonneg
  have href := role_reference_bounds P cut (inputJump true) (targetJump true)
    (t := (trainEnd : ℝ)) (X := 1) (by norm_num [parameters, PageRole.parameters])
    (fun t _ i ↦ (display_bounds true t i).1)
    (fun t _ i ↦ congrFun (display_model true t) i)
  have hn s (hs : s ∈ Icc (0 : ℝ) trainEnd) : 0 ≤ f s := by
    have hm := (role_gain_bounds P B hB horizon (world true B) ω s).1
    dsimp only [f]
    exact mul_nonneg (mul_nonneg ((P).m_pos.le.trans hm) (href s hs 0).2.1)
      (add_nonneg (mul_nonneg (by norm_num [parameters]) (display_bounds true s 1).1)
        (mul_nonneg (P).β_pos.le (href s hs 1).1.1))
  have hl : learnedDose ≤ ∫ s in (1 : ℝ)..2, f s := by
    have him := hi.mono_set (by rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2),
      uIcc_of_le trainEnd.coe_nonneg]; exact Icc_subset_Icc (by norm_num) (by norm_num [trainEnd]))
    have hh := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num : (1 : ℝ) ≤ 2)
      (intervalIntegrable_const (c := learnedDose)) him (fun s hs ↦ by
        have hp := plateau true true (show s ∈ Ioc (pulseStart true) (pulseEnd true) from
          ⟨hs.1, hs.2.le⟩)
        have hu : display true s 1 = 1 := by rw [hp.1]; simp [vector, atom]
        have ht : target true s 1 = plateauTarget := by rw [hp.2]; simp [atom]
        dsimp only [f]
        rw [hu, ht]
        have hm := (role_gain_bounds P B hB horizon (world true B) ω s).1
        have hr := forward_trace ⟨hs.1.le, hs.2.le⟩
        calc
          learnedDose ≤ (P).m * (plateauTarget / 6) *
            ((1 - (P).β) * 1 + (P).β * plateauTarget) := by
            norm_num [learnedDose, plateauTarget, parameters, PageRole.parameters]
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _
              (by norm_num [plateauTarget, parameters, PageRole.parameters])
            exact mul_le_mul hm hr (by norm_num [plateauTarget, parameters, PageRole.parameters])
              ((P).m_pos.le.trans hm))
    simpa using (by norm_num at hh ⊢; exact hh)
  have hh := sum_plateau_integrals_le trainEnd.coe_nonneg (by norm_num : (0 : ℝ) ≤ 1)
    (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num [trainEnd])
    (by intro k l h; exact False.elim (h (Subsingleton.elim _ _))) hi hn
  have hh' : (∫ s in (1 : ℝ)..2, f s) ≤ ∫ s in (0 : ℝ)..trainEnd, f s := by
    norm_num at hh ⊢
    exact hh
  exact hl.trans hh'

/-- In reverse order the cue has zero trace during the role pulse, and
the role has zero comparison drive thereafter. Its self-link is retained. -/
theorem reverse_dose :
    roleDose P B hB horizon (world false B) ω cut
      (inputJump false) (targetJump false) 1 0 trainEnd = 0 := by
  apply intervalIntegral.integral_zero_ae
  filter_upwards [] with s hs
  rw [uIoc_of_le trainEnd.coe_nonneg] at hs
  by_cases h1 : s ≤ 1
  · have hr : expConv (P).rate 0 (fun t ↦ target false t 0) s = 0 := by
      rw [expConv_eq]
      have hz : (∫ t in (0 : ℝ)..s, Real.exp (-(P).rate * (s - t)) * target false t 0) = 0 := by
        apply intervalIntegral.integral_zero_ae
        filter_upwards [] with t ht
        rw [uIoc_of_le hs.1.le] at ht
        have hp := plateau false false (show t ∈ Ioc (pulseStart false) (pulseEnd false) from
          ⟨ht.1, ht.2.trans h1⟩)
        rw [hp.2]
        simp [atom]
      rw [hz]; ring
    change actualGain _ s * expConv (P).rate 0 (fun t ↦ target false t 0) s * _ = 0
    rw [hr]; ring
  · have hu : display false s 1 = 0 := by
      by_cases h2 : s ≤ 2
      · rw [(plateau false true ⟨lt_of_not_ge h1, h2⟩).1]
        simp [vector, atom]
      · rw [display_zero false (Or.inr (lt_of_not_ge h2))]; rfl
    have ht : target false s 1 = 0 := by
      rw [← display_model]
      simp [normalizedTarget, hu, (P).activity.g_pos.le]
    change actualGain _ s * _ * ((1 - (P).β) * display false s 1 + (P).β * target false s 1) = 0
    rw [hu, ht]; ring

end
end MindFormal.PageOrder
