import MindFormal.Example.A695LearningValue.LargeScalar

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Large
noncomputable section
open Set MeasureTheory ValueWitnesses.NeutralFocus
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

theorem eq_winner_or_other (winner other i : Fin 2) (hne : other ≠ winner) :
    i = winner ∨ i = other := by
  fin_cases winner <;> fin_cases other <;> fin_cases i <;> simp_all

theorem switch_value_bound (eps : ℝ) (winner : Fin 2) (a : ℝ≥0)
    (ha : (a : ℝ) ≤ 1) (hzero : a = 0 → winner = 0)
    (other : Fin 2) (hne : other ≠ winner) (i : Fin 2) :
    |v eps winner a i switchTime| ≤ 5001/1000 := by
  have hs := at_switch eps winner a ha hzero other hne
  rcases eq_winner_or_other winner other i hne with hi | hi
  · subst i
    rw [hs.1,abs_le]
    have hv := initial_value_window eps winner a ha winner
    constructor <;> linarith
  · subst i
    rw [hs.2]
    norm_num

/-- Only the still-changing presence contributes the large derivative
term. Both forecast coordinates and every value writer are retained. -/
theorem residual_post (eps : ℝ) (winner : Fin 2) (a : ℝ≥0)
    (ha : (a : ℝ) ≤ 1) (hzero : a = 0 → winner = 0)
    (other : Fin 2) (hne : other ≠ winner) {t : ℝ} (ht : switchTime ≤ t)
    (hV : ∀ i, |v eps winner a i t| ≤ 6) : |residual eps winner a t| ≤ 161/5 := by
  have ht0 : 0 ≤ t := by linarith [switchTime_ge_two]
  have hs := winner_saturated eps winner a ha hzero
    (by linarith [switchTime_ge_two] : 2 ≤ t)
  have ho := presence_bounds eps winner a other t
  have hd := creditRate_bound eps winner a ha other ht0
  have hc : |creditRate eps winner a other t-cap (r eps winner a other t)| ≤ 51/10 := by
    have hh := abs_sub (creditRate eps winner a other t) (cap (r eps winner a other t))
    rw [abs_of_nonneg ho.1] at hh
    linarith
  have hb := mul_le_mul hc (hV other) (abs_nonneg _)
    (by norm_num : (0:ℝ) ≤ 51/10)
  rw [← abs_mul] at hb
  have hw : |(-1/10:ℝ)*v eps winner a winner t| ≤ 3/5 := by
    rw [abs_mul]
    norm_num
    linarith [hV winner]
  unfold residual
  rw [sum_pair _ winner other hne]
  have hz : creditRate eps winner a winner t = 0 := by
    rw [creditRate,hs.2,zero_mul]
  rw [hz,hs.1,zero_sub]
  have hh := abs_add_le (1+(-1/10:ℝ)*v eps winner a winner t)
    ((creditRate eps winner a other t-cap (r eps winner a other t))*v eps winner a other t)
  have hi := abs_add_le (1:ℝ) ((-1/10:ℝ)*v eps winner a winner t)
  norm_num only [abs_one] at hi
  norm_num only [neg_div] at hh hi hw ⊢
  rw [← add_assoc]
  linarith

theorem post_drift_bound (eps : ℝ) (winner : Fin 2) (a : ℝ≥0)
    (ha : (a : ℝ) ≤ 1) (hzero : a = 0 → winner = 0)
    (other : Fin 2) (hne : other ≠ winner) {t : ℝ} (ht : switchTime ≤ t)
    (hV : ∀ i, |v eps winner a i t| ≤ 6) (i : Fin 2) :
    |vd eps winner a i t| ≤ 161/500000 := by
  have hc := presence_bounds eps winner a i t
  have hd := residual_post eps winner a ha hzero other hne ht hV
  unfold vd
  rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/10000),
    abs_of_nonneg hc.1]
  have hh := mul_le_mul hc.2 hd (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/10)
  nlinarith

theorem post_increment_bound (eps : ℝ) (winner : Fin 2) (a : ℝ≥0)
    (ha : (a : ℝ) ≤ 1) (hzero : a = 0 → winner = 0)
    (other : Fin 2) (hne : other ≠ winner) {t : ℝ}
    (ht : switchTime ≤ t) (ht2 : t ≤ switchTime + 2)
    (hV : ∀ s ∈ Icc switchTime t, ∀ i, |v eps winner a i s| ≤ 6) (i : Fin 2) :
    |v eps winner a i t-v eps winner a i switchTime| ≤ 161/250000 := by
  have hi := v_increment eps winner a i (by linarith [switchTime_ge_two]) ht
  rw [hi]
  have hh := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
    (f := vd eps winner a i) ht
  have hb := intervalIntegral.integral_mono_on (μ := volume) ht
    ((vd_continuous eps winner a i).abs.intervalIntegrable switchTime t)
    (intervalIntegrable_const (c := (161/500000:ℝ)))
    (fun s hs ↦ post_drift_bound eps winner a ha hzero other hne hs.1 (hV s hs) i)
  rw [intervalIntegral.integral_const] at hb
  simp only [smul_eq_mul] at hb
  exact hh.trans (by nlinarith)

/-- The value box closes by first contact. It is derived from the native
switch state and III; box membership is not a consumer premise. -/
theorem post_box (eps : ℝ) (winner : Fin 2) (a : ℝ≥0)
    (ha : (a : ℝ) ≤ 1) (hzero : a = 0 → winner = 0)
    (other : Fin 2) (hne : other ≠ winner) {t : ℝ}
    (ht : switchTime ≤ t) (ht2 : t ≤ switchTime + 2) (i : Fin 2) :
    |v eps winner a i t| ≤ 6 := by
  let C : C(HorizonTime 2,Fin 2 → ℝ) :=
    ⟨fun s j ↦ v eps winner a j (switchTime+s),by
      apply continuous_pi
      intro j
      exact (v_continuous eps winner a j).comp (continuous_const.add continuous_subtype_val)⟩
  have hz : ‖C ⟨0,by norm_num⟩‖ < 6 := by
    have hh : ‖C ⟨0,by norm_num⟩‖ ≤ (5001/1000:ℝ) := by
      apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
      intro j
      simpa only [C,ContinuousMap.coe_mk,add_zero,Real.norm_eq_abs] using
        switch_value_bound eps winner a ha hzero other hne j
    linarith
  by_contra hbad
  have hex : ∃ s, 6 ≤ ‖C s‖ := by
    refine ⟨⟨t-switchTime,by constructor <;> linarith⟩,?_⟩
    have hh := norm_le_pi_norm (C ⟨t-switchTime,by constructor <;> linarith⟩) i
    dsimp [C] at hh
    rw [show switchTime+(t-switchTime)=t by ring] at hh
    change 6 ≤ ‖fun j ↦ v eps winner a j (switchTime+(t-switchTime))‖
    rw [show switchTime+(t-switchTime)=t by ring]
    exact (not_le.mp hbad).le.trans hh
  obtain ⟨T,_,hTeq,hprefix⟩ := continuousPath_first_exit
    (by norm_num : (0:ℝ) ≤ 2) C hz hex
  have hp : ∀ s ∈ Icc switchTime (switchTime+(T:ℝ)), ∀ j,
      |v eps winner a j s| ≤ 6 := by
    intro s hs j
    let ss : HorizonTime 2 := ⟨s-switchTime,by
      constructor <;> linarith [hs.1,hs.2,T.property.2]⟩
    have hh := (norm_le_pi_norm (C ss) j).trans (hprefix ss (by
      change s-switchTime ≤ (T:ℝ)
      linarith [hs.2]))
    simpa only [C,ContinuousMap.coe_mk,ss,
      show switchTime+(s-switchTime)=s by ring,Real.norm_eq_abs] using hh
  have hstrict : ‖C T‖ < 6 := by
    have hb : ∀ j, ‖C T j‖ ≤ (5001/1000+161/250000:ℝ) := by
      intro j
      have hh := post_increment_bound eps winner a ha hzero other hne
        (show switchTime ≤ switchTime+(T:ℝ) by linarith [T.property.1])
        (show switchTime+(T:ℝ) ≤ switchTime + 2 by linarith [T.property.2]) hp j
      have hi := switch_value_bound eps winner a ha hzero other hne j
      have ht' := norm_le_norm_sub_add (v eps winner a j (switchTime+(T:ℝ)))
        (v eps winner a j switchTime)
      change |v eps winner a j (switchTime+(T:ℝ))| ≤ _
      simpa only [Real.norm_eq_abs,add_comm (161/250000:ℝ)] using
        ht'.trans (add_le_add hh hi)
    exact ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr hb).trans_lt (by norm_num)
  exact (ne_of_lt hstrict) hTeq

theorem post_move (eps : ℝ) (winner : Fin 2) (a : ℝ≥0)
    (ha : (a : ℝ) ≤ 1) (hzero : a = 0 → winner = 0)
    (other : Fin 2) (hne : other ≠ winner) {t : ℝ}
    (ht : switchTime ≤ t) (ht2 : t ≤ switchTime + 2) (i : Fin 2) :
    |v eps winner a i t-v eps winner a i switchTime| ≤ 161/250000 :=
  post_increment_bound eps winner a ha hzero other hne ht ht2
    (fun _ hs j ↦ post_box eps winner a ha hzero other hne hs.1 (hs.2.trans ht2) j) i

end
end MindFormal.A695LearningValue.Large
