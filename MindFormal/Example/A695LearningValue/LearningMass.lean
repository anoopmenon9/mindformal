import MindFormal.Example.A695LearningValue.LearningBlank

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.LearningLeading
noncomputable section
open Set MeasureTheory A595Carried A595Carried.Omission

variable {N : ℕ}

theorem input_integrable (D : Display N) (i : Fin N) (a b : ℝ) :
    IntervalIntegrable (fun s ↦ D.input s i) volume a b := by
  apply intervalIntegrable_iff.mpr
  apply Measure.integrableOn_of_bounded (M := 1) (by simp)
    ((measurable_pi_apply i).comp D.measurable).aestronglyMeasurable
  exact .of_forall fun s ↦ by
    change ‖D.input s i‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (D.bounds s i).1]
    exact (D.bounds s i).2

theorem base_mass (D : Display N) {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    (∫ s in (0 : ℝ)..t,baseR D i s) ≤ ∫ s in (0 : ℝ)..t,baseTarget D i s := by
  have hT := baseTarget_integrable D i 0 t
  have hx := baseX_integrable D i ht
  have hr : IntervalIntegrable (baseR D i) volume 0 t :=
    (baseR_continuousOn D i ht).intervalIntegrable_of_Icc ht
  have heX := (expConv_integral (ν := 1) (x₀ := 0) ht hT).2 0 t le_rfl ht le_rfl
  have heR := (expConv_integral (ν := 1) (x₀ := 0) ht hx).2 0 t le_rfl ht le_rfl
  rw [expConv_zero] at heX heR
  change baseX D i t-0=∫ s in (0 : ℝ)..t,1*(baseTarget D i s-baseX D i s) at heX
  change baseR D i t-0=∫ s in (0 : ℝ)..t,1*(baseX D i s-baseR D i s) at heR
  simp only [one_mul,sub_zero,intervalIntegral.integral_sub hT hx] at heX
  simp only [one_mul,sub_zero,intervalIntegral.integral_sub hx hr] at heR
  have hb := base_bounds D i ht
  linarith [hb.1.1,hb.2.1]

theorem input_mass (D : Display N) {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (hu : ∀ s ∈ Ioc a t, D.input s = 0) (i : Fin N) :
    (∫ s in (0 : ℝ)..t,D.input s i) ≤ a := by
  have hi (b c : ℝ) := input_integrable D i b c
  have hz : (∫ s in a..t,D.input s i)=0 := by
    apply intervalIntegral.integral_zero_ae
    filter_upwards [] with s hs
    rw [uIoc_of_le hat] at hs
    rw [hu s hs]
    rfl
  have hs := (intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a t)).symm
  rw [hs,hz,add_zero]
  have hb := intervalIntegral.integral_mono_on (μ := volume) ha (hi 0 a)
    (intervalIntegrable_const (c := (1 : ℝ))) (fun s _ ↦ (D.bounds s i).2)
  simpa using hb

theorem baseTarget_mass (D : Display N) {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (hu : ∀ s ∈ Ioc a t, D.input s = 0) (i : Fin N) :
    (∫ s in (0 : ℝ)..t,baseTarget D i s) ≤ a := by
  have hz : (∫ s in a..t,baseTarget D i s)=0 := by
    apply intervalIntegral.integral_zero_ae
    filter_upwards [] with s hs
    rw [uIoc_of_le hat] at hs
    unfold baseTarget
    rw [hu s hs]
    simp [normalizedTarget,pool]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (baseTarget_integrable D i 0 a) (baseTarget_integrable D i a t),hz,add_zero]
  have hh := intervalIntegral.integral_mono_on (μ := volume) ha
    (baseTarget_integrable D i 0 a) (intervalIntegrable_const (c := (1 : ℝ)))
    (fun s _ ↦ (baseTarget_bounds D i s).2)
  simpa using hh

theorem blank_activity_mass (P : Parameters) (D : Display N)
    {a t K : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (hK : 0 ≤ K) (hhalf : N * K ≤ 1 / 2)
    (hu : ∀ s ∈ Ioc a t, D.input s = 0)
    (hw : ∀ s ∈ Icc a t, ∀ i j,
      |mindRelation ((reference P D).state s) i j| ≤ K) (i : Fin N) :
    (∫ s in a..t,mindActivity ((reference P D).state s) i) ≤ 2 := by
  have hx : Continuous (fun s ↦ mindActivity ((reference P D).state s) i) := by
    exact (continuous_apply _).comp (reference P D).state.continuous
  have he : Continuous (fun s : ℝ ↦ Real.exp (-(s-a)/2)) := by fun_prop
  have hb := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) hat
    (hx.intervalIntegrable a t) (he.intervalIntegrable a t) (by
      intro s hs
      have hh := reference_blank_decay P D ha hs.1.le hK (by linarith)
        (fun u hu' ↦ hu u ⟨hu'.1,hu'.2.trans hs.2.le⟩)
        (fun u hu' ↦ hw u ⟨hu'.1.le,hu'.2.trans hs.2.le⟩) i
      exact hh.trans (Real.exp_le_exp.mpr (by
        nlinarith [mul_nonneg (sub_nonneg.mpr hhalf) (sub_nonneg.mpr hs.1.le)])))
  have hd (s : ℝ) : HasDerivAt (fun u : ℝ ↦ -2*Real.exp (-(u-a)/2))
      (Real.exp (-(s-a)/2)) s := by
    convert ((((hasDerivAt_id s).sub_const a).neg.div_const 2).exp).const_mul (-2) using 1
    · rfl
    · simp only [id_eq,Pi.neg_apply]
      ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    (he.intervalIntegrable a t)
  rw [hi] at hb
  norm_num at hb
  nlinarith [Real.exp_pos ((a-t)/2)]

theorem reference_activity_mass (P : Parameters) (D : Display N)
    {a t K : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (hK : 0 ≤ K) (hhalf : N * K ≤ 1 / 2)
    (hu : ∀ s ∈ Ioc a t, D.input s = 0)
    (hw : ∀ s ∈ Icc a t, ∀ i j,
      |mindRelation ((reference P D).state s) i j| ≤ K) (i : Fin N) :
    (∫ s in (0 : ℝ)..t,mindActivity ((reference P D).state s) i) ≤ a+2 := by
  have hx : Continuous (fun s ↦ mindActivity ((reference P D).state s) i) := by
    exact (continuous_apply _).comp (reference P D).state.continuous
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hx.intervalIntegrable 0 a) (hx.intervalIntegrable a t)]
  have h1 := intervalIntegral.integral_mono_on (μ := volume) ha
    (hx.intervalIntegrable 0 a) (intervalIntegrable_const (c := (1 : ℝ))) (by
      intro s hs
      exact ((reference_caps P D s hs.1).1 i).2.trans (by nlinarith [sq_nonneg P.m]))
  have h2 := blank_activity_mass P D ha hat hK hhalf hu hw i
  norm_num at h1
  linarith

end
end MindFormal.A695LearningValue.LearningLeading
