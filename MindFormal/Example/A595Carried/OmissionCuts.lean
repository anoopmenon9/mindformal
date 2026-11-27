import MindFormal.Example.A595Carried.OmissionAcquisition

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried.Omission
noncomputable section
open Set MeasureTheory

variable {N : ℕ} (P : Parameters) (D : Display N)

theorem reference_activity_restart {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (i : Fin N) :
    mindActivity ((reference P D).state (a+t)) i=
      expConv 1 (mindActivity ((reference P D).state a) i)
        (fun s ↦ (reference P D).target i (a+s)) t := by
  have hia := (reference P D).target_integrable i ha
  have hiat := ((reference P D).target_integrable i (add_nonneg ha ht)).mono_set (by
    rw [uIcc_of_le (le_add_of_nonneg_right ht),uIcc_of_le (add_nonneg ha ht)]
    exact Icc_subset_Icc ha le_rfl)
  rw [reference_activity_conv P D (add_nonneg ha ht) i,
    expConv_restart _ hia hiat,← reference_activity_conv P D ha i]

theorem reference_trace_restart {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (i : Fin N) :
    mindTrace ((reference P D).state (a+t)) i ()=
      expConv 1 (mindTrace ((reference P D).state a) i ())
        (fun s ↦ mindActivity ((reference P D).state (a+s)) i) t := by
  have hc : Continuous (fun s ↦ mindActivity ((reference P D).state s) i) :=
    (continuous_apply _).comp (reference P D).state.continuous
  rw [reference_trace_conv P D (add_nonneg ha ht) i,
    expConv_restart _ (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a (a+t)),
    ← reference_trace_conv P D ha i]

/-- A long blank suppresses both the activity and its carried D4 trace.
The positive trained row continues to write throughout the blank. -/
theorem reference_blank_tail {a t K : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hK : 0 ≤ K) (hNK : N * K ≤ 1 / 4)
    (hu : ∀ s ∈ Ioc a (a + t), D.input s = 0)
    (hw : ∀ s ∈ Ioc a (a + t), ∀ i j,
      |mindRelation ((reference P D).state s) i j| ≤ K) (i : Fin N) :
    mindActivity ((reference P D).state (a+t)) i ≤ Real.exp (-(3/4)*t) ∧
      mindTrace ((reference P D).state (a+t)) i () ≤ (1+t)*Real.exp (-(3/4)*t) := by
  have hx (s : ℝ) (hs : s ∈ Icc 0 t) :
      mindActivity ((reference P D).state (a+s)) i ≤ Real.exp (-(3/4)*s) := by
    have hh := reference_blank_decay P D ha (le_add_of_nonneg_right hs.1) hK
      (by linarith : N*K < 1)
      (fun z hz ↦ hu z ⟨hz.1,hz.2.trans (by linarith [hs.2])⟩)
      (fun z hz ↦ hw z ⟨hz.1,hz.2.trans (by linarith [hs.2])⟩) i
    simp only [add_sub_cancel_left] at hh
    exact hh.trans (Real.exp_le_exp.mpr (by nlinarith [hs.1]))
  refine ⟨hx t ⟨ht,le_rfl⟩,?_⟩
  rw [reference_trace_restart P D ha ht i,expConv_eq]
  simp only [one_mul,neg_one_mul]
  have hxc : Continuous (fun s ↦ mindActivity ((reference P D).state (a+s)) i) := by
    exact (continuous_apply _).comp
      ((reference P D).state.continuous.comp (continuous_const.add continuous_id))
  have hm : (∫ s in (0:ℝ)..t,Real.exp (-(t-s))*
      mindActivity ((reference P D).state (a+s)) i) ≤ t*Real.exp (-(3/4)*t) := by
    have hec : Continuous (fun s : ℝ ↦ Real.exp (-(t-s))) := by fun_prop
    have hh : (∫ s in (0:ℝ)..t,Real.exp (-(t-s))*
        mindActivity ((reference P D).state (a+s)) i) ≤
        ∫ _ in (0:ℝ)..t,Real.exp (-(3/4)*t) :=
      intervalIntegral.integral_mono_on (μ := volume) ht
      ((hec.mul hxc).intervalIntegrable 0 t) intervalIntegrable_const (by
        intro s hs
        have hp := mul_le_mul_of_nonneg_left (hx s hs) (Real.exp_pos (-(t-s))).le
        rw [← Real.exp_add] at hp
        have he : Real.exp (-(t-s)+-(3/4)*s) ≤ Real.exp (-(3/4)*t) :=
          Real.exp_le_exp.mpr (by linarith [hs.2])
        exact hp.trans he)
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] using hh
  have hr := ((reference_caps P D a ha).2 i).2
  have hh := mul_le_mul_of_nonneg_left hr (Real.exp_pos (-t)).le
  have he : Real.exp (-t) ≤ Real.exp (-(3/4)*t) :=
    Real.exp_le_exp.mpr (by linarith)
  nlinarith

end
end MindFormal.A595Carried.Omission
