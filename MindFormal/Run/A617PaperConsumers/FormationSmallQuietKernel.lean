import MindFormal.Tools.A617PaperConsumers.FormationBarrier
import MindFormal.Run.RetellingSeparation.ActivityIntegral
import MindFormal.Run.ActualWriting

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- A complete quiet dose estimate for the continuing reflected path.
Only the original activity innovation is bounded. Calendar endpoint values
of the targets do not enter the integral comparison. -/
theorem small_quiet_activity_dose (P : PhysicalGlobalData 6 2 Unit Unit)
    {a t b : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (hν : P.data.activity.ν = 100)
    (hb : ∀ s ∈ Icc (0 : ℝ) t, ∀ i, |P.driver s.toNNReal (.inr (.inl i))| ≤ b)
    (hT : ∀ s ∈ Ioo a t,
      P.target 0 s + P.target 1 s ≤ 68 / 100 * (P.x s 0 + P.x s 1)) :
    (32 / 100) * (∫ s in a..t, P.x s 0 + P.x s 1) ≤
      (P.x a 0 + P.x a 1 + 4 * b) / 100 + 4 * b * (t - a) := by
  have hi0 : IntervalIntegrable (fun s ↦ P.x s 0) volume a t := by
    exact (by unfold PhysicalGlobalData.x mindActivity; fun_prop :
      Continuous fun s ↦ P.x s 0).intervalIntegrable a t
  have hi1 : IntervalIntegrable (fun s ↦ P.x s 1) volume a t := by
    exact (by unfold PhysicalGlobalData.x mindActivity; fun_prop :
      Continuous fun s ↦ P.x s 1).intervalIntegrable a t
  have hTi0 := (P.target_integrable 0 (ha.trans hat)).mono_set
    (show uIcc a t ⊆ uIcc 0 t by
      rw [uIcc_of_le hat, uIcc_of_le (ha.trans hat)]
      exact Icc_subset_Icc ha le_rfl)
  have hTi1 := (P.target_integrable 1 (ha.trans hat)).mono_set
    (show uIcc a t ⊆ uIcc 0 t by
      rw [uIcc_of_le hat, uIcc_of_le (ha.trans hat)]
      exact Icc_subset_Icc ha le_rfl)
  have h0 := RetellingSeparation.activity_integral_bound P 0 ha hat (fun s hs ↦ hb s hs 0)
  have h1 := RetellingSeparation.activity_integral_bound P 1 ha hat (fun s hs ↦ hb s hs 1)
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) hat
    (hTi0.add hTi1) ((hi0.add hi1).const_mul (68 / 100)) hT
  rw [intervalIntegral.integral_add hTi0 hTi1,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hi0 hi1] at hmono
  rw [intervalIntegral.integral_add hi0 hi1]
  rw [hν] at h0 h1
  change (∫ s in a..t, P.x s 0) ≤ (P.x a 0 + 2 * b) / 100 +
    (∫ s in a..t, P.target 0 s) + 2 * b * (t - a) at h0
  change (∫ s in a..t, P.x s 1) ≤ (P.x a 1 + 2 * b) / 100 +
    (∫ s in a..t, P.target 1 s) + 2 * b * (t - a) at h1
  linarith only [h0, h1, hmono]

/-- Uniform decay of the actual A/B activity sum during quiet time.
The bound includes the original convolution before the phase cut. -/
theorem small_quiet_activity_decay (P : PhysicalGlobalData 6 2 Unit Unit)
    {a t b : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (hb0 : 0 ≤ b)
    (hν : P.data.activity.ν = 100)
    (hb : ∀ s ∈ Icc (0 : ℝ) t, ∀ i, |P.driver s.toNNReal (.inr (.inl i))| ≤ b)
    (hT : ∀ s ∈ Ioo a t,
      P.target 0 s + P.target 1 s ≤ 68 / 100 * (P.x s 0 + P.x s 1)) :
    P.x t 0 + P.x t 1 ≤
      (P.x a 0 + P.x a 1 + 4 * b) * Real.exp (-32 * (t - a)) + (25 / 2) * b := by
  let m0 := P.targetConv 0
  let m1 := P.targetConv 1
  let A := P.x a 0 + P.x a 1 + 4 * b
  let y : ℝ → ℝ := fun s ↦ A * Real.exp (-32 * (s - a)) + (17 / 2) * b
  have h0 := expConv_integral (ν := P.data.activity.ν)
    (x₀ := mindActivity (P.state 0) 0) (ha.trans hat) (P.target_integrable 0 (ha.trans hat))
  have h1 := expConv_integral (ν := P.data.activity.ν)
    (x₀ := mindActivity (P.state 0) 1) (ha.trans hat) (P.target_integrable 1 (ha.trans hat))
  have hsub : uIcc a t ⊆ uIcc 0 t := by
    rw [uIcc_of_le hat, uIcc_of_le (ha.trans hat)]
    exact Icc_subset_Icc ha le_rfl
  have hc0 : ContinuousOn m0 (Icc a t) := by
    change ContinuousOn (expConv P.data.activity.ν (mindActivity (P.state 0) 0)
      (P.target 0)) (Icc a t)
    simpa only [uIcc_of_le hat] using (h0.1.mono hsub).continuousOn
  have hc1 : ContinuousOn m1 (Icc a t) := by
    change ContinuousOn (expConv P.data.activity.ν (mindActivity (P.state 0) 1)
      (P.target 1)) (Icc a t)
    simpa only [uIcc_of_le hat] using (h1.1.mono hsub).continuousOn
  have hi0 : IntervalIntegrable m0 volume a t := hc0.intervalIntegrable_of_Icc hat
  have hi1 : IntervalIntegrable m1 volume a t := hc1.intervalIntegrable_of_Icc hat
  have hTi0 := (P.target_integrable 0 (ha.trans hat)).mono_set hsub
  have hTi1 := (P.target_integrable 1 (ha.trans hat)).mono_set hsub
  have hyc : Continuous y := by dsimp [y]; fun_prop
  have hyd (s : ℝ) : HasDerivAt y (-32 * A * Real.exp (-32 * (s - a))) s := by
    convert (((((hasDerivAt_id s).sub_const a).const_mul (-32)).exp).const_mul A).add_const
      ((17 / 2) * b) using 1
    all_goals dsimp [y]
    all_goals ring
  have hnear (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) :
      |P.x s 0 - m0 s| ≤ 2 * b ∧ |P.x s 1 - m1 s| ≤ 2 * b :=
    ⟨P.activity_near_targetConv 0 (fun r hr ↦ hb r hr 0) s hs,
      P.activity_near_targetConv 1 (fun r hr ↦ hb r hr 1) s hs⟩
  let D : ℝ → ℝ := fun s ↦ 100 * (P.target 0 s - m0 s) + 100 * (P.target 1 s - m1 s) -
    (-32 * A * Real.exp (-32 * (s - a)))
  have hD : IntervalIntegrable D volume a t :=
    (((hTi0.sub hi0).const_mul 100).add ((hTi1.sub hi1).const_mul 100)).sub
      ((by fun_prop : Continuous fun s ↦ -32 * A * Real.exp (-32 * (s - a))).intervalIntegrable a t)
  have hw0 : m0 a + m1 a - y a ≤ 0 := by
    have hn := hnear a ⟨ha, hat⟩
    dsimp only [y, A]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
    linarith only [(abs_le.mp hn.1).1, (abs_le.mp hn.2).1, hb0]
  have hh := barrier_upper_open_le (b := 0) hat
    (fun s ↦ m0 s + m1 s - y s) D (fun _ ↦ 0) (fun _ ↦ 0)
    ((hc0.add hc1).sub hyc.continuousOn) hD intervalIntegrable_const
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ by simp) ?_ ?_ hw0
  · have hn := hnear t ⟨ha.trans hat, le_rfl⟩
    simp only [intervalIntegral.integral_zero, mul_zero, zero_add] at hh
    dsimp only [y] at hh
    dsimp only [A] at hh
    linarith only [hh, (abs_le.mp hn.1).2, (abs_le.mp hn.2).2]
  · intro r hr _
    have hsubr : uIcc r t ⊆ uIcc a t := by
      rw [uIcc_of_le hr.2, uIcc_of_le hat]
      exact Icc_subset_Icc hr.1 le_rfl
    have hd0 := (hTi0.sub hi0).const_mul 100
    have hd1 := (hTi1.sub hi1).const_mul 100
    have hdy : IntervalIntegrable (fun s ↦ -32 * A * Real.exp (-32 * (s - a))) volume r t :=
      (by fun_prop : Continuous fun s ↦ -32 * A * Real.exp (-32 * (s - a))).intervalIntegrable r t
    have he0 := h0.2 r t (ha.trans hr.1) hr.2 le_rfl
    have he1 := h1.2 r t (ha.trans hr.1) hr.2 le_rfl
    change m0 t - m0 r = ∫ s in r..t, P.data.activity.ν * (P.target 0 s - m0 s) at he0
    change m1 t - m1 r = ∫ s in r..t, P.data.activity.ν * (P.target 1 s - m1 s) at he1
    rw [hν] at he0 he1
    have hey := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hyd s) hdy
    dsimp only [D]
    rw [intervalIntegral.integral_sub (((hd0.add hd1).mono_set hsubr)) hdy,
      intervalIntegral.integral_add (hd0.mono_set hsubr) (hd1.mono_set hsubr), hey]
    simp only [sub_self, add_zero]
    linarith only [he0, he1]
  · intro s hs hpos
    have hn := hnear s ⟨ha.trans hs.1.le, hs.2.le⟩
    have hT' := hT s hs
    dsimp only [D, y] at hpos ⊢
    linarith only [hT', (abs_le.mp hn.1).2, (abs_le.mp hn.2).2, hpos]

end
end MindFormal.A617PaperConsumers.Formation
