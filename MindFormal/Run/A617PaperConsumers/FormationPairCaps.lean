import MindFormal.Run.A617PaperConsumers.FormationQuietKernel

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- A target-sum cap propagates through the original two reflected
activity convolutions. Both innovation endpoints are paid at the cut. -/
theorem activity_pair_cap_from (P : PhysicalGlobalData 6 2 Unit Unit)
    {a t b c : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (hν : P.data.activity.ν = 100)
    (hb : ∀ s ∈ Icc (0 : ℝ) t, ∀ i, |P.driver s.toNNReal (.inr (.inl i))| ≤ b)
    (hstart : P.x a 0 + P.x a 1 ≤ c)
    (hT : ∀ s ∈ Ioo a t, P.target 0 s + P.target 1 s ≤ c) :
    P.x t 0 + P.x t 1 ≤ c + 8 * b := by
  let m0 := P.targetConv 0
  let m1 := P.targetConv 1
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
  have hnear (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) :
      |P.x s 0 - m0 s| ≤ 2 * b ∧ |P.x s 1 - m1 s| ≤ 2 * b :=
    ⟨P.activity_near_targetConv 0 (fun r hr ↦ hb r hr 0) s hs,
      P.activity_near_targetConv 1 (fun r hr ↦ hb r hr 1) s hs⟩
  let D : ℝ → ℝ := fun s ↦ 100 * (P.target 0 s - m0 s) + 100 * (P.target 1 s - m1 s)
  have hD : IntervalIntegrable D volume a t :=
    ((hTi0.sub hi0).const_mul 100).add ((hTi1.sub hi1).const_mul 100)
  have hw0 : m0 a + m1 a - (c + 4 * b) ≤ 0 := by
    have hn := hnear a ⟨ha, hat⟩
    linarith only [hstart, (abs_le.mp hn.1).1, (abs_le.mp hn.2).1]
  have hh := barrier_upper_open_le (b := 0) hat
    (fun s ↦ m0 s + m1 s - (c + 4 * b)) D (fun _ ↦ 0) (fun _ ↦ 0)
    ((hc0.add hc1).sub continuousOn_const) hD intervalIntegrable_const
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ by simp) ?_ ?_ hw0
  · have hn := hnear t ⟨ha.trans hat, le_rfl⟩
    simp only [intervalIntegral.integral_zero, mul_zero, zero_add] at hh
    linarith only [hh, (abs_le.mp hn.1).2, (abs_le.mp hn.2).2]
  · intro r hr _
    have hsubr : uIcc r t ⊆ uIcc a t := by
      rw [uIcc_of_le hr.2, uIcc_of_le hat]
      exact Icc_subset_Icc hr.1 le_rfl
    have hd0 := (hTi0.sub hi0).const_mul 100
    have hd1 := (hTi1.sub hi1).const_mul 100
    have he0 := h0.2 r t (ha.trans hr.1) hr.2 le_rfl
    have he1 := h1.2 r t (ha.trans hr.1) hr.2 le_rfl
    change m0 t - m0 r = ∫ s in r..t, P.data.activity.ν * (P.target 0 s - m0 s) at he0
    change m1 t - m1 r = ∫ s in r..t, P.data.activity.ν * (P.target 1 s - m1 s) at he1
    rw [hν] at he0 he1
    dsimp only [D]
    rw [intervalIntegral.integral_add (hd0.mono_set hsubr) (hd1.mono_set hsubr)]
    simp only [sub_self, add_zero]
    linarith only [he0, he1]
  · intro s hs hpos
    have hb0 : 0 ≤ b := by
      have hh := hb a ⟨ha, hat⟩ 0
      exact (abs_nonneg _).trans hh
    have ht' := hT s hs
    dsimp only [D] at hpos ⊢
    linarith only [ht', hpos, hb0]

end
end MindFormal.A617PaperConsumers.Formation
