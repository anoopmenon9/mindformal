import MindFormal.Run.A908NativePairs.PersistRun
set_option linter.style.header false

/-! The feasible two-item native cycle of 05.20 from the start values
(1, 7/4): the actual first IV search selects content 0 at zero (6/5+1 >
3/10+7/4); content 0 is refreshed on [0,1) while content 1 decays; at the
release ρ=1 the decayed gap is smaller than the value gap, so the actual
second search selects content 1, which is refreshed on [1,2) while content
0 decays. Both activities at D=2 obey the two-phase full-target bounds. -/

namespace MindFormal.A908NativePairs
noncomputable section
open Set MeasureTheory MindFormal.CompanionNoisePilot
open scoped NNReal

variable {G : PhysicalGlobalData 2 1 Unit Unit}

/-- exp(-1) to seven places. -/
theorem exp_neg_one_bounds : 36787 / 100000 < Real.exp (-1) ∧ Real.exp (-1) < 36788 / 100000 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  rw [Real.exp_neg]
  have hp := Real.exp_pos 1
  constructor
  · rw [lt_inv_comm₀ (by norm_num) hp]; linarith
  · rw [inv_lt_comm₀ hp (by norm_num)]; linarith

theorem exp_neg_two_eq : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by
  rw [← Real.exp_add]; norm_num

/-- The two-item cycle on one actual run from the start (1, 7/4). -/
theorem PersSetup.cycle (S : PersSetup G 1 (7 / 4)) (hn : PersNoise G) :
    ((G.native 2 true).search 0).event = some (0, 0) ∧
    ((G.native 2 true).search 1).event = some (1, 1) ∧
    (∀ t ∈ Ico (0 : ℝ) 1, G.pulse t 0 = 1 ∧ G.pulse t 1 = 0) ∧
    (∀ t ∈ Ico (1 : ℝ) 2, G.pulse t 1 = 1 ∧ G.pulse t 0 = 0) ∧
    Real.exp (-2) * (6 / 5) + ((1 / 2 + persSal 1 - 1 / 100) /
        (1 + (1 / 2 + persSal 1 - 1 / 100) + 3 / 1000) - 1 / 10) *
          (Real.exp (-1) - Real.exp (-2)) - 2 * (1 / 100000) ≤ mindActivity (G.state 2) 0 ∧
    mindActivity (G.state 2) 0 ≤ Real.exp (-2) * (6 / 5) + ((1 / 2 + persSal 1 + 1 / 100) /
        (1 + (1 / 2 + persSal 1 + 1 / 100)) - 1 / 10) *
          (Real.exp (-1) - Real.exp (-2)) + 2 * (1 / 100000) ∧
    Real.exp (-2) * (3 / 10) + ((1 / 2 + persSal (7 / 4) - 1 / 100) /
        (1 + (1 / 2 + persSal (7 / 4) - 1 / 100) + 3 / 1000) - 1 / 10) *
          (1 - Real.exp (-1)) - 2 * (1 / 100000) ≤ mindActivity (G.state 2) 1 ∧
    mindActivity (G.state 2) 1 ≤ Real.exp (-2) * (3 / 10) + ((1 / 2 + persSal (7 / 4) + 1 / 100) /
        (1 + (1 / 2 + persSal (7 / 4) + 1 / 100)) - 1 / 10) *
          (1 - Real.exp (-1)) + 2 * (1 / 100000) := by
  have hg := S.global hn
  have hs1 : persSal 1 = 1 / 2 := by norm_num [persSal]
  have hs74 : persSal (7 / 4) = 49 / 65 := by norm_num [persSal]
  have he1 := exp_neg_one_bounds
  -- the first event and its window
  have he0 : ((G.native 2 true).search 0).event = some (0, 0) := by
    apply native_first_at_zero G (by norm_num) 0
    · rw [S.guard, S.start]; norm_num [persStart, mindActivity, mindValue]
    · intro j hj _
      have : j = 1 := by fin_cases j <;> simp_all
      subst this
      rw [S.score, S.score, S.start]; norm_num [persStart, mindActivity, mindValue]
  have hp0 (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : G.pulse t 0 = 1 ∧ G.pulse t 1 = 0 := by
    have h := event_window_pulse (G.native 2 true) he0 ht.1 (by rw [S.focus_pause]; simpa
        using ht.2)
    have ht2 : t ∈ Icc (0 : ℝ) 2 := ⟨ht.1, by linarith [ht.2]⟩
    rw [physicalGlobal_native_focus_field G 2 t ht2 0, physicalGlobal_native_focus_field G 2 t ht2
        1]
    exact ⟨h.1, h.2 1 (by decide)⟩
  -- the bounds on the first phase
  have hT0a : ∀ s ∈ Ioo (0 : ℝ) 1,
      (1 / 2 + persSal 1 - 1 / 100) / (1 + (1 / 2 + persSal 1 - 1 / 100) + 3 / 1000) - 1 / 10 ≤
        G.target 0 s ∧
      G.target 0 s ≤ (1 / 2 + persSal 1 + 1 / 100) / (1 + (1 / 2 + persSal 1 + 1 / 100))
          - 1 / 10 := by
    intro s hs
    rw [S.target]
    have hB := (hg s ⟨hs.1.le, by linarith [hs.2]⟩).1
    have h := pers_target_on hB (show (0 : Fin 2) ≠ 1 by decide) (hp0 s ⟨hs.1.le, hs.2⟩).1
      (hp0 s ⟨hs.1.le, hs.2⟩).2
    simpa using h
  have hT1a : ∀ s ∈ Ioo (0 : ℝ) 1, (0 : ℝ) ≤ G.target 1 s ∧ G.target 1 s ≤ 0 := by
    intro s hs
    rw [S.target, pers_target_off (hg s ⟨hs.1.le, by linarith [hs.2]⟩).1 (hp0 s ⟨hs.1.le, hs.2⟩).2]
    exact ⟨le_rfl, le_rfl⟩
  -- activities at the release ρ=1
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have c0 := expConv_two_phase (x₀ := mindActivity (persStart 1 (7 / 4)) 0) (t₁ := 1) (t := 1)
    (L₂ := 0) (U₂ := 0) (by norm_num) le_rfl (G.target_integrable 0 (by norm_num)) hT0a
    (fun s hs ↦ absurd hs (by simp))
  have c1 := expConv_two_phase (x₀ := mindActivity (persStart 1 (7 / 4)) 1) (t₁ := 1) (t := 1)
    (L₂ := 0) (U₂ := 0) (by norm_num) le_rfl (G.target_integrable 1 (by norm_num)) hT1a
    (fun s hs ↦ absurd hs (by simp))
  rw [← S.conv] at c0 c1
  simp only [sub_self, neg_zero, Real.exp_zero, mul_zero, add_zero, persStart_x] at c0 c1
  norm_num [hs1] at c0 c1
  have a0 := abs_le.mp ((hg 1 h1).2 0).1
  have a1 := abs_le.mp ((hg 1 h1).2 1).1
  have hB1 := (hg 1 h1).1
  have hv0 := abs_le.mp (hB1.v 0)
  have hv1 := abs_le.mp (hB1.v 1)
  simp only [persStart_v] at hv0 hv1
  norm_num at hv0 hv1
  -- the second event, at the release ρ=1
  have he1' : ((G.native 2 true).search 1).event = some (0 + G.pause true, 1) := by
    apply next_event_dominant (G.native 2 true) he0 (by rw [S.focus_pause]; norm_num)
    · rw [S.focus_pause, zero_add, S.guard]
      apply le_min <;> linarith
    · intro j hj hjq
      have : j = 0 := by fin_cases j <;> simp_all
      subst this
      rw [S.focus_pause, zero_add, S.score, S.score]
      linarith
  have he1 : ((G.native 2 true).search 1).event = some (1, 1) := by
    rw [he1', S.focus_pause, zero_add]
  have hp1 (t : ℝ) (ht : t ∈ Ico (1 : ℝ) 2) : G.pulse t 1 = 1 ∧ G.pulse t 0 = 0 := by
    have h := event_window_pulse (G.native 2 true) he1 ht.1 (by rw [S.focus_pause]; linarith [ht.2])
    have ht2 : t ∈ Icc (0 : ℝ) 2 := ⟨by linarith [ht.1], ht.2.le⟩
    rw [physicalGlobal_native_focus_field G 2 t ht2 0, physicalGlobal_native_focus_field G 2 t ht2
        1]
    exact ⟨h.1, h.2 0 (by decide)⟩
  refine ⟨he0, he1, hp0, hp1, ?_⟩
  -- the second phase
  have hT0b : ∀ s ∈ Ioo (1 : ℝ) 2, (0 : ℝ) ≤ G.target 0 s ∧ G.target 0 s ≤ 0 := by
    intro s hs
    rw [S.target, pers_target_off (hg s ⟨by linarith [hs.1], hs.2.le⟩).1 (hp1 s ⟨hs.1.le, hs.2⟩).2]
    exact ⟨le_rfl, le_rfl⟩
  have hT1b : ∀ s ∈ Ioo (1 : ℝ) 2,
      (1 / 2 + persSal (7 / 4) - 1 / 100) / (1 + (1 / 2 + persSal (7 / 4) - 1 / 100) + 3 / 1000) -
          1 / 10 ≤ G.target 1 s ∧
      G.target 1 s ≤ (1 / 2 + persSal (7 / 4) + 1 / 100) / (1 + (1 / 2 + persSal (7 / 4)
          + 1 / 100)) -
          1 / 10 := by
    intro s hs
    rw [S.target]
    have hB := (hg s ⟨by linarith [hs.1], hs.2.le⟩).1
    have h := pers_target_on hB (show (1 : Fin 2) ≠ 0 by decide) (hp1 s ⟨hs.1.le, hs.2⟩).1
      (hp1 s ⟨hs.1.le, hs.2⟩).2
    simpa using h
  have d0 := expConv_two_phase (x₀ := mindActivity (persStart 1 (7 / 4)) 0) (t₁ := 1) (t := 2)
    (by norm_num) (by norm_num) (G.target_integrable 0 (by norm_num)) hT0a hT0b
  have d1 := expConv_two_phase (x₀ := mindActivity (persStart 1 (7 / 4)) 1) (t₁ := 1) (t := 2)
    (by norm_num) (by norm_num) (G.target_integrable 1 (by norm_num)) hT1a hT1b
  rw [← S.conv] at d0 d1
  have h2 : (2 : ℝ) ∈ Icc (0 : ℝ) 2 := ⟨by norm_num, le_rfl⟩
  have b0 := abs_le.mp ((hg 2 h2).2 0).1
  have b1 := abs_le.mp ((hg 2 h2).2 1).1
  simp only [persStart_x] at d0 d1
  norm_num at d0 d1
  norm_num
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

end
end MindFormal.A908NativePairs
