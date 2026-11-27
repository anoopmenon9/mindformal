import MindFormal.Run.A910SearchReturns.CuePhases
set_option linter.style.header false
set_option linter.style.longLine false

/-! The two queries of the cue family, from 212 to 218, on the same
acquired links. A strong cue (κ = 1) brings the learned thought from below
the awareness bar 1/20000 at 212 to above it by 218. A weak cue (κ = 1/2500)
is itself aware by 218, yet leaves the thought below the bar throughout:
its normalized support through the pool stays below g, so the thought's
target is zero despite every link being at least 13/20000. -/

namespace MindFormal.A910SearchReturns
noncomputable section
open Set MeasureTheory MindFormal.CompanionNoisePilot
open scoped NNReal

variable {G : PhysicalGlobalData 2 1 Unit Unit} {κ b : ℝ}
variable (S : CueSetup G κ) (hn : CueNoise G b) (hb : b ≤ 1 / 10 ^ 7)
include S hn hb

/-- At the query's start both activities are below the awareness bar. -/
theorem CueSetup.query_entry (k : Fin 2) :
    mindActivity (G.state 212) k ≤ 112 / 10000000 := by
  have h := abs_le.mp (S.near hn k (t := 212) ⟨by norm_num, by norm_num⟩)
  have := S.blank_212 hn hb k
  linarith

/-- The strong cue: the cue's target is at least 49/100 on the query. -/
theorem CueSetup.strong_cue_target (hκ : κ = 1) {s : ℝ} (hs : s ∈ Ioo (212 : ℝ) 218) :
    49 / 100 ≤ G.target 0 s := by
  have hs' : s ∈ Icc (0 : ℝ) 218 := ⟨by linarith [hs.1], hs.2.le⟩
  obtain ⟨hW, hx, -⟩ := S.box_at hn hb hs'
  have hJ := S.J_bounds (s := s) (w := 1 / 200) hW (fun j ↦ (hx j).1)
  have h212 : ¬ s < 212 := not_lt.mpr hs.1.le
  have h200 : ¬ s < 200 := not_lt.mpr (by linarith [hs.1])
  have hu0 : cueSched κ s 0 = 1 := by simp [cueSched, h200, h212, hκ]
  have hu1 : cueSched κ s 1 = 0 := by simp [cueSched, h200, h212]
  have hsum : mindActivity (G.state s) 0 + mindActivity (G.state s) 1 ≤ 2 := by
    linarith [(hx 0).2, (hx 1).2]
  have hsum0 : 0 ≤ mindActivity (G.state s) 0 + mindActivity (G.state s) 1 := by
    linarith [(hx 0).1, (hx 1).1]
  have lo0 : 99 / 100 ≤ cueJ G κ s 0 := by have := (hJ 0).1; rw [hu0] at this; nlinarith
  have hi0 : cueJ G κ s 0 ≤ 101 / 100 := by have := (hJ 0).2; rw [hu0] at this; nlinarith
  have hi1 : cueJ G κ s 1 ≤ 1 / 100 := by have := (hJ 1).2; rw [hu1] at this; nlinarith
  rw [S.target_J hn hb 0 hs']
  refine le_trans ?_ (tgt_lower (J := cueJ G κ s) (i := 0) (a := 99 / 100) (S := 102 / 100)
    (by norm_num) lo0 (cueJ_nonneg s 0) (cueJ_nonneg s 1) (by linarith))
  norm_num

/-- The strong cue's activity is at least 93/200 from 215. -/
theorem CueSetup.strong_cue_activity (hκ : κ = 1) {t : ℝ} (ht : t ∈ Icc (215 : ℝ) 218) :
    93 / 200 ≤ mindActivity (G.state t) 0 := by
  have ht0 : 0 ≤ t := by linarith [ht.1]
  have h := (expConv_restart (x₀ := 0) (a := 212) (t := t) (L := 49 / 100) (U := 1)
    (by norm_num) (by linarith [ht.1]) (G.target_integrable 0 ht0)
    (fun w hw ↦ ⟨S.strong_cue_target hn hb hκ ⟨hw.1, lt_of_lt_of_le hw.2 ht.2⟩,
      S.tgt_le_one 0 w⟩)).1
  have hm212 : 0 ≤ expConv 1 0 (G.target 0) 212 := cue_M_nonneg 0 (by norm_num)
  have he : Real.exp (-(t - 212)) ≤ Real.exp (-3) := exp_neg_le_of_ge (by linarith [ht.1])
  have he3 := exp_neg_three_lt
  have hp := Real.exp_pos (-(t - 212))
  have hnear := abs_le.mp (S.near hn 0 ⟨ht0, ht.2⟩)
  change _ ≤ cueM G 0 t at h
  nlinarith [cue_b_nonneg hn]

/-- The learned thought's target under the strong cue is at least 9/100000 from 215. -/
theorem CueSetup.strong_thought_target (hκ : κ = 1) {s : ℝ} (hs : s ∈ Ioo (215 : ℝ) 218) :
    9 / 100000 ≤ G.target 1 s := by
  have hs' : s ∈ Icc (0 : ℝ) 218 := ⟨by linarith [hs.1], hs.2.le⟩
  obtain ⟨hW, hx, -⟩ := S.box_at hn hb hs'
  have hJ := S.J_bounds (s := s) (w := 1 / 200) hW (fun j ↦ (hx j).1)
  have h212 : ¬ s < 212 := not_lt.mpr (by linarith [hs.1])
  have h200 : ¬ s < 200 := not_lt.mpr (by linarith [hs.1])
  have hu0 : cueSched κ s 0 = 1 := by simp [cueSched, h200, h212, hκ]
  have hu1 : cueSched κ s 1 = 0 := by simp [cueSched, h200, h212]
  have hsum : mindActivity (G.state s) 0 + mindActivity (G.state s) 1 ≤ 2 := by
    linarith [(hx 0).2, (hx 1).2]
  have hsum0 : 0 ≤ mindActivity (G.state s) 0 + mindActivity (G.state s) 1 := by
    linarith [(hx 0).1, (hx 1).1]
  have hi0 : cueJ G κ s 0 ≤ 101 / 100 := by have := (hJ 0).2; rw [hu0] at this; nlinarith
  have hi1 : cueJ G κ s 1 ≤ 1 / 100 := by have := (hJ 1).2; rw [hu1] at this; nlinarith
  have hW10 := S.link_learned hn hb 1 0 (t := s) ⟨by linarith [hs.1], hs.2.le⟩
  have hW11 := S.link_learned hn hb 1 1 (t := s) ⟨by linarith [hs.1], hs.2.le⟩
  have hx0 := S.strong_cue_activity hn hb hκ (t := s) ⟨hs.1.le, hs.2.le⟩
  have lo1 : 3 / 10000 ≤ cueJ G κ s 1 := by
    unfold cueJ cuePred
    rw [hu1, zero_add]
    refine le_trans ?_ (le_max_left _ _)
    nlinarith [(hx 1).1]
  rw [S.target_J hn hb 1 hs']
  refine le_trans ?_ (tgt_lower (J := cueJ G κ s) (i := 1) (a := 3 / 10000) (S := 102 / 100)
    (by norm_num) lo1 (cueJ_nonneg s 0) (cueJ_nonneg s 1) (by linarith))
  norm_num

/-- The strong cue brings the learned thought above the bar: x₁(218) ≥ 1/12000. -/
theorem CueSetup.strong_recruits (hκ : κ = 1) :
    1 / 12000 ≤ mindActivity (G.state 218) 1 := by
  have h := (expConv_restart (x₀ := 0) (a := 215) (t := 218) (L := 9 / 100000) (U := 1)
    (by norm_num) (by norm_num) (G.target_integrable 1 (by norm_num))
    (fun w hw ↦ ⟨S.strong_thought_target hn hb hκ hw, S.tgt_le_one 1 w⟩)).1
  have hm : 0 ≤ expConv 1 0 (G.target 1) 215 := cue_M_nonneg 1 (by norm_num)
  have he3 := exp_neg_three_lt
  have hp := Real.exp_pos (-3)
  have hnear := abs_le.mp (S.near hn 1 (t := 218) ⟨by norm_num, le_rfl⟩)
  norm_num at h
  change _ ≤ cueM G 1 218 at h
  nlinarith [cue_b_nonneg hn]

/-- The weak cue: activity bounds on the query, first crude then refined. -/
theorem CueSetup.weak_activity (hκ : κ = 1 / 2500) (k : Fin 2) {t : ℝ}
    (ht : t ∈ Icc (212 : ℝ) 218) : mindActivity (G.state t) k ≤ 51 / 100000 := by
  have hentry (j : Fin 2) : cueM G j 212 ≤ 11 / 1000000 := S.blank_212 hn hb j
  have hu (s : ℝ) (hs : s ∈ Ioo (212 : ℝ) 218) (j : Fin 2) : cueSched κ s j ≤ 1 / 2500 := by
    have h212 : ¬ s < 212 := not_lt.mpr hs.1.le
    have h200 : ¬ s < 200 := not_lt.mpr (by linarith [hs.1])
    fin_cases j <;> simp [cueSched, h200, h212, hκ]
  -- a target bound from an activity bound on (212, t)
  have pass (X : ℝ) (hX : ∀ s ∈ Ioo (212 : ℝ) 218, ∀ j, mindActivity (G.state s) j ≤ X)
      (j : Fin 2) (s : ℝ) (hs : s ∈ Ioo (212 : ℝ) 218) :
      G.target j s ≤ 1 / 2500 + 1 / 200 * (2 * X) := by
    have hs' : s ∈ Icc (0 : ℝ) 218 := ⟨by linarith [hs.1], hs.2.le⟩
    obtain ⟨hW, hx, -⟩ := S.box_at hn hb hs'
    have hJ := S.J_bounds (s := s) (w := 1 / 200) hW (fun c ↦ (hx c).1)
    rw [S.target_J hn hb j hs']
    refine (tgt_le_own (by norm_num) (cueJ_nonneg s j) (cueJ_nonneg s 0) (cueJ_nonneg s 1)).trans ?_
    have := (hJ j).2
    have := hu s hs j
    nlinarith [hX s hs 0, hX s hs 1]
  have conv (U : ℝ) (hU : 11 / 1000000 ≤ U) (hT : ∀ j, ∀ s ∈ Ioo (212 : ℝ) 218, G.target j s ≤ U)
      (j : Fin 2) (s : ℝ) (hs : s ∈ Icc (212 : ℝ) 218) : mindActivity (G.state s) j ≤ U + 2 * b := by
    have := expConv_restart_max (x₀ := 0) (a := 212) (t := s) (U := U) (by norm_num) hs.1
      (G.target_integrable j (by linarith [hs.1])) (fun w _ ↦ cue_tgt_nonneg j w)
      (fun w hw ↦ hT j w ⟨hw.1, lt_of_lt_of_le hw.2 hs.2⟩)
    have hm : cueM G j s ≤ U := this.trans (max_le ((hentry j).trans hU) le_rfl)
    have := abs_le.mp (S.near hn j (t := s) ⟨by linarith [hs.1], hs.2⟩)
    linarith
  have hb0 := cue_b_nonneg hn
  have h1 : ∀ s ∈ Ioo (212 : ℝ) 218, ∀ j, mindActivity (G.state s) j ≤ 1 :=
    fun s hs j ↦ ((S.box_at hn hb ⟨by linarith [hs.1], hs.2.le⟩).2.1 j).2.le
  have h2 : ∀ s ∈ Ioo (212 : ℝ) 218, ∀ j, mindActivity (G.state s) j ≤ 21 / 2000 := by
    intro s hs j
    have := conv (1 / 2500 + 1 / 200 * (2 * 1)) (by norm_num) (fun j s hs ↦ pass 1 h1 j s hs) j s
      ⟨hs.1.le, hs.2.le⟩
    nlinarith
  have := conv (1 / 2500 + 1 / 200 * (2 * (21 / 2000))) (by norm_num)
    (fun j s hs ↦ pass (21 / 2000) h2 j s hs) k t ht
  nlinarith

/-- The weak cue leaves the learned thought below the bar throughout the query. -/
theorem CueSetup.weak_leaves_below (hκ : κ = 1 / 2500) {t : ℝ} (ht : t ∈ Icc (212 : ℝ) 218) :
    mindActivity (G.state t) 1 < 1 / 20000 := by
  have hzero (s : ℝ) (hs : s ∈ Ioo (212 : ℝ) 218) : G.target 1 s = 0 := by
    have hs' : s ∈ Icc (0 : ℝ) 218 := ⟨by linarith [hs.1], hs.2.le⟩
    obtain ⟨hW, hx, -⟩ := S.box_at hn hb hs'
    have hJ := S.J_bounds (s := s) (w := 1 / 200) hW (fun c ↦ (hx c).1)
    have hu1 : cueSched κ s 1 = 0 := by
      simp [cueSched, not_lt.mpr (show (200 : ℝ) ≤ s by linarith [hs.1]),
        not_lt.mpr hs.1.le]
    have hx0 := S.weak_activity hn hb hκ 0 (t := s) ⟨hs.1.le, hs.2.le⟩
    have hx1 := S.weak_activity hn hb hκ 1 (t := s) ⟨hs.1.le, hs.2.le⟩
    have hJ1 : cueJ G κ s 1 < 1 / 20000 := by
      have := (hJ 1).2; rw [hu1, zero_add] at this; nlinarith
    rw [S.target_J hn hb 1 hs']
    exact tgt_zero (cueJ_nonneg s 1) hJ1 (cueJ_nonneg s 0) (cueJ_nonneg s 1)
  have h := (expConv_restart (x₀ := 0) (a := 212) (t := t) (L := 0) (U := 0)
    (by norm_num) ht.1 (G.target_integrable 1 (by linarith [ht.1]))
    (fun w hw ↦ ⟨(hzero w ⟨hw.1, lt_of_lt_of_le hw.2 ht.2⟩).ge,
      (hzero w ⟨hw.1, lt_of_lt_of_le hw.2 ht.2⟩).le⟩)).2
  have h212 : expConv 1 0 (G.target 1) 212 ≤ 11 / 1000000 := S.blank_212 hn hb 1
  have h212' : 0 ≤ expConv 1 0 (G.target 1) 212 := cue_M_nonneg 1 (by norm_num)
  have he : Real.exp (-(t - 212)) ≤ 1 := exp_nonpos_le_one (by linarith [ht.1])
  have hp := Real.exp_pos (-(t - 212))
  have hnear := abs_le.mp (S.near hn 1 (t := t) ⟨by linarith [ht.1], ht.2⟩)
  simp only [zero_mul, add_zero] at h
  change cueM G 1 t ≤ _ at h
  nlinarith [cue_b_nonneg hn]

/-- The weak cue is itself aware by 218: x₀(218) ≥ 3/10000. -/
theorem CueSetup.weak_cue_aware (hκ : κ = 1 / 2500) :
    3 / 10000 ≤ mindActivity (G.state 218) 0 := by
  have htarget (s : ℝ) (hs : s ∈ Ioo (212 : ℝ) 218) : 33 / 100000 ≤ G.target 0 s := by
    have hs' : s ∈ Icc (0 : ℝ) 218 := ⟨by linarith [hs.1], hs.2.le⟩
    obtain ⟨hW, hx, -⟩ := S.box_at hn hb hs'
    have hJ := S.J_bounds (s := s) (w := 1 / 200) hW (fun c ↦ (hx c).1)
    have h212 : ¬ s < 212 := not_lt.mpr hs.1.le
    have h200 : ¬ s < 200 := not_lt.mpr (by linarith [hs.1])
    have hu0 : cueSched κ s 0 = 1 / 2500 := by simp [cueSched, h200, h212, hκ]
    have hu1 : cueSched κ s 1 = 0 := by simp [cueSched, h200, h212]
    have hx0 := S.weak_activity hn hb hκ 0 (t := s) ⟨hs.1.le, hs.2.le⟩
    have hx1 := S.weak_activity hn hb hκ 1 (t := s) ⟨hs.1.le, hs.2.le⟩
    have lo0 : 39 / 100000 ≤ cueJ G κ s 0 := by
      have := (hJ 0).1; rw [hu0] at this; nlinarith [(hx 0).1, (hx 1).1]
    have hi0 : cueJ G κ s 0 ≤ 51 / 100000 := by
      have := (hJ 0).2; rw [hu0] at this; nlinarith [(hx 0).1, (hx 1).1]
    have hi1 : cueJ G κ s 1 ≤ 1 / 100000 := by
      have := (hJ 1).2; rw [hu1] at this; nlinarith [(hx 0).1, (hx 1).1]
    rw [S.target_J hn hb 0 hs']
    refine le_trans ?_ (tgt_lower (J := cueJ G κ s) (i := 0) (a := 39 / 100000)
      (S := 52 / 100000) (by norm_num) lo0 (cueJ_nonneg s 0) (cueJ_nonneg s 1) (by linarith))
    norm_num
  have h := (expConv_restart (x₀ := 0) (a := 212) (t := 218) (L := 33 / 100000) (U := 1)
    (by norm_num) (by norm_num) (G.target_integrable 0 (by norm_num))
    (fun w hw ↦ ⟨htarget w hw, S.tgt_le_one 0 w⟩)).1
  have hm : 0 ≤ expConv 1 0 (G.target 0) 212 := cue_M_nonneg 0 (by norm_num)
  have he6 := exp_neg_six_lt
  have hp := Real.exp_pos (-6)
  have hnear := abs_le.mp (S.near hn 0 (t := 218) ⟨by norm_num, le_rfl⟩)
  norm_num at h
  change _ ≤ cueM G 0 218 at h
  nlinarith [cue_b_nonneg hn]

end
end MindFormal.A910SearchReturns
