import MindFormal.Run.A910SearchReturns.SeedPhases
set_option linter.style.header false
set_option linter.style.longLine false

/-! The seed run after the seed: the blank clears both activities below the
awareness bar by 218 (the raw crossing does not persist), and the cue alone
then brings the thought above the bar by 224 through the links it wrote. -/

namespace MindFormal.A910SearchReturns
noncomputable section
open Set MeasureTheory MindFormal.CompanionNoisePilot
open scoped NNReal

theorem seed_h224 : (224 : ℝ) ∈ Icc (200 : ℝ) 224 := ⟨by norm_num, le_rfl⟩

variable {G : PhysicalGlobalData 2 1 Unit Unit} {b : ℝ}
variable (S : SeedSetup G) (hn : SeedNoise G 224 b) (hb : b ≤ 2 / 10 ^ 7)
include S hn hb

theorem SeedSetup.blank_target (i : Fin 2) {s : ℝ} (hs : s ∈ Ioo (200 : ℝ) 218) :
    G.target i s + seedAdd i s ≤ 1 / 200 * (mindActivity (G.state s) 0 +
      mindActivity (G.state s) 1) := by
  have hs' : s ∈ Icc (0 : ℝ) 224 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨hW, hx, hq, -⟩ := S.at hn hb seed_h224 hs'
  have hJ := seed_J_bounds (s := s) (w := 1 / 200) hW (fun j ↦ (hx j).1)
  have hu : seedSched s i = 0 := by
    simp [seedSched, not_lt.mpr hs.1.le, hs.2]
  rw [S.target_J i hs'.1 hq, seedAdd_after hs.1, add_zero]
  have := (hJ i).2
  rw [hu, zero_add] at this
  exact (tgt_le_own (by norm_num) (seedJ_nonneg s i) (seedJ_nonneg s 0) (seedJ_nonneg s 1)).trans
    this

theorem SeedSetup.M_200 (i : Fin 2) : seedM G i 200 ≤ 19 / 25 := by
  have h := expConv_bounds (ν := 1) (x₀ := 0) (M := 19 / 25) one_pos (by norm_num : (0 : ℝ) ≤ 200)
    le_rfl ((G.target_integrable i (by norm_num)).add (seedAdd_integrable i 0 200))
    (fun w _ ↦ add_nonneg (G.target_bounds i w).1 (seedAdd_nonneg i w))
    (fun w hw ↦ by
      have hw' : w ∈ Icc (0 : ℝ) 224 := ⟨hw.1, by linarith [hw.2]⟩
      obtain ⟨hW, hx, hq, -⟩ := S.at hn hb seed_h224 hw'
      have hsm := S.target_small hw'.1 hq hW (fun i ↦ (hx i).2)
      have ha := seedAdd_le i w
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, seedAdd_cue] at *; linarith [hsm.1]
      · simp only [Fin.mk_one, Fin.isValue] at *; linarith [hsm.2])
  exact h.2.trans (max_le (by norm_num) le_rfl)

theorem SeedSetup.blank_small (i : Fin 2) {s : ℝ} (hs : s ∈ Ioo (200 : ℝ) 218) :
    G.target i s + seedAdd i s ≤ 9 / 1000 := by
  have hs' : s ∈ Icc (0 : ℝ) 224 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hx := (S.at hn hb seed_h224 hs').2.1
  have := S.blank_target hn hb i hs
  nlinarith [(hx 0).2, (hx 1).2]

theorem SeedSetup.M_206 (i : Fin 2) : seedM G i 206 ≤ 109 / 10000 := by
  have h := (expConv_restart (x₀ := 0) (a := 200) (t := 206) (L := 0) (U := 9 / 1000)
    (by norm_num) (by norm_num) ((G.target_integrable i (by norm_num)).add
      (seedAdd_integrable i 0 206))
    (fun w hw ↦ ⟨add_nonneg (G.target_bounds i w).1 (seedAdd_nonneg i w),
      S.blank_small hn hb i ⟨hw.1, by linarith [hw.2]⟩⟩)).2
  have h200 : expConv 1 0 (fun x ↦ G.target i x + seedAdd i x) 200 ≤ 19 / 25 := S.M_200 hn hb i
  have he := exp_neg_six_lt
  have hp := Real.exp_pos (-6)
  norm_num at h
  change seedM G i 206 ≤ _ at h
  nlinarith

theorem SeedSetup.M_mid1 (i : Fin 2) {t : ℝ} (ht : t ∈ Icc (206 : ℝ) 218) :
    seedM G i t ≤ 109 / 10000 := by
  have := expConv_restart_max (x₀ := 0) (a := 206) (t := t) (U := 9 / 1000) (by norm_num) ht.1
    ((G.target_integrable i (by linarith [ht.1])).add (seedAdd_integrable i 0 t))
    (fun w _ ↦ add_nonneg (G.target_bounds i w).1 (seedAdd_nonneg i w))
    (fun w hw ↦ S.blank_small hn hb i ⟨by linarith [hw.1], lt_of_lt_of_le hw.2 ht.2⟩)
  exact this.trans (max_le (S.M_206 hn hb i) (by norm_num))

theorem SeedSetup.x_mid1 (i : Fin 2) {t : ℝ} (ht : t ∈ Icc (206 : ℝ) 218) :
    mindActivity (G.state t) i ≤ 11 / 1000 := by
  have hnear := abs_le.mp (S.near hn i (t := t) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have := S.M_mid1 hn hb i ht
  linarith [seed_b_nonneg hn (by norm_num)]

theorem SeedSetup.blank_tiny (i : Fin 2) {s : ℝ} (hs : s ∈ Ioo (206 : ℝ) 218) :
    G.target i s + seedAdd i s ≤ 11 / 100000 := by
  have := S.blank_target hn hb i ⟨by linarith [hs.1], hs.2⟩
  have h0 := S.x_mid1 hn hb 0 ⟨hs.1.le, hs.2.le⟩
  have h1 := S.x_mid1 hn hb 1 ⟨hs.1.le, hs.2.le⟩
  nlinarith

theorem SeedSetup.M_212 (i : Fin 2) : seedM G i 212 ≤ 14 / 100000 := by
  have h := (expConv_restart (x₀ := 0) (a := 206) (t := 212) (L := 0) (U := 11 / 100000)
    (by norm_num) (by norm_num) ((G.target_integrable i (by norm_num)).add
      (seedAdd_integrable i 0 212))
    (fun w hw ↦ ⟨add_nonneg (G.target_bounds i w).1 (seedAdd_nonneg i w),
      S.blank_tiny hn hb i ⟨hw.1, by linarith [hw.2]⟩⟩)).2
  have h206 : expConv 1 0 (fun x ↦ G.target i x + seedAdd i x) 206 ≤ 109 / 10000 :=
    S.M_206 hn hb i
  have he := exp_neg_six_lt
  have hp := Real.exp_pos (-6)
  norm_num at h
  change seedM G i 212 ≤ _ at h
  nlinarith

theorem SeedSetup.x_mid2 (i : Fin 2) {t : ℝ} (ht : t ∈ Icc (212 : ℝ) 218) :
    mindActivity (G.state t) i ≤ 141 / 1000000 := by
  have := expConv_restart_max (x₀ := 0) (a := 212) (t := t) (U := 11 / 100000) (by norm_num) ht.1
    ((G.target_integrable i (by linarith [ht.1])).add (seedAdd_integrable i 0 t))
    (fun w _ ↦ add_nonneg (G.target_bounds i w).1 (seedAdd_nonneg i w))
    (fun w hw ↦ S.blank_tiny hn hb i ⟨by linarith [hw.1], lt_of_lt_of_le hw.2 ht.2⟩)
  have hm : seedM G i t ≤ 14 / 100000 := this.trans (max_le (S.M_212 hn hb i) (by norm_num))
  have hnear := abs_le.mp (S.near hn i (t := t) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  linarith [seed_b_nonneg hn (by norm_num)]

/-- In the last third of the blank both targets vanish. -/
theorem SeedSetup.blank_zero (i : Fin 2) {s : ℝ} (hs : s ∈ Ioo (212 : ℝ) 218) :
    G.target i s + seedAdd i s = 0 := by
  have hs' : s ∈ Icc (0 : ℝ) 224 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨hW, hx, hq, -⟩ := S.at hn hb seed_h224 hs'
  have hJ := seed_J_bounds (s := s) (w := 1 / 200) hW (fun j ↦ (hx j).1)
  have hu : seedSched s i = 0 := by
    simp [seedSched, not_lt.mpr (show (200 : ℝ) ≤ s by linarith [hs.1]), hs.2]
  have h0 := S.x_mid2 hn hb 0 ⟨hs.1.le, hs.2.le⟩
  have h1 := S.x_mid2 hn hb 1 ⟨hs.1.le, hs.2.le⟩
  have hJi : seedJ G s i < 1 / 20000 := by
    have := (hJ i).2; rw [hu, zero_add] at this; nlinarith [(hx 0).1, (hx 1).1]
  rw [S.target_J i hs'.1 hq, seedAdd_after (by linarith [hs.1]), add_zero]
  exact tgt_zero (seedJ_nonneg s i) hJi (seedJ_nonneg s 0) (seedJ_nonneg s 1)

/-- The raw crossing does not persist: by 218 both activities are below the bar. -/
theorem SeedSetup.cleared (i : Fin 2) : mindActivity (G.state 218) i ≤ 75 / 100000000 := by
  have h := (expConv_restart (x₀ := 0) (a := 212) (t := 218) (L := 0) (U := 0)
    (by norm_num) (by norm_num) ((G.target_integrable i (by norm_num)).add
      (seedAdd_integrable i 0 218))
    (fun w hw ↦ ⟨(S.blank_zero hn hb i hw).ge, (S.blank_zero hn hb i hw).le⟩)).2
  have h212 : expConv 1 0 (fun x ↦ G.target i x + seedAdd i x) 212 ≤ 14 / 100000 :=
    S.M_212 hn hb i
  have h212' : 0 ≤ expConv 1 0 (fun x ↦ G.target i x + seedAdd i x) 212 :=
    seedM_nonneg i (by norm_num)
  have he := exp_neg_six_lt
  have hp := Real.exp_pos (-6)
  norm_num at h
  change seedM G i 218 ≤ _ at h
  have hnear := abs_le.mp (S.near hn i (t := 218) ⟨by norm_num, by norm_num⟩)
  nlinarith [seed_b_nonneg hn (by norm_num)]

/-- Later recruitment: the thought's target under the cue is at least 7/100000 from 221. -/
theorem SeedSetup.recruit_target {s : ℝ} (hs : s ∈ Ioo (221 : ℝ) 224) :
    7 / 100000 ≤ G.target 1 s := by
  have hs' : s ∈ Icc (0 : ℝ) 224 := ⟨by linarith [hs.1], hs.2.le⟩
  obtain ⟨hW, hx, hq, -⟩ := S.at hn hb seed_h224 hs'
  have hJ := seed_J_bounds (s := s) (w := 1 / 200) hW (fun j ↦ (hx j).1)
  have hu0 : seedSched s 0 = 1 := by
    simp [seedSched, not_lt.mpr (show (200 : ℝ) ≤ s by linarith [hs.1]),
      not_lt.mpr (show (218 : ℝ) ≤ s by linarith [hs.1])]
  have hsum : mindActivity (G.state s) 0 + mindActivity (G.state s) 1 ≤ 9 / 5 := by
    linarith [(hx 0).2, (hx 1).2]
  have hsum0 : 0 ≤ mindActivity (G.state s) 0 + mindActivity (G.state s) 1 := by
    linarith [(hx 0).1, (hx 1).1]
  have hi0 : seedJ G s 0 ≤ 1009 / 1000 := by have := (hJ 0).2; rw [hu0] at this; nlinarith
  have hi1 : seedJ G s 1 ≤ 9 / 1000 := by
    have := (hJ 1).2; rw [seedSched_one] at this; nlinarith
  have hW10 := S.thought_links hn hb seed_h224 0 (t := s) ⟨by linarith [hs.1], hs.2.le⟩
  have hW11 := S.thought_links hn hb seed_h224 1 (t := s) ⟨by linarith [hs.1], hs.2.le⟩
  have hx0 := S.cue_activity hn hb seed_h224 (a := 218) (t := s) (by norm_num) (by linarith [hs.1]) hs.2.le
    (fun u hu ↦ by
      simp [seedSched, not_lt.mpr (show (200 : ℝ) ≤ u by linarith [hu.1]),
        not_lt.mpr (show (218 : ℝ) ≤ u by linarith [hu.1])])
  have lo1 : 246 / 1000000 ≤ seedJ G s 1 := by
    unfold seedJ cuePred
    rw [seedSched_one, zero_add]
    refine le_trans ?_ (le_max_left _ _)
    nlinarith [(hx 1).1]
  rw [S.target_J 1 hs'.1 hq]
  refine le_trans ?_ (tgt_lower (J := seedJ G s) (i := 1) (a := 246 / 1000000) (S := 1018 / 1000)
    (by norm_num) lo1 (seedJ_nonneg s 0) (seedJ_nonneg s 1) (by linarith))
  norm_num

/-- The cue alone brings the thought above the bar: x₁(224) ≥ 1/16000. -/
theorem SeedSetup.recruited : 1 / 16000 ≤ mindActivity (G.state 224) 1 := by
  have h := (expConv_restart (x₀ := 0) (a := 221) (t := 224) (L := 7 / 100000) (U := 2)
    (by norm_num) (by norm_num) ((G.target_integrable 1 (by norm_num)).add
      (seedAdd_integrable 1 0 224))
    (fun w hw ↦ by
      rw [seedAdd_after (by linarith [hw.1]), add_zero]
      exact ⟨S.recruit_target hn hb hw, by have := seed_tgt_le_one S 1 w; linarith⟩)).1
  have hm : 0 ≤ expConv 1 0 (fun x ↦ G.target 1 x + seedAdd 1 x) 221 := seedM_nonneg 1 (by norm_num)
  have he3 := exp_neg_three_lt
  have hp := Real.exp_pos (-3)
  have hnear := abs_le.mp (S.near hn 1 (t := 224) ⟨by norm_num, le_rfl⟩)
  norm_num at h
  change _ ≤ seedM G 1 224 at h
  nlinarith [seed_b_nonneg hn (by norm_num)]

end
end MindFormal.A910SearchReturns
