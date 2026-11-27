import MindFormal.Run.A910SearchReturns.SeedRun
set_option linter.style.header false
set_option linter.style.longLine false

/-! The seed run's phases on [0,H], 200 ≤ H ≤ 224. -/

namespace MindFormal.A910SearchReturns
noncomputable section
open Set MeasureTheory MindFormal.CompanionNoisePilot
open scoped NNReal

variable {G : PhysicalGlobalData 2 1 Unit Unit} {H b : ℝ}

theorem seedM_nonneg (i : Fin 2) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ seedM G i t :=
  (expConv_bounds (M := 2) one_pos ht le_rfl
    ((G.target_integrable i ht).add (seedAdd_integrable i 0 t))
    (fun w _ ↦ add_nonneg (G.target_bounds i w).1 (seedAdd_nonneg i w))
    (fun w _ ↦ by
      have := (G.target_bounds i w).2
      have := seedAdd_le i w
      have := G.data.activity.g_pos
      linarith)).1

theorem seedAdd_after {i : Fin 2} {s : ℝ} (hs : 200 < s) : seedAdd i s = 0 := by
  unfold seedAdd seedRate; split_ifs <;> first | rfl | linarith

theorem seedAdd_before {s : ℝ} (hs : s ≤ 200) : seedAdd 1 s = 3 / 4 := by
  simp [seedAdd, seedRate, hs]

theorem seedAdd_cue (s : ℝ) : seedAdd 0 s = 0 := by simp [seedAdd]

variable (S : SeedSetup G) (hn : SeedNoise G H b) (hb : b ≤ 2 / 10 ^ 7) (hH : H ∈ Icc (200 : ℝ) 224)
include S hn hb hH

theorem SeedSetup.at {s : ℝ} (hs : s ∈ Icc (0 : ℝ) H) :
    (∀ i j, |mindRelation (G.state s) i j| ≤ 1 / 200) ∧
    (∀ i, 0 ≤ mindActivity (G.state s) i ∧ mindActivity (G.state s) i ≤ 9 / 10) ∧
    G.pulse s = 0 ∧ (∀ i, 0 ≤ mindTrace (G.state s) i () ∧ mindTrace (G.state s) i () ≤ 1) := by
  have hbox := S.box hn hb hH
  refine ⟨fun i j ↦ ((hbox s hs).1 i j).le, fun i ↦ ⟨(G.realPath s).property.1 i,
    ((hbox s hs).2 i).le⟩, S.pulse_zero ⟨H, by linarith [hH.1]⟩ (fun t ht i ↦ ((hbox t ht).2 i).le) s hs, ?_⟩
  intro i
  rw [S.trace i hs.1]
  have hc : Continuous (fun u ↦ mindActivity (G.state u) i) :=
    (continuous_apply _).comp G.state.continuous
  have h := expConv_bounds (ν := 1) (x₀ := 0) (M := 1) one_pos hs.1 le_rfl
    (hc.intervalIntegrable _ _) (fun w _ ↦ (G.realPath w).property.1 i)
    (fun w hw ↦ ((hbox w ⟨hw.1, hw.2.trans hs.2⟩).2 i).le.trans (by norm_num))
  exact ⟨h.1, h.2.trans (max_le (by norm_num) le_rfl)⟩

/-- The thought's own target never exceeds 1/100: it is not presented. -/
theorem SeedSetup.thought_target_small {s : ℝ} (hs : s ∈ Icc (0 : ℝ) H) :
    G.target 1 s ≤ 1 / 100 := by
  obtain ⟨hW, hx, hq, -⟩ := S.at hn hb hH hs
  exact (S.target_small hs.1 hq hW (fun i ↦ (hx i).2)).2

/-- Wherever the cue is presented, its target is at least 49/100. -/
theorem SeedSetup.cue_target {s : ℝ} (hs : s ∈ Icc (0 : ℝ) H) (hu : seedSched s 0 = 1) :
    49 / 100 ≤ G.target 0 s := by
  obtain ⟨hW, hx, hq, -⟩ := S.at hn hb hH hs
  have hJ := seed_J_bounds (s := s) (w := 1 / 200) hW (fun j ↦ (hx j).1)
  have hsum : mindActivity (G.state s) 0 + mindActivity (G.state s) 1 ≤ 9 / 5 := by
    linarith [(hx 0).2, (hx 1).2]
  have hsum0 : 0 ≤ mindActivity (G.state s) 0 + mindActivity (G.state s) 1 := by
    linarith [(hx 0).1, (hx 1).1]
  have lo0 : 991 / 1000 ≤ seedJ G s 0 := by have := (hJ 0).1; rw [hu] at this; nlinarith
  have hi0 : seedJ G s 0 ≤ 1009 / 1000 := by have := (hJ 0).2; rw [hu] at this; nlinarith
  have hi1 : seedJ G s 1 ≤ 9 / 1000 := by
    have := (hJ 1).2; rw [seedSched_one] at this; nlinarith
  rw [S.target_J 0 hs.1 hq]
  refine le_trans ?_ (tgt_lower (J := seedJ G s) (i := 0) (a := 991 / 1000) (S := 1018 / 1000)
    (by norm_num) lo0 (seedJ_nonneg s 0) (seedJ_nonneg s 1) (by linarith))
  norm_num

/-- The cue's activity is at least 93/200 three units into any stretch where it is presented. -/
theorem SeedSetup.cue_activity {a t : ℝ} (ha : 0 ≤ a) (hat : a + 3 ≤ t) (ht : t ≤ H)
    (hu : ∀ s ∈ Ioo a t, seedSched s 0 = 1) :
    93 / 200 ≤ mindActivity (G.state t) 0 := by
  have ht0 : 0 ≤ t := by linarith
  have h := (expConv_restart (x₀ := 0) (a := a) (t := t) (L := 49 / 100) (U := 2) ha
    (by linarith) ((G.target_integrable 0 ht0).add (seedAdd_integrable 0 0 t))
    (fun w hw ↦ by
      have hw' : w ∈ Icc (0 : ℝ) H := ⟨by linarith [hw.1], by linarith [hw.2]⟩
      rw [seedAdd_cue, add_zero]
      exact ⟨S.cue_target hn hb hH hw' (hu w hw), by
        have := seed_tgt_le_one S 0 w; linarith⟩)).1
  have hma : 0 ≤ expConv 1 0 (fun x ↦ G.target 0 x + seedAdd 0 x) a := seedM_nonneg 0 ha
  have he : Real.exp (-(t - a)) ≤ Real.exp (-3) := exp_neg_le_of_ge (by linarith)
  have he3 := exp_neg_three_lt
  have hp := Real.exp_pos (-(t - a))
  have hnear := abs_le.mp (S.near hn 0 ⟨ht0, ht⟩)
  change _ ≤ seedM G 0 t at h
  nlinarith [seed_b_nonneg hn (by linarith [hH.1])]

/-- The raw crossing: the thought's activity is at least 71/100 on [3,200], carried by its noise. -/
theorem SeedSetup.thought_seeded {t : ℝ} (ht : t ∈ Icc (3 : ℝ) 200) :
    71 / 100 ≤ mindActivity (G.state t) 1 := by
  have hH1 : (200 : ℝ) ≤ H := hH.1
  have hH2 : H ≤ 224 := hH.2
  have ht0 : 0 ≤ t := by linarith [ht.1]
  have h := (expConv_restart (x₀ := 0) (a := 0) (t := t) (L := 3 / 4) (U := 2) le_rfl ht0
    ((G.target_integrable 1 ht0).add (seedAdd_integrable 1 0 t))
    (fun w hw ↦ by
      rw [seedAdd_before (by linarith [hw.2, ht.2])]
      exact ⟨by linarith [(G.target_bounds 1 w).1], by have := seed_tgt_le_one S 1 w; linarith⟩)).1
  have h0 : expConv 1 0 (fun x ↦ G.target 1 x + seedAdd 1 x) 0 = 0 := expConv_zero 1 0 _
  have he : Real.exp (-(t - 0)) ≤ Real.exp (-3) := exp_neg_le_of_ge (by linarith [ht.1])
  have he3 := exp_neg_three_lt
  have hp := Real.exp_pos (-(t - 0))
  have hnear := abs_le.mp (S.near hn 1 ⟨ht0, by linarith [ht.2]⟩)
  change _ ≤ seedM G 1 t at h
  rw [h0] at h
  nlinarith [seed_b_nonneg hn (by linarith [hH.1])]

/-- Both traces are at least 11/25 on [6,200]. -/
theorem SeedSetup.trace_ge (j : Fin 2) {t : ℝ} (ht : t ∈ Icc (6 : ℝ) 200) :
    11 / 25 ≤ mindTrace (G.state t) j () := by
  have hH1 : (200 : ℝ) ≤ H := hH.1
  have hH2 : H ≤ 224 := hH.2
  have ht0 : 0 ≤ t := by linarith [ht.1]
  rw [S.trace j ht0]
  have hc : Continuous (fun s ↦ mindActivity (G.state s) j) :=
    (continuous_apply _).comp G.state.continuous
  have hx (w : ℝ) (hw : w ∈ Ioo (3 : ℝ) t) : 93 / 200 ≤ mindActivity (G.state w) j := by
    fin_cases j
    · exact S.cue_activity hn hb hH (a := 0) (t := w) le_rfl (by linarith [hw.1])
        (by linarith [hw.2, ht.2]) (fun s hs ↦ by
          simp [seedSched, show s < 200 by linarith [hs.2, hw.2, ht.2]])
    · have := S.thought_seeded hn hb hH (t := w) ⟨hw.1.le, by linarith [hw.2, ht.2]⟩
      simp only [Fin.mk_one]; linarith
  have h := (expConv_restart (x₀ := 0) (a := 3) (t := t) (L := 93 / 200) (U := 1) (by norm_num)
    (by linarith [ht.1]) (hc.intervalIntegrable _ _)
    (fun w hw ↦ ⟨hx w hw, ((S.at hn hb hH ⟨by linarith [hw.1], by linarith [hw.2, ht.2]⟩).2.1 j).2.trans
      (by norm_num)⟩)).1
  have h3 : 0 ≤ expConv 1 0 (fun s ↦ mindActivity (G.state s) j) 3 :=
    (expConv_bounds (M := 1) one_pos (by norm_num) le_rfl (hc.intervalIntegrable _ _)
      (fun w _ ↦ (G.realPath w).property.1 j)
      (fun w hw ↦ ((S.at hn hb hH ⟨hw.1, by linarith [hw.2]⟩).2.1 j).2.trans (by norm_num))).1
  have he : Real.exp (-(t - 3)) ≤ Real.exp (-3) := exp_neg_le_of_ge (by linarith [ht.1])
  have he3 := exp_neg_three_lt
  have hp := Real.exp_pos (-(t - 3))
  nlinarith

theorem SeedSetup.drift_eq (i j : Fin 2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) H) :
    assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i, j)) = 1 / 50000 *
      (1 / 2 * mindTrace (G.state s) j () * (seedSched s i - cuePred (G.state s) i) +
        1 / 2 * mindActivity (G.state s) i *
          (mindTrace (G.state s) j () - mindRelation (G.state s) i j)) := by
  rw [S.data, S.input s hs.1, (S.at hn hb hH hs).2.2.1, cue_link_drift]
  simp

/-- Writing: every link into the thought is at least 53/100000 from 200 to H. -/
theorem SeedSetup.thought_links (j : Fin 2) {t : ℝ} (ht : t ∈ Icc (200 : ℝ) H) :
    53 / 100000 ≤ mindRelation (G.state t) 1 j := by
  have hH1 : (200 : ℝ) ≤ H := hH.1
  have hH2 : H ≤ 224 := hH.2
  have ht0 : 0 ≤ t := by linarith [ht.1]
  rw [S.link 1 j ht0]
  have hint (a c : ℝ) (ha : 0 ≤ a) (hac : a ≤ c) : IntervalIntegrable
      (fun s ↦ assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (1, j))) volume a c :=
    physicalGlobal_drift_coordinate_integrable G (.inl (1, j)) ha hac
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (hint 0 6 le_rfl (by norm_num))
    (hint 6 200 (by norm_num) (by norm_num))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hint 0 200 le_rfl
    (by norm_num)) (hint 200 t (by norm_num) ht.1)
  -- a lower bound valid everywhere: the thought is never presented
  have hgen (s : ℝ) (hs : s ∈ Icc (0 : ℝ) H) :
      -(1 / 50000 * (1 / 100)) ≤ assembledDrift G.data (G.input s) (G.pulse s) (G.state s)
        (.inl (1, j)) := by
    obtain ⟨hW, hx, -, hr⟩ := S.at hn hb hH hs
    have hp := abs_le.mp (pred_abs_le (hW 1) (fun c ↦ (hx c).1))
    rw [S.drift_eq hn hb hH 1 j hs, seedSched_one]
    have hWij := abs_le.mp (hW 1 j)
    have e1 : -(9 / 1000) ≤ mindTrace (G.state s) j () * (0 - cuePred (G.state s) 1) := by
      nlinarith [(hr j).1, (hr j).2, (hx 0).2, (hx 1).2, (hx 0).1, (hx 1).1]
    have e2 : -(9 / 2000) ≤ mindActivity (G.state s) 1 *
        (mindTrace (G.state s) j () - mindRelation (G.state s) 1 j) := by
      nlinarith [(hx 1).1, (hx 1).2, (hr j).1]
    nlinarith
  have I1 := integral_ge_of_Ioo (L := -(1 / 50000 * (1 / 100))) (by norm_num : (0 : ℝ) ≤ 6)
    (hint 0 6 le_rfl (by norm_num)) (fun s hs ↦ hgen s ⟨hs.1.le, by linarith [hs.2]⟩)
  have I3 := integral_ge_of_Ioo (L := -(1 / 50000 * (1 / 100))) ht.1 (hint 200 t (by norm_num) ht.1)
    (fun s hs ↦ hgen s ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩)
  have I2 := integral_ge_of_Ioo (L := 1 / 50000 * (14 / 100)) (by norm_num : (6 : ℝ) ≤ 200)
    (hint 6 200 (by norm_num) (by norm_num)) (fun s hs ↦ by
      have hs' : s ∈ Icc (0 : ℝ) H := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      obtain ⟨hW, hx, -, hr⟩ := S.at hn hb hH hs'
      have hp := abs_le.mp (pred_abs_le (hW 1) (fun c ↦ (hx c).1))
      rw [S.drift_eq hn hb hH 1 j hs', seedSched_one]
      have hrj := S.trace_ge hn hb hH j (t := s) ⟨hs.1.le, hs.2.le⟩
      have hx1 := S.thought_seeded hn hb hH (t := s) ⟨by linarith [hs.1], hs.2.le⟩
      have hWij := abs_le.mp (hW 1 j)
      have e1 : -(9 / 1000) ≤ mindTrace (G.state s) j () * (0 - cuePred (G.state s) 1) := by
        nlinarith [(hr j).1, (hr j).2, (hx 0).2, (hx 1).2, (hx 0).1, (hx 1).1]
      have e2 : 71 / 100 * (87 / 200) ≤ mindActivity (G.state s) 1 *
          (mindTrace (G.state s) j () - mindRelation (G.state s) 1 j) :=
        mul_le_mul hx1 (by linarith) (by norm_num) (by linarith)
      nlinarith)
  have hξ := hn t ⟨ht0, ht.2⟩ (.inl (1, j))
  simp only [seedK, reduceCtorEq, ite_false, sub_zero] at hξ
  have hξ' := abs_le.mp hξ
  nlinarith [ht.2, hsplit1, hsplit2, I1, I2, I3]

end
end MindFormal.A910SearchReturns
