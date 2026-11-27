import MindFormal.Run.A910SearchReturns.CueBox
set_option linter.style.header false
set_option linter.style.longLine false

/-! The cue family's phases on one actual run with innovations within
b ≤ 10⁻⁷: during co-presentation both targets lie in [8/25, 17/50] and the
complete II writer of every link is at least (1/50000)(17/100) once the
traces have risen, so every link reaches 13/20000 by the end of formation
and keeps it through 218 (II still writing, with its loss term); the blank
clears both activities below the awareness bar 1/20000 by 212. -/

namespace MindFormal.A910SearchReturns
noncomputable section
open Set MeasureTheory MindFormal.CompanionNoisePilot
open scoped NNReal

variable {G : PhysicalGlobalData 2 1 Unit Unit} {κ b : ℝ}

/-- The unit-rate convolution of content i's actual target from the empty start. -/
def cueM (G : PhysicalGlobalData 2 1 Unit Unit) (i : Fin 2) (t : ℝ) : ℝ :=
  expConv 1 0 (G.target i) t

theorem cue_b_nonneg (hn : CueNoise G b) : 0 ≤ b :=
  (abs_nonneg _).trans (hn 0 ⟨le_rfl, by norm_num⟩ (.inr (.inl 0)))

theorem cue_tgt_nonneg (i : Fin 2) (s : ℝ) : 0 ≤ G.target i s := (G.target_bounds i s).1

/-- Activity within 2b of the convolution of its own target. -/
theorem CueSetup.near (S : CueSetup G κ) (hn : CueNoise G b) (i : Fin 2) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 218) : |mindActivity (G.state t) i - cueM G i t| ≤ 2 * b := by
  have h := G.activity_near_targetConv i (t1 := 218) (fun s hs ↦ hn s hs _) t ht
  rwa [S.conv] at h

theorem CueSetup.tgt_le_one (S : CueSetup G κ) (i : Fin 2) (s : ℝ) : G.target i s ≤ 1 := by
  have := (G.target_bounds i s).2
  rw [S.g] at this; linarith

theorem cue_M_nonneg (i : Fin 2) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ cueM G i t :=
  (expConv_bounds (M := 1) one_pos ht le_rfl (G.target_integrable i ht)
    (fun w _ ↦ cue_tgt_nonneg i w) (fun w _ ↦ by
      have := (G.target_bounds i w).2
      have hg := G.data.activity.g_pos
      linarith)).1

variable (S : CueSetup G κ) (hn : CueNoise G b) (hb : b ≤ 1 / 10 ^ 7)
include S hn hb

/-- Box facts at one time. -/
theorem CueSetup.box_at {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 218) :
    (∀ i j, |mindRelation (G.state s) i j| ≤ 1 / 200) ∧
    (∀ i, 0 ≤ mindActivity (G.state s) i ∧ mindActivity (G.state s) i < 1) ∧
    (∀ i, 0 ≤ mindTrace (G.state s) i () ∧ mindTrace (G.state s) i () ≤ 1) :=
  ⟨fun i j ↦ (S.link_box hn hb s hs i j).le, S.activity_box hn hb s hs, S.trace_box hn hb s hs⟩

/-- During co-presentation both targets lie in [8/25, 17/50]. -/
theorem CueSetup.formation_target (i : Fin 2) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 200) :
    8 / 25 ≤ G.target i s ∧ G.target i s ≤ 17 / 50 := by
  have hs' : s ∈ Icc (0 : ℝ) 218 := ⟨hs.1.le, by linarith [hs.2]⟩
  obtain ⟨hW, hx, -⟩ := S.box_at hn hb hs'
  have hJ := S.J_bounds (s := s) (w := 1 / 200) hW (fun j ↦ (hx j).1)
  have hu (k : Fin 2) : cueSched κ s k = 1 := by simp [cueSched, hs.2]
  have hsum : mindActivity (G.state s) 0 + mindActivity (G.state s) 1 ≤ 2 := by
    linarith [(hx 0).2, (hx 1).2]
  have hsum0 : 0 ≤ mindActivity (G.state s) 0 + mindActivity (G.state s) 1 := by
    linarith [(hx 0).1, (hx 1).1]
  have lo (k : Fin 2) : 99 / 100 ≤ cueJ G κ s k := by
    have := (hJ k).1; rw [hu] at this; nlinarith
  have hi (k : Fin 2) : cueJ G κ s k ≤ 101 / 100 := by
    have := (hJ k).2; rw [hu] at this; nlinarith
  rw [S.target_J hn hb i hs']
  constructor
  · refine le_trans ?_ (tgt_lower (J := cueJ G κ s) (a := 99 / 100) (S := 202 / 100)
      (by norm_num) (lo i) (cueJ_nonneg s 0) (cueJ_nonneg s 1) (by linarith [hi 0, hi 1]))
    norm_num
  · refine (tgt_upper (J := cueJ G κ s) (U := 101 / 100) (L := 198 / 100) (cueJ_nonneg s i)
      (hi i) (cueJ_nonneg s 0) (cueJ_nonneg s 1) (by norm_num) (by linarith [lo 0, lo 1])).trans ?_
    norm_num

/-- After co-presentation and before the query the world is blank: each target is at most
1/200 times the total activity. -/
theorem CueSetup.blank_target (i : Fin 2) {s : ℝ} (hs : s ∈ Ioo (200 : ℝ) 212) :
    G.target i s ≤ 1 / 200 * (mindActivity (G.state s) 0 + mindActivity (G.state s) 1) := by
  have hs' : s ∈ Icc (0 : ℝ) 218 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨hW, hx, -⟩ := S.box_at hn hb hs'
  have hJ := S.J_bounds (s := s) (w := 1 / 200) hW (fun j ↦ (hx j).1)
  have hu : cueSched κ s i = 0 := by
    simp [cueSched, not_lt.mpr hs.1.le, hs.2]
  rw [S.target_J hn hb i hs']
  have := (hJ i).2
  rw [hu, zero_add] at this
  exact (tgt_le_own (by norm_num) (cueJ_nonneg s i) (cueJ_nonneg s 0) (cueJ_nonneg s 1)).trans this

/-- Activity at most 7/20 through the blank. -/
theorem CueSetup.activity_le_through_blank (i : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 212) :
    cueM G i t ≤ 17 / 50 ∧ mindActivity (G.state t) i ≤ 7 / 20 := by
  have ht' : t ∈ Icc (0 : ℝ) 218 := ⟨ht.1, by linarith [ht.2]⟩
  have hm : cueM G i t ≤ 17 / 50 := by
    rcases le_total t 200 with h | h
    · have := expConv_restart_max (x₀ := 0) (a := 0) (t := t) (U := 17 / 50) le_rfl ht.1
        (G.target_integrable i ht.1) (fun w _ ↦ cue_tgt_nonneg i w)
        (fun w hw ↦ (S.formation_target hn hb i ⟨hw.1, lt_of_lt_of_le hw.2 h⟩).2)
      rw [expConv_zero] at this
      exact this.trans (max_le (by norm_num) le_rfl)
    · have h200 : cueM G i 200 ≤ 17 / 50 := by
        have := expConv_restart_max (x₀ := 0) (a := 0) (t := 200) (U := 17 / 50) le_rfl
          (by norm_num) (G.target_integrable i (by norm_num))
          (fun w _ ↦ cue_tgt_nonneg i w)
          (fun w hw ↦ (S.formation_target hn hb i hw).2)
        rw [expConv_zero] at this
        exact this.trans (max_le (by norm_num) le_rfl)
      have := expConv_restart_max (x₀ := 0) (a := 200) (t := t) (U := 1 / 100) (by norm_num) h
        (G.target_integrable i ht.1) (fun w _ ↦ cue_tgt_nonneg i w)
        (fun w hw ↦ by
          have hw' : w ∈ Icc (0 : ℝ) 218 := ⟨by linarith [hw.1], by linarith [hw.2, ht.2]⟩
          have hx := (S.box_at hn hb hw').2.1
          have := S.blank_target hn hb i ⟨hw.1, lt_of_lt_of_le hw.2 ht.2⟩
          nlinarith [(hx 0).2, (hx 1).2])
      exact this.trans (max_le h200 (by norm_num))
  refine ⟨hm, ?_⟩
  have := abs_le.mp (S.near hn i ht')
  linarith

/-- Activity at least 3/10 from time 3 to the end of formation. -/
theorem CueSetup.formation_activity_ge (i : Fin 2) {t : ℝ} (ht : t ∈ Icc (3 : ℝ) 200) :
    3 / 10 ≤ mindActivity (G.state t) i := by
  have ht0 : 0 ≤ t := by linarith [ht.1]
  have h := (expConv_restart (x₀ := 0) (a := 0) (t := t) (L := 8 / 25) (U := 17 / 50) le_rfl ht0
    (G.target_integrable i ht0)
    (fun w hw ↦ S.formation_target hn hb i ⟨hw.1, lt_of_lt_of_le hw.2 ht.2⟩)).1
  rw [expConv_zero, mul_zero, zero_add, sub_zero] at h
  have he : Real.exp (-t) ≤ Real.exp (-3) := exp_neg_le_of_ge ht.1
  have he3 := exp_neg_three_lt
  have hnear := abs_le.mp (S.near hn i ⟨ht0, by linarith [ht.2]⟩)
  change 8 / 25 * (1 - Real.exp (-t)) ≤ cueM G i t at h
  nlinarith

/-- Traces at least 7/25 from time 6 to the end of formation. -/
theorem CueSetup.formation_trace_ge (j : Fin 2) {t : ℝ} (ht : t ∈ Icc (6 : ℝ) 200) :
    7 / 25 ≤ mindTrace (G.state t) j () := by
  have ht0 : 0 ≤ t := by linarith [ht.1]
  rw [S.trace j ht0]
  have hc : Continuous (fun s ↦ mindActivity (G.state s) j) :=
    (continuous_apply _).comp G.state.continuous
  have h := (expConv_restart (x₀ := 0) (a := 3) (t := t) (L := 3 / 10) (U := 1) (by norm_num)
    (by linarith [ht.1]) (hc.intervalIntegrable _ _)
    (fun w hw ↦ ⟨S.formation_activity_ge hn hb j ⟨hw.1.le, hw.2.le.trans ht.2⟩,
      (S.box_at hn hb ⟨by linarith [hw.1], by linarith [hw.2, ht.2]⟩).2.1 j |>.2.le⟩)).1
  have h3 : 0 ≤ expConv 1 0 (fun s ↦ mindActivity (G.state s) j) 3 :=
    (expConv_bounds (M := 1) one_pos (by norm_num) le_rfl (hc.intervalIntegrable _ _)
      (fun w hw ↦ (S.box_at hn hb ⟨hw.1, by linarith [hw.2]⟩).2.1 j |>.1)
      (fun w hw ↦ (S.box_at hn hb ⟨hw.1, by linarith [hw.2]⟩).2.1 j |>.2.le)).1
  have he : Real.exp (-(t - 3)) ≤ Real.exp (-3) := exp_neg_le_of_ge (by linarith [ht.1])
  have he3 := exp_neg_three_lt
  have hp := Real.exp_pos (-(t - 3))
  nlinarith

/-- The full II writer of W_ij at a time of the box, per unit gain. -/
theorem CueSetup.drift_eq (i j : Fin 2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 218) :
    assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i, j)) = 1 / 50000 *
      (1 / 2 * mindTrace (G.state s) j () * (cueSched κ s i - cuePred (G.state s) i) +
        1 / 2 * mindActivity (G.state s) i *
          (mindTrace (G.state s) j () - mindRelation (G.state s) i j)) := by
  rw [S.data, S.input s hs.1, S.pulse0 hn hb s hs, cue_link_drift]
  simp

/-- Every link, self-links included, is at least 13/20000 from the end of formation to 218. -/
theorem CueSetup.link_learned (i j : Fin 2) {t : ℝ} (ht : t ∈ Icc (200 : ℝ) 218) :
    13 / 20000 ≤ mindRelation (G.state t) i j := by
  have ht0 : 0 ≤ t := by linarith [ht.1]
  rw [S.link i j ht0]
  have hint (a c : ℝ) (ha : 0 ≤ a) (hac : a ≤ c) : IntervalIntegrable
      (fun s ↦ assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i, j))) volume a c :=
    physicalGlobal_drift_coordinate_integrable G (.inl (i, j)) ha hac
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (hint 0 6 le_rfl (by norm_num))
    (hint 6 200 (by norm_num) (by norm_num))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hint 0 200 le_rfl
    (by norm_num)) (hint 200 t (by norm_num) ht.1)
  -- (0,6): the error term is nonnegative; the Hebbian loss is at most 7/20·1/200/2
  have I1 := integral_ge_of_Ioo (L := -(1 / 50000 * (1 / 1000))) (by norm_num : (0 : ℝ) ≤ 6)
    (hint 0 6 le_rfl (by norm_num)) (fun s hs ↦ by
      have hs' : s ∈ Icc (0 : ℝ) 218 := ⟨hs.1.le, by linarith [hs.2]⟩
      obtain ⟨hW, hx, hr⟩ := S.box_at hn hb hs'
      have hxi := (S.activity_le_through_blank hn hb i ⟨hs.1.le, by linarith [hs.2]⟩).2
      have hp := abs_le.mp (pred_abs_le (hW i) (fun c ↦ (hx c).1))
      have hu : cueSched κ s i = 1 := by simp [cueSched, show s < 200 by linarith [hs.2]]
      change _ ≤ assembledDrift _ _ _ _ _
      rw [S.drift_eq hn hb i j hs', hu]
      have hWij := abs_le.mp (hW i j)
      have e1 : 0 ≤ mindTrace (G.state s) j () * (1 - cuePred (G.state s) i) :=
        mul_nonneg (hr j).1 (by nlinarith [(hx 0).2, (hx 1).2])
      have e2 : -(7 / 20 * (1 / 200)) ≤ mindActivity (G.state s) i *
          (mindTrace (G.state s) j () - mindRelation (G.state s) i j) := by
        nlinarith [(hx i).1, (hr j).1]
      nlinarith)
  -- (6,200): at least 17/100 per unit gain
  have I2 := integral_ge_of_Ioo (L := 1 / 50000 * (17 / 100)) (by norm_num : (6 : ℝ) ≤ 200)
    (hint 6 200 (by norm_num) (by norm_num)) (fun s hs ↦ by
      have hs' : s ∈ Icc (0 : ℝ) 218 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      obtain ⟨hW, hx, hr⟩ := S.box_at hn hb hs'
      have hp := abs_le.mp (pred_abs_le (hW i) (fun c ↦ (hx c).1))
      have hu : cueSched κ s i = 1 := by simp [cueSched, hs.2]
      have hrj := S.formation_trace_ge hn hb j ⟨hs.1.le, hs.2.le⟩
      have hxi := S.formation_activity_ge hn hb i ⟨by linarith [hs.1], hs.2.le⟩
      change _ ≤ assembledDrift _ _ _ _ _
      rw [S.drift_eq hn hb i j hs', hu]
      have hWij := abs_le.mp (hW i j)
      have hE : 99 / 100 ≤ 1 - cuePred (G.state s) i := by nlinarith [(hx 0).2, (hx 1).2]
      have e1 : 7 / 25 * (99 / 100) ≤ mindTrace (G.state s) j () * (1 - cuePred (G.state s) i) :=
        mul_le_mul hrj hE (by norm_num) (by linarith)
      have e2 : 3 / 10 * (11 / 40) ≤ mindActivity (G.state s) i *
          (mindTrace (G.state s) j () - mindRelation (G.state s) i j) :=
        mul_le_mul hxi (by linarith) (by norm_num) (by linarith)
      nlinarith)
  -- (200,t): the world drives no target above its input; loss at most 3/400 per unit gain
  have I3 := integral_ge_of_Ioo (L := -(1 / 50000 * (3 / 400))) ht.1 (hint 200 t (by norm_num) ht.1)
    (fun s hs ↦ by
      have hs' : s ∈ Icc (0 : ℝ) 218 := ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩
      obtain ⟨hW, hx, hr⟩ := S.box_at hn hb hs'
      have hp := abs_le.mp (pred_abs_le (hW i) (fun c ↦ (hx c).1))
      have hu := cueSched_bounds S.κ_nonneg S.κ_le s i
      change _ ≤ assembledDrift _ _ _ _ _
      rw [S.drift_eq hn hb i j hs']
      have hWij := abs_le.mp (hW i j)
      have hE : -(1 / 100) ≤ cueSched κ s i - cuePred (G.state s) i := by
        nlinarith [(hx 0).2, (hx 1).2]
      have e1 : -(1 / 100) ≤ mindTrace (G.state s) j () * (cueSched κ s i - cuePred (G.state s) i) :=
        by nlinarith [(hr j).1, (hr j).2]
      have e2 : -(1 / 200) ≤ mindActivity (G.state s) i *
          (mindTrace (G.state s) j () - mindRelation (G.state s) i j) := by
        nlinarith [(hx i).1, (hx i).2, (hr j).1]
      nlinarith)
  have hξ := abs_le.mp (hn t ⟨ht0, ht.2⟩ (.inl (i, j)))
  have hb0 := cue_b_nonneg hn
  nlinarith [ht.2, hsplit1, hsplit2, I1, I2, I3]

/-- Through the blank each target is at most 7/2000. -/
theorem CueSetup.blank_small (k : Fin 2) {w : ℝ} (hw : w ∈ Ioo (200 : ℝ) 212) :
    G.target k w ≤ 7 / 2000 := by
  have hw' : w ∈ Icc (0 : ℝ) 212 := ⟨by linarith [hw.1], hw.2.le⟩
  have h0 := (S.activity_le_through_blank hn hb 0 hw').2
  have h1 := (S.activity_le_through_blank hn hb 1 hw').2
  have := S.blank_target hn hb k hw
  nlinarith

/-- Six units into the blank the convolution is at most 87/20000. -/
theorem CueSetup.blank_206 (k : Fin 2) : cueM G k 206 ≤ 87 / 20000 := by
  have h := (expConv_restart (x₀ := 0) (a := 200) (t := 206) (L := 0) (U := 7 / 2000)
    (by norm_num) (by norm_num) (G.target_integrable k (by norm_num))
    (fun w hw ↦ ⟨cue_tgt_nonneg k w, S.blank_small hn hb k (w := w)
      ⟨hw.1, by linarith [hw.2]⟩⟩)).2
  have h200 : expConv 1 0 (G.target k) 200 ≤ 17 / 50 :=
    (S.activity_le_through_blank hn hb k (t := 200) ⟨by norm_num, by norm_num⟩).1
  have he := exp_neg_six_lt
  have hp := Real.exp_pos (-6)
  norm_num at h
  change cueM G k 206 ≤ _ at h
  nlinarith

/-- From 206 to 212 the convolution stays at most 87/20000. -/
theorem CueSetup.blank_mid (k : Fin 2) {t : ℝ} (ht : t ∈ Icc (206 : ℝ) 212) :
    cueM G k t ≤ 87 / 20000 := by
  have := expConv_restart_max (x₀ := 0) (a := 206) (t := t) (U := 7 / 2000) (by norm_num) ht.1
    (G.target_integrable k (by linarith [ht.1])) (fun w _ ↦ cue_tgt_nonneg k w)
    (fun w hw ↦ S.blank_small hn hb k (w := w) ⟨by linarith [hw.1], lt_of_lt_of_le hw.2 ht.2⟩)
  exact this.trans (max_le (S.blank_206 hn hb k) (by norm_num))

/-- From 206 to 212 both own inputs are below g: both targets vanish. -/
theorem CueSetup.blank_zero (k : Fin 2) {w : ℝ} (hw : w ∈ Ioo (206 : ℝ) 212) :
    G.target k w = 0 := by
  have hw' : w ∈ Icc (0 : ℝ) 218 := ⟨by linarith [hw.1], by linarith [hw.2]⟩
  obtain ⟨hW, hx, -⟩ := S.box_at hn hb hw'
  have hJ := S.J_bounds (s := w) (w := 1 / 200) hW (fun j ↦ (hx j).1)
  have hu : cueSched κ w k = 0 := by
    simp [cueSched, not_lt.mpr (show (200 : ℝ) ≤ w by linarith [hw.1]), hw.2]
  have hx0 := abs_le.mp (S.near hn 0 hw')
  have hx1 := abs_le.mp (S.near hn 1 hw')
  have hm0 := S.blank_mid hn hb 0 ⟨hw.1.le, hw.2.le⟩
  have hm1 := S.blank_mid hn hb 1 ⟨hw.1.le, hw.2.le⟩
  have hb0 := cue_b_nonneg hn
  have hJk : cueJ G κ w k < 1 / 20000 := by
    have := (hJ k).2
    rw [hu, zero_add] at this
    nlinarith
  rw [S.target_J hn hb k hw']
  exact tgt_zero (cueJ_nonneg w k) hJk (cueJ_nonneg w 0) (cueJ_nonneg w 1)

/-- The blank clears: by 212 each convolution is at most 11/1000000. -/
theorem CueSetup.blank_212 (k : Fin 2) : cueM G k 212 ≤ 11 / 1000000 := by
  have h := (expConv_restart (x₀ := 0) (a := 206) (t := 212) (L := 0) (U := 0)
    (by norm_num) (by norm_num) (G.target_integrable k (by norm_num))
    (fun w hw ↦ ⟨(S.blank_zero hn hb k hw).ge, (S.blank_zero hn hb k hw).le⟩)).2
  have h206 : expConv 1 0 (G.target k) 206 ≤ 87 / 20000 := S.blank_206 hn hb k
  have h206' : 0 ≤ expConv 1 0 (G.target k) 206 := cue_M_nonneg k (by norm_num)
  have he := exp_neg_six_lt
  have hp := Real.exp_pos (-6)
  norm_num at h
  change cueM G k 212 ≤ _ at h
  nlinarith

end
end MindFormal.A910SearchReturns
