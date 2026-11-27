import MindFormal.Run.A910SearchReturns.ScanTrain
set_option linter.style.header false
set_option linter.style.longLine false

/-! The scan family's blank between the episodes (200 to 240): nothing is
presented, so every target is at most 1/1000 of the total activity; ten units
take every activity below 1/240, ten more below 1/50000, and then every target
vanishes. At 240 each activity's convolution is below 10⁻¹² and each trace is
below 3·10⁻⁸. -/

namespace MindFormal.A910SearchReturns
noncomputable section
open Set MeasureTheory MindFormal.CompanionNoisePilot
open scoped NNReal

theorem exp_neg_nine_lt : Real.exp (-9) < 1 / 8000 := by
  have h : Real.exp (-9) = Real.exp (-3) * Real.exp (-3) * Real.exp (-3) := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  have h3 := exp_neg_three_lt
  have hp := Real.exp_pos (-3)
  rw [h]
  have : Real.exp (-3) * Real.exp (-3) < 1 / 400 := by nlinarith
  nlinarith

theorem exp_neg_ten_lt : Real.exp (-10) < 1 / 8000 :=
  lt_of_le_of_lt (Real.exp_le_exp.mpr (by norm_num)) exp_neg_nine_lt

theorem exp_neg_twenty_lt : Real.exp (-20) < 1 / 64000000 := by
  have h : Real.exp (-20) = Real.exp (-10) * Real.exp (-10) := by rw [← Real.exp_add]; norm_num
  have h1 := exp_neg_ten_lt
  have hp := Real.exp_pos (-10)
  rw [h]; nlinarith

variable {G : PhysicalGlobalData 4 1 Unit Unit} {n K : ℕ} {b : ℝ}
variable (S : ScanSetup G n K) (hn : ScanNoise G b) (hb : b ≤ 1 / 10 ^ 8)
include S hn hb

omit hn hb in
theorem ScanSetup.input_blank {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 780) (h1 : 200 ≤ s) (h2 : s < 240)
    (k : Fin 4) : G.input s k = 0 := by
  rw [S.input_train hs (by linarith)]
  simp [trainSched, not_lt.mpr h1, h2]

/-- In the blank every target is at most 1/1000 of the total activity. -/
theorem ScanSetup.blank_target (i : Fin 4) {s : ℝ} (hs : s ∈ Ioo (200 : ℝ) 240) :
    G.target i s ≤ 1 / 1000 * scanTot (G.state s) := by
  have hs' : s ∈ Icc (0 : ℝ) 780 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨hW, hx, -⟩ := S.box_at hn hb hs'
  have hp := abs_le.mp (scanPred_abs_le (hW i) (fun c ↦ (hx c).1))
  rw [S.target_J hn hb i hs']
  refine (tgt4_le_own (by norm_num) (scanJ_nonneg s)).trans ?_
  unfold scanJ
  rw [S.input_blank hs' hs.1.le hs.2 i, zero_add]
  exact max_le hp.2 (mul_nonneg (by norm_num) (S.tot_le hn hb hs').1)

omit S hn hb in
theorem scan_tot_le_of {s X : ℝ} (hx : ∀ k, mindActivity (G.state s) k ≤ X) :
    scanTot (G.state s) ≤ 4 * X := by
  unfold scanTot
  calc _ ≤ ∑ _k : Fin 4, X := Finset.sum_le_sum fun k _ ↦ hx k
    _ = 4 * X := by simp

/-- First ten units of the blank: each convolution at most 42/10000 from 210 to 240. -/
theorem ScanSetup.blank_a (i : Fin 4) {t : ℝ} (ht : t ∈ Icc (210 : ℝ) 240) :
    scanM G i t ≤ 42 / 10000 := by
  have hT (w : ℝ) (hw : w ∈ Ioo (200 : ℝ) 240) : G.target i w ≤ 1 / 250 := by
    have := S.blank_target hn hb i hw
    have ht' := (S.tot_le hn hb (s := w) ⟨by linarith [hw.1], by linarith [hw.2]⟩).2
    nlinarith
  have h210 : scanM G i 210 ≤ 42 / 10000 := by
    have h := (expConv_restart (x₀ := 0) (a := 200) (t := 210) (L := 0) (U := 1 / 250)
      (by norm_num) (by norm_num) (G.target_integrable i (by norm_num))
      (fun w hw ↦ ⟨scan_tgt_nonneg i w, hT w ⟨hw.1, by linarith [hw.2]⟩⟩)).2
    have h200 : expConv 1 0 (G.target i) 200 ≤ 1 :=
      (expConv_bounds (M := 1) one_pos (by norm_num) le_rfl (G.target_integrable i (by norm_num))
        (fun w _ ↦ scan_tgt_nonneg i w) (fun w _ ↦ S.tgt_le_one i w)).2.trans
        (max_le (by norm_num) le_rfl)
    have he := exp_neg_ten_lt
    have hp := Real.exp_pos (-10)
    norm_num at h
    change scanM G i 210 ≤ _ at h
    nlinarith
  have := expConv_restart_max (x₀ := 0) (a := 210) (t := t) (U := 1 / 250) (by norm_num) ht.1
    (G.target_integrable i (by linarith [ht.1])) (fun w _ ↦ scan_tgt_nonneg i w)
    (fun w hw ↦ hT w ⟨by linarith [hw.1], lt_of_lt_of_le hw.2 ht.2⟩)
  exact this.trans (max_le h210 (by norm_num))

theorem ScanSetup.blank_a_x (i : Fin 4) {t : ℝ} (ht : t ∈ Icc (210 : ℝ) 240) :
    mindActivity (G.state t) i ≤ 43 / 10000 := by
  have := abs_le.mp (S.near hn i (t := t) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have := S.blank_a hn hb i ht
  linarith [scan_b_nonneg hn]

/-- Second ten units: each convolution at most 18/1000000 from 220 to 240. -/
theorem ScanSetup.blank_b (i : Fin 4) {t : ℝ} (ht : t ∈ Icc (220 : ℝ) 240) :
    scanM G i t ≤ 18 / 1000000 := by
  have hT (w : ℝ) (hw : w ∈ Ioo (210 : ℝ) 240) : G.target i w ≤ 172 / 10000000 := by
    have := S.blank_target hn hb i ⟨by linarith [hw.1], hw.2⟩
    have ht' := scan_tot_le_of (fun k ↦ S.blank_a_x hn hb k (t := w) ⟨hw.1.le, hw.2.le⟩)
    nlinarith
  have h220 : scanM G i 220 ≤ 18 / 1000000 := by
    have h := (expConv_restart (x₀ := 0) (a := 210) (t := 220) (L := 0) (U := 172 / 10000000)
      (by norm_num) (by norm_num) (G.target_integrable i (by norm_num))
      (fun w hw ↦ ⟨scan_tgt_nonneg i w, hT w ⟨hw.1, by linarith [hw.2]⟩⟩)).2
    have h210 : expConv 1 0 (G.target i) 210 ≤ 42 / 10000 := S.blank_a hn hb i ⟨le_rfl, by norm_num⟩
    have he := exp_neg_ten_lt
    have hp := Real.exp_pos (-10)
    norm_num at h
    change scanM G i 220 ≤ _ at h
    nlinarith
  have := expConv_restart_max (x₀ := 0) (a := 220) (t := t) (U := 172 / 10000000) (by norm_num)
    ht.1 (G.target_integrable i (by linarith [ht.1])) (fun w _ ↦ scan_tgt_nonneg i w)
    (fun w hw ↦ hT w ⟨by linarith [hw.1], lt_of_lt_of_le hw.2 ht.2⟩)
  exact this.trans (max_le h220 (by norm_num))

theorem ScanSetup.blank_b_x (i : Fin 4) {t : ℝ} (ht : t ∈ Icc (220 : ℝ) 240) :
    mindActivity (G.state t) i ≤ 19 / 1000000 := by
  have := abs_le.mp (S.near hn i (t := t) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have := S.blank_b hn hb i ht
  linarith [scan_b_nonneg hn]

/-- From 220 every target vanishes until 240. -/
theorem ScanSetup.blank_zero (i : Fin 4) {s : ℝ} (hs : s ∈ Ioo (220 : ℝ) 240) :
    G.target i s = 0 := by
  have hs' : s ∈ Icc (0 : ℝ) 780 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨hW, hx, -⟩ := S.box_at hn hb hs'
  have hp := abs_le.mp (scanPred_abs_le (hW i) (fun c ↦ (hx c).1))
  have ht' := scan_tot_le_of (fun k ↦ S.blank_b_x hn hb k (t := s) ⟨hs.1.le, hs.2.le⟩)
  have hJ : scanJ G s i < 1 / 500000 := by
    unfold scanJ
    rw [S.input_blank hs' (by linarith [hs.1]) hs.2 i, zero_add]
    have h0 := (S.tot_le hn hb hs').1
    exact lt_of_le_of_lt (max_le hp.2 (mul_nonneg (by norm_num) h0)) (by nlinarith)
  rw [S.target_J hn hb i hs']
  exact tgt4_zero (scanJ_nonneg s) hJ

/-- At 240 every convolution is below 10⁻¹². -/
theorem ScanSetup.blank_240 (i : Fin 4) : scanM G i 240 ≤ 1 / 10 ^ 12 := by
  have h := (expConv_restart (x₀ := 0) (a := 220) (t := 240) (L := 0) (U := 0)
    (by norm_num) (by norm_num) (G.target_integrable i (by norm_num))
    (fun w hw ↦ ⟨(S.blank_zero hn hb i hw).ge, (S.blank_zero hn hb i hw).le⟩)).2
  have h220 : expConv 1 0 (G.target i) 220 ≤ 18 / 1000000 := S.blank_b hn hb i ⟨le_rfl, by norm_num⟩
  have h220' : 0 ≤ expConv 1 0 (G.target i) 220 := scan_M_nonneg i (by norm_num)
  have he := exp_neg_twenty_lt
  have hp := Real.exp_pos (-20)
  norm_num at h
  change scanM G i 240 ≤ _ at h
  nlinarith

/-- At 240 every trace is below 5·10⁻⁸. -/
theorem ScanSetup.blank_trace_240 (i : Fin 4) : mindTrace (G.state 240) i () ≤ 5 / 10 ^ 8 := by
  rw [S.trace i (by norm_num)]
  have hc : Continuous (fun s ↦ mindActivity (G.state s) i) :=
    (continuous_apply _).comp G.state.continuous
  have hb0 := scan_b_nonneg hn
  -- activity on (230,240) is below 3·10⁻⁸ − a tiny margin
  have hx2 (w : ℝ) (hw : w ∈ Ioo (230 : ℝ) 240) : mindActivity (G.state w) i ≤ 23 / 10 ^ 9 := by
    have h := (expConv_restart (x₀ := 0) (a := 220) (t := w) (L := 0) (U := 0)
      (by norm_num) (by linarith [hw.1]) (G.target_integrable i (by linarith [hw.1]))
      (fun v hv ↦ ⟨(S.blank_zero hn hb i ⟨hv.1, by linarith [hv.2, hw.2]⟩).ge,
        (S.blank_zero hn hb i ⟨hv.1, by linarith [hv.2, hw.2]⟩).le⟩)).2
    have h220 : expConv 1 0 (G.target i) 220 ≤ 18 / 1000000 := S.blank_b hn hb i ⟨le_rfl, by norm_num⟩
    have he : Real.exp (-(w - 220)) ≤ Real.exp (-10) := exp_neg_le_of_ge (by linarith [hw.1])
    have he10 := exp_neg_ten_lt
    have hp := Real.exp_pos (-(w - 220))
    have hnear := abs_le.mp (S.near hn i (t := w) ⟨by linarith [hw.1], by linarith [hw.2]⟩)
    simp only [zero_mul, add_zero] at h
    change scanM G i w ≤ _ at h
    nlinarith
  have hx1 (w : ℝ) (hw : w ∈ Ioo (220 : ℝ) 230) : mindActivity (G.state w) i ≤ 19 / 1000000 :=
    S.blank_b_x hn hb i ⟨hw.1.le, by linarith [hw.2]⟩
  have hr230 : expConv 1 0 (fun s ↦ mindActivity (G.state s) i) 230 ≤ 145 / 1000000 := by
    have h := (expConv_restart (x₀ := 0) (a := 220) (t := 230) (L := 0) (U := 19 / 1000000)
      (by norm_num) (by norm_num) (hc.intervalIntegrable _ _)
      (fun w hw ↦ ⟨(G.realPath w).property.1 i, hx1 w hw⟩)).2
    have h220 : expConv 1 0 (fun s ↦ mindActivity (G.state s) i) 220 ≤ 1 := by
      rw [← S.trace i (by norm_num)]
      exact (S.trace_box hn hb 220 ⟨by norm_num, by norm_num⟩ i).2
    have he := exp_neg_ten_lt
    have hp := Real.exp_pos (-10)
    norm_num at h
    nlinarith
  have h := (expConv_restart (x₀ := 0) (a := 230) (t := 240) (L := 0) (U := 23 / 10 ^ 9)
    (by norm_num) (by norm_num) (hc.intervalIntegrable _ _)
    (fun w hw ↦ ⟨(G.realPath w).property.1 i, hx2 w hw⟩)).2
  have hr0 : 0 ≤ expConv 1 0 (fun s ↦ mindActivity (G.state s) i) 230 := by
    rw [← S.trace i (by norm_num)]
    exact (S.trace_box hn hb 230 ⟨by norm_num, by norm_num⟩ i).1
  have he := exp_neg_ten_lt
  have hp := Real.exp_pos (-10)
  norm_num at h
  nlinarith

end
end MindFormal.A910SearchReturns
