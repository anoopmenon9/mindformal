import MindFormal.Run.A910SearchReturns.ScanInter
set_option linter.style.header false
set_option linter.style.longLine false

/-! The scan family's items. While the world presents the distractor feature
(from 440 to T₁) the next act's activity is at least 9/5·10⁻⁶ at every time
from 450 and the accept act's at most 3/10⁸. When the target feature is
presented on (T₁,T₁+30], the accept act's activity at T₁+30 is at least
29/10⁷ and the next act's at most 3/10⁸. -/

namespace MindFormal.A910SearchReturns
noncomputable section
open Set MeasureTheory MindFormal.CompanionNoisePilot
open scoped NNReal

/-- The target-only input. -/
def fOnly (k : Fin 4) : ℝ := if k = 0 then 1 else 0

theorem scan_hT' {T₁ : ℝ} (hT : T₁ ∈ Icc (450 : ℝ) 750) : T₁ ∈ Icc (440 : ℝ) 780 :=
  ⟨by linarith [hT.1], by linarith [hT.2]⟩

variable {G : PhysicalGlobalData 4 1 Unit Unit} {n K : ℕ} {b T₁ : ℝ}
variable (S : ScanSetup G n K) (hn : ScanNoise G b) (hb : b ≤ 1 / 10 ^ 8)
include S hn hb

/-- With one content presented at 1, its target is at least 49/100. -/
theorem ScanSetup.single_target {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 780) {p : Fin 4}
    (hu : ∀ k, G.input s k = if k = p then 1 else 0) : 49 / 100 ≤ G.target p s := by
  have hJ := S.J_near hn hb hs
  have hsum : ∑ k, scanJ G s k ≤ (1 + 1 / 250) + 3 * (1 / 250) := by
    have e : ∀ k, scanJ G s k ≤ (if k = p then (1 : ℝ) else 0) + 1 / 250 := by
      intro k; have := (hJ k).2; rw [hu k] at this; exact this
    calc _ ≤ ∑ k : Fin 4, ((if k = p then (1 : ℝ) else 0) + 1 / 250) := Finset.sum_le_sum fun k _ ↦ e k
      _ = _ := by rw [Finset.sum_add_distrib]; simp; norm_num
  have hJp := (hJ p).1
  rw [hu p] at hJp
  simp only [ite_true] at hJp
  rw [S.target_J hn hb p hs]
  refine le_trans ?_ (tgt4_lower (J := scanJ G s) (i := p) (a := 1 - 1 / 250)
    (S := (1 + 1 / 250) + 3 * (1 / 250)) (by norm_num) hJp (scanJ_nonneg s) hsum)
  norm_num

/-- Three units into a single presentation the presented content is at least 93/200 active. -/
theorem ScanSetup.single_activity {a t : ℝ} (ha : 0 ≤ a) (hat : a + 3 ≤ t) (ht : t ≤ 780) {p : Fin 4}
    (hu : ∀ s ∈ Ioo a t, ∀ k, G.input s k = if k = p then 1 else 0) :
    93 / 200 ≤ mindActivity (G.state t) p := by
  have ht0 : 0 ≤ t := by linarith
  have h := (expConv_restart (x₀ := 0) (a := a) (t := t) (L := 49 / 100) (U := 1) ha (by linarith)
    (G.target_integrable p ht0)
    (fun w hw ↦ ⟨S.single_target hn hb ⟨by linarith [hw.1], by linarith [hw.2]⟩ (hu w hw),
      S.tgt_le_one p w⟩)).1
  have hm : 0 ≤ expConv 1 0 (G.target p) a := scan_M_nonneg p ha
  have he : Real.exp (-(t - a)) ≤ Real.exp (-3) := exp_neg_le_of_ge (by linarith)
  have he3 := exp_neg_three_lt
  have hp := Real.exp_pos (-(t - a))
  have hnear := abs_le.mp (S.near hn p ⟨ht0, ht⟩)
  change _ ≤ scanM G p t at h
  nlinarith [scan_b_nonneg hn]

/-- An unpresented content's target is at most 1/250 (its own input is its prediction). -/
theorem ScanSetup.unpresented_target {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 780) {i : Fin 4}
    (hu : G.input s i = 0) : G.target i s ≤ 1 / 250 := by
  have hJ := (S.J_near hn hb hs i).2
  rw [hu, zero_add] at hJ
  rw [S.target_J hn hb i hs]
  exact (tgt4_le_own (by norm_num) (scanJ_nonneg s)).trans hJ

/-- An unpresented content: its convolution from a is at most max(M(a), 1/250). -/
theorem ScanSetup.unpresented_M {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ 780) {i : Fin 4}
    (hu : ∀ s ∈ Ioo a t, G.input s i = 0) : scanM G i t ≤ max (scanM G i a) (1 / 250) :=
  expConv_restart_max (x₀ := 0) (a := a) (t := t) (U := 1 / 250) ha hat
    (G.target_integrable i (by linarith)) (fun w _ ↦ scan_tgt_nonneg i w)
    (fun w hw ↦ S.unpresented_target hn hb ⟨by linarith [hw.1], by linarith [hw.2]⟩ (hu w hw))

variable (hT : T₁ ∈ Icc (450 : ℝ) 750) (hd : ∀ s ∈ Icc (440 : ℝ) T₁, G.input s = dOnly)
include hT hd


/-- In the distractor phase the next act's activity is at most 67/10000 from 446. -/
theorem ScanSetup.next_upper {t : ℝ} (ht : t ∈ Icc (446 : ℝ) T₁) :
    mindActivity (G.state t) 3 ≤ 67 / 10000 := by
  have hm := S.unpresented_M hn hb (a := 440) (t := t) (by norm_num) (by linarith [ht.1])
    (by linarith [ht.2, hT.2]) (i := 3) (fun s hs ↦ by
      rw [hd s ⟨hs.1.le, hs.2.le.trans ht.2⟩]; simp [dOnly])
  have h440 : scanM G 3 440 ≤ 1 :=
    (expConv_bounds (M := 1) one_pos (by norm_num) le_rfl (G.target_integrable 3 (by norm_num))
      (fun w _ ↦ scan_tgt_nonneg 3 w) (fun w _ ↦ S.tgt_le_one 3 w)).2.trans (max_le (by norm_num) le_rfl)
  -- the convolution decays from 440 at least like e^{-(t-440)}
  have hdec := (expConv_restart (x₀ := 0) (a := 440) (t := t) (L := 0) (U := 1 / 250) (by norm_num)
    (by linarith [ht.1]) (G.target_integrable 3 (by linarith [ht.1]))
    (fun w hw ↦ ⟨scan_tgt_nonneg 3 w, S.unpresented_target hn hb ⟨by linarith [hw.1],
      by linarith [hw.2, ht.2, hT.2]⟩ (by rw [hd w ⟨hw.1.le, hw.2.le.trans ht.2⟩]; simp [dOnly])⟩)).2
  have he : Real.exp (-(t - 440)) ≤ Real.exp (-6) := exp_neg_le_of_ge (by linarith [ht.1])
  have he6 := exp_neg_six_lt
  have hp := Real.exp_pos (-(t - 440))
  have h440' : expConv 1 0 (G.target 3) 440 ≤ 1 := h440
  have hm0 : 0 ≤ expConv 1 0 (G.target 3) 440 := scan_M_nonneg 3 (by norm_num)
  have hnear := abs_le.mp (S.near hn 3 (t := t) ⟨by linarith [ht.1], by linarith [ht.2, hT.2]⟩)
  change scanM G 3 t ≤ _ at hdec
  nlinarith [scan_b_nonneg hn]

/-- In the distractor phase the next act's target is at least 197/100000000 from 446. -/
theorem ScanSetup.next_target {s : ℝ} (hs : s ∈ Ioo (446 : ℝ) T₁) :
    19 / 10000000 ≤ G.target 3 s := by
  have hs' : s ∈ Icc (0 : ℝ) 780 := ⟨by linarith [hs.1], by linarith [hs.2, hT.2]⟩
  obtain ⟨hW, hx, -⟩ := S.box_at hn hb hs'
  have hI := S.inter_small hn hb (scan_hT' hT) hd
  have hq := S.quiet_facts hn hb (scan_hT' hT) hd (t := T₁) (fun w hw i j hij ↦
    (hI w hw i j hij).trans (by norm_num)) le_rfl
  have hu : G.input s = dOnly := hd s ⟨by linarith [hs.1], hs.2.le⟩
  have hxd := S.single_activity hn hb (a := 440) (t := s) (by norm_num) (by linarith [hs.1])
    (by linarith [hs.2, hT.2]) (p := 1) (fun w hw k ↦ by
      rw [hd w ⟨hw.1.le, hw.2.le.trans hs.2.le⟩]; rfl)
  have hxX := S.next_upper hn hb hT hd ⟨hs.1.le, hs.2.le⟩
  have hWXd := S.trained_link hn hb (a := 240) (i := 3) (j := 1) (by norm_num) (by norm_num)
    (by decide) (fun w hw k ↦ by
      rw [S.input_E2 ⟨by linarith [hw.1], by linarith [hw.2]⟩ hw.1.le (by linarith [hw.2]) k]
      fin_cases k <;> simp) (t := s) ⟨by linarith [hs.1], by linarith [hs.2, hT.2]⟩
  have hqf := (hq s ⟨by linarith [hs.1], hs.2.le⟩ 0 (by unfold quietAt; simp [show ¬ s < 240 by
    linarith [hs.1], blk2])).1
  have hqA := (hq s ⟨by linarith [hs.1], hs.2.le⟩ 2 (by unfold quietAt; simp [show ¬ s < 240 by
    linarith [hs.1], blk2])).1
  have hW30 := abs_le.mp (hI s ⟨by linarith [hs.1], hs.2.le⟩ 3 0 (by decide))
  have hW32 := abs_le.mp (hI s ⟨by linarith [hs.1], hs.2.le⟩ 3 2 (by decide))
  have hW33 := abs_le.mp (hW 3 3)
  have hpred : 146 / 10000000 - 1 / 1000 * (67 / 10000) - 2 * (11 / 10 ^ 9) * (3 / 10 ^ 8) ≤
      scanPred (G.state s) 3 := by
    unfold scanPred
    simp only [Fin.sum_univ_four]
    have h1 : 157 / 5000000 * (93 / 200) ≤ mindRelation (G.state s) 3 1 * mindActivity (G.state s) 1 :=
      mul_le_mul hWXd hxd (by norm_num) (by linarith)
    have h0 : -(11 / 10 ^ 9 * (3 / 10 ^ 8)) ≤ mindRelation (G.state s) 3 0 * mindActivity (G.state s) 0 := by
      nlinarith [(hx 0).1]
    have h2 : -(11 / 10 ^ 9 * (3 / 10 ^ 8)) ≤ mindRelation (G.state s) 3 2 * mindActivity (G.state s) 2 := by
      nlinarith [(hx 2).1]
    have h3 : -(1 / 1000 * (67 / 10000)) ≤ mindRelation (G.state s) 3 3 * mindActivity (G.state s) 3 := by
      nlinarith [(hx 3).1]
    norm_num at h1 ⊢
    linarith
  have hJ3 : 146 / 10000000 - 1 / 1000 * (67 / 10000) - 2 * (11 / 10 ^ 9) * (3 / 10 ^ 8) ≤
      scanJ G s 3 := by
    unfold scanJ
    rw [hu]
    simp only [dOnly, show (3 : Fin 4) ≠ 1 by decide, ite_false, zero_add]
    exact hpred.trans (le_max_left _ _)
  have hJn := S.J_near hn hb hs'
  have hsum : ∑ k, scanJ G s k ≤ (1 + 1 / 250) + 3 * (1 / 250) := by
    calc _ ≤ ∑ k : Fin 4, (dOnly k + 1 / 250) := Finset.sum_le_sum fun k _ ↦ by
          have := (hJn k).2; rw [hu] at this; exact this
      _ = _ := by simp [Fin.sum_univ_four, dOnly]; norm_num
  rw [S.target_J hn hb 3 hs']
  refine le_trans ?_ (tgt4_lower (J := scanJ G s) (i := 3) (a := 146 / 10000000 - 1 / 1000 *
    (67 / 10000) - 2 * (11 / 10 ^ 9) * (3 / 10 ^ 8)) (S := (1 + 1 / 250) + 3 * (1 / 250))
    (by norm_num) hJ3 (scanJ_nonneg s) hsum)
  norm_num

end
end MindFormal.A910SearchReturns
