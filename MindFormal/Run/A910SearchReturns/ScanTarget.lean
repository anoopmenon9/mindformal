import MindFormal.Run.A910SearchReturns.ScanItems
set_option linter.style.header false
set_option linter.style.longLine false

/-! The scan family at its releases: in the distractor phase the next act's
activity is at least 17/10⁷ and the accept act's at most 3/10⁸; thirty units
after the target feature appears, the accept act's activity is at least
28/10⁷ and the next act's at most 3/10⁸. -/

namespace MindFormal.A910SearchReturns
noncomputable section
open Set MeasureTheory MindFormal.CompanionNoisePilot
open scoped NNReal

variable {G : PhysicalGlobalData 4 1 Unit Unit} {n K : ℕ} {b T₁ : ℝ}
/-- A convolution whose target is at most U ≥ 0 on (a,t) decays to within U. -/
theorem scan_M_decay {a t U : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (i : Fin 4) (hU0 : 0 ≤ U)
    (hU : ∀ w ∈ Ioo a t, G.target i w ≤ U) :
    scanM G i t ≤ Real.exp (-(t - a)) * scanM G i a + U := by
  have h := (expConv_restart (x₀ := 0) (L := 0) (U := U) ha hat
    (G.target_integrable i (by linarith)) (fun w hw ↦ ⟨scan_tgt_nonneg i w, hU w hw⟩)).2
  have hp := Real.exp_pos (-(t - a))
  have h' : scanM G i t ≤ Real.exp (-(t - a)) * scanM G i a + U * (1 - Real.exp (-(t - a))) := h
  nlinarith

/-- A convolution whose target is at most U on (a,t) stays below max(M(a),U). -/
theorem scan_M_max {a t U : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (i : Fin 4)
    (hU : ∀ w ∈ Ioo a t, G.target i w ≤ U) : scanM G i t ≤ max (scanM G i a) U :=
  expConv_restart_max (x₀ := 0) ha hat (G.target_integrable i (by linarith))
    (fun w _ ↦ scan_tgt_nonneg i w) hU

variable (S : ScanSetup G n K) (hn : ScanNoise G b) (hb : b ≤ 1 / 10 ^ 8)
include S hn hb

/-- An unpresented content's target is at most any bound on its prediction. -/
theorem ScanSetup.unpres_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 780) {i : Fin 4} (hu : G.input s i = 0)
    {U : ℝ} (hP : |scanPred (G.state s) i| ≤ U) : G.target i s ≤ U := by
  rw [S.target_J hn hb i hs]
  refine (tgt4_le_own (by norm_num) (scanJ_nonneg s)).trans ?_
  unfold scanJ; rw [hu, zero_add]
  exact max_le ((le_abs_self _).trans hP) ((abs_nonneg _).trans hP)

/-- An unpresented content whose prediction is below g has target zero. -/
theorem ScanSetup.unpres_zero {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 780) {i : Fin 4} (hu : G.input s i = 0)
    (hP : |scanPred (G.state s) i| < 1 / 500000) : G.target i s = 0 := by
  rw [S.target_J hn hb i hs]
  exact tgt4_zero (scanJ_nonneg s) (by
    unfold scanJ; rw [hu, zero_add]
    exact max_lt ((le_abs_self _).trans_lt hP) (by norm_num))

omit hn hb in
/-- Every convolution is at most 1. -/
theorem ScanSetup.M_le_one (i : Fin 4) {t : ℝ} (ht : 0 ≤ t) : scanM G i t ≤ 1 :=
  (expConv_bounds (M := 1) one_pos ht le_rfl (G.target_integrable i ht)
    (fun w _ ↦ scan_tgt_nonneg i w) (fun w _ ↦ S.tgt_le_one i w)).2.trans (max_le (by norm_num) le_rfl)

/-- The prediction bound from four weighted activities. -/
theorem ScanSetup.pred_le4 {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 780) (i : Fin 4) {w0 w1 w2 w3 X0 X1 X2 X3 : ℝ}
    (h0 : |mindRelation (G.state s) i 0| ≤ w0) (h1 : |mindRelation (G.state s) i 1| ≤ w1)
    (h2 : |mindRelation (G.state s) i 2| ≤ w2) (h3 : |mindRelation (G.state s) i 3| ≤ w3)
    (g0 : mindActivity (G.state s) 0 ≤ X0) (g1 : mindActivity (G.state s) 1 ≤ X1)
    (g2 : mindActivity (G.state s) 2 ≤ X2) (g3 : mindActivity (G.state s) 3 ≤ X3) :
    |scanPred (G.state s) i| ≤ w0 * X0 + w1 * X1 + w2 * X2 + w3 * X3 := by
  obtain ⟨-, hx, -⟩ := S.box_at hn hb hs
  have e (j : Fin 4) (wj Xj : ℝ) (hw : |mindRelation (G.state s) i j| ≤ wj)
      (hX : mindActivity (G.state s) j ≤ Xj) :
      |mindRelation (G.state s) i j * mindActivity (G.state s) j| ≤ wj * Xj := by
    rw [abs_mul, abs_of_nonneg (hx j).1]
    exact mul_le_mul hw hX (hx j).1 ((abs_nonneg _).trans hw)
  unfold scanPred
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [Fin.sum_univ_four]
  linarith [e 0 w0 X0 h0 g0, e 1 w1 X1 h1 g1, e 2 w2 X2 h2 g2, e 3 w3 X3 h3 g3]

variable (hT : T₁ ∈ Icc (450 : ℝ) 750) (hd : ∀ s ∈ Icc (440 : ℝ) T₁, G.input s = dOnly)
include hT hd

/-- In the distractor phase the next act is at least 17/10⁷ active from 450. -/
theorem ScanSetup.next_lower {t : ℝ} (ht : t ∈ Icc (450 : ℝ) T₁) :
    17 / 10 ^ 7 ≤ mindActivity (G.state t) 3 := by
  have h := (expConv_restart (x₀ := 0) (a := 446) (t := t) (L := 19 / 10000000) (U := 1)
    (by norm_num) (by linarith [ht.1]) (G.target_integrable 3 (by linarith [ht.1]))
    (fun w hw ↦ ⟨S.next_target hn hb hT hd ⟨hw.1, lt_of_lt_of_le hw.2 ht.2⟩ |>.trans_eq' rfl |>
      fun h ↦ by
        by_cases hwT : w < T₁
        · exact S.next_target hn hb hT hd ⟨hw.1, hwT⟩
        · exact absurd (lt_of_lt_of_le hw.2 ht.2) hwT, S.tgt_le_one 3 w⟩)).1
  have hm : 0 ≤ expConv 1 0 (G.target 3) 446 := scan_M_nonneg 3 (by norm_num)
  have he : Real.exp (-(t - 446)) ≤ Real.exp (-3) := exp_neg_le_of_ge (by linarith [ht.1])
  have he3 := exp_neg_three_lt
  have hp := Real.exp_pos (-(t - 446))
  have hnear := abs_le.mp (S.near hn 3 (t := t) ⟨by linarith [ht.1], by linarith [ht.2, hT.2]⟩)
  change _ ≤ scanM G 3 t at h
  nlinarith [scan_b_nonneg hn]

/-- In the distractor phase the accept act is at most 3/10⁸ active from 240. -/
theorem ScanSetup.accept_quiet {t : ℝ} (ht : t ∈ Icc (240 : ℝ) T₁) :
    mindActivity (G.state t) 2 ≤ 3 / 10 ^ 8 := by
  have hI := S.inter_small hn hb (scan_hT' hT) hd
  have hq := S.quiet_facts hn hb (scan_hT' hT) hd (t := T₁) (fun w hw i j hij ↦
    (hI w hw i j hij).trans (by norm_num)) le_rfl
  exact (hq t ⟨by linarith [ht.1], ht.2⟩ 2 (by unfold quietAt; simp [show ¬ t < 240 by
    linarith [ht.1], blk2])).1

variable (hf : ∀ s ∈ Ioc T₁ (T₁ + 30), G.input s = fOnly)
include hf

/-- During the target item the act contents stay at most 68/10000 active. -/
theorem ScanSetup.acts_item {t : ℝ} (ht : t ∈ Icc T₁ (T₁ + 30)) (i : Fin 4) (hi : i = 2 ∨ i = 3) :
    mindActivity (G.state t) i ≤ 68 / 10000 := by
  have hT780 : T₁ + 30 ≤ 780 := by linarith [hT.2]
  have hm := S.unpresented_M hn hb (a := T₁) (t := t) (by linarith [hT.1]) ht.1 (by linarith [ht.2])
    (i := i) (fun s hs ↦ by rw [hf s ⟨hs.1, hs.2.le.trans ht.2⟩]; rcases hi with h | h <;> simp [h, fOnly])
  have hxT : mindActivity (G.state T₁) i ≤ 67 / 10000 := by
    rcases hi with h | h
    · subst h; exact (S.accept_quiet hn hb hT hd ⟨by linarith [hT.1], le_rfl⟩).trans (by norm_num)
    · subst h; exact S.next_upper hn hb hT hd ⟨by linarith [hT.1], le_rfl⟩
  have hnT := abs_le.mp (S.near hn i (t := T₁) ⟨by linarith [hT.1], by linarith [hT.2]⟩)
  have hnt := abs_le.mp (S.near hn i (t := t) ⟨by linarith [hT.1, ht.1], by linarith [ht.2]⟩)
  have hb0 := scan_b_nonneg hn
  have : scanM G i T₁ ≤ 67 / 10000 + 2 * b := by linarith
  have := hm.trans (max_le_max this le_rfl)
  have : max (67 / 10000 + 2 * b) (1 / 250) ≤ 67 / 10000 + 2 / 10 ^ 8 := max_le (by linarith) (by norm_num)
  linarith

/-- During the target item the cross-block links into the act contents stay within 2/10⁷. -/
theorem ScanSetup.act_inter {t : ℝ} (ht : t ∈ Icc T₁ (T₁ + 30)) {i j : Fin 4} (hi : i = 2 ∨ i = 3)
    (hij : blk2 j ≠ blk2 i) : |mindRelation (G.state t) i j| ≤ 2 / 10 ^ 7 := by
  have hT780 : T₁ + 30 ≤ 780 := by linarith [hT.2]
  have hI := S.inter_small hn hb (scan_hT' hT) hd
  have hWT := hI T₁ ⟨by linarith [hT.1], le_rfl⟩ i j hij
  have hinc := G.coord_bound_from (.inl (i, j)) rfl (K := 1 / 1000000 * (55 / 10000))
    (a := T₁) (t := t) (by linarith [hT.1]) ht.1 (fun s hs ↦ by
      have hs' : s ∈ Icc (0 : ℝ) 780 := ⟨by linarith [hs.1, hT.1], by linarith [hs.2, ht.2]⟩
      obtain ⟨hW, hx, hr⟩ := S.box_at hn hb hs'
      have hp := abs_le.mp (scanPred_abs_le (hW i) (fun c ↦ (hx c).1))
      have htot := S.tot_le hn hb hs'
      have hxi := S.acts_item hn hb hT hd hf (t := s) ⟨hs.1.le, hs.2.le.trans ht.2⟩ i hi
      have hui : G.input s i = 0 := by
        rw [hf s ⟨hs.1, hs.2.le.trans ht.2⟩]; rcases hi with h | h <;> simp [h, fOnly]
      rw [S.drift_eq hn hb i j hs', hui, zero_sub, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 1000000)]
      have hWij := abs_le.mp (hW i j)
      have e1 : |1 / 2 * mindTrace (G.state s) j () * -scanPred (G.state s) i| ≤ 1 / 2 * (4 / 1000) := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg (hr j).1]
        have : |scanPred (G.state s) i| ≤ 4 / 1000 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
        have := mul_le_mul (hr j).2 this (abs_nonneg _) (by norm_num)
        nlinarith
      have e2 : |1 / 2 * mindActivity (G.state s) i * (mindTrace (G.state s) j () -
          mindRelation (G.state s) i j)| ≤ 1 / 2 * (68 / 10000 * (1 + 1 / 1000)) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg (hx i).1]
        have h2 : |mindTrace (G.state s) j () - mindRelation (G.state s) i j| ≤ 1 + 1 / 1000 := by
          rw [abs_le]; constructor <;> linarith [(hr j).1, (hr j).2]
        have := mul_le_mul hxi h2 (abs_nonneg _) (by norm_num)
        nlinarith
      have := abs_add_le (1 / 2 * mindTrace (G.state s) j () * -scanPred (G.state s) i)
        (1 / 2 * mindActivity (G.state s) i * (mindTrace (G.state s) j () - mindRelation (G.state s) i j))
      linarith)
  have hξt := abs_le.mp (hn t ⟨by linarith [ht.1, hT.1], by linarith [ht.2]⟩ (.inl (i, j)))
  have hξT := abs_le.mp (hn T₁ ⟨by linarith [hT.1], by linarith [hT.2]⟩ (.inl (i, j)))
  have hd' : |G.driver t.toNNReal (.inl (i, j)) - G.driver T₁.toNNReal (.inl (i, j))| ≤ 2 / 10 ^ 8 := by
    rw [abs_le]; constructor <;> linarith
  have := abs_sub_abs_le_abs_sub (mindRelation (G.state t) i j) (mindRelation (G.state T₁) i j)
  change |G.state t (.inl (i, j)) - G.state T₁ (.inl (i, j))| ≤ _ at hinc
  change _ ≤ |G.state t (.inl (i, j)) - G.state T₁ (.inl (i, j))| at this
  nlinarith [ht.2]


omit hd in
/-- Ten units into the target item the distractor's convolution is at most 4125/10⁶. -/
theorem ScanSetup.item_d10 : scanM G 1 (T₁ + 10) ≤ 4125 / 1000000 := by
  have h := scan_M_decay (a := T₁) (t := T₁ + 10) (U := 1 / 250) (by linarith [hT.1]) (by linarith) 1
    (by norm_num) (fun w hw ↦ S.unpresented_target hn hb ⟨by linarith [hw.1, hT.1], by linarith [hw.2, hT.2]⟩
      (by rw [hf w ⟨hw.1, by linarith [hw.2]⟩]; simp [fOnly]))
  have h1 := S.M_le_one 1 (t := T₁) (by linarith [hT.1])
  have he : Real.exp (-(T₁ + 10 - T₁)) = Real.exp (-10) := by ring_nf
  rw [he] at h
  have he10 := exp_neg_ten_lt
  have h0 := scan_M_nonneg (G := G) 1 (t := T₁) (by linarith [hT.1])
  nlinarith [Real.exp_pos (-10)]

omit hd in
/-- From ten units into the target item the distractor is at most 4126/10⁶ active. -/
theorem ScanSetup.item_d_late {t : ℝ} (ht : t ∈ Icc (T₁ + 10) (T₁ + 30)) :
    mindActivity (G.state t) 1 ≤ 4126 / 1000000 := by
  have hm := scan_M_max (a := T₁ + 10) (t := t) (U := 1 / 250) (by linarith [hT.1]) ht.1 1
    (fun w hw ↦ S.unpresented_target hn hb ⟨by linarith [hw.1, hT.1], by linarith [hw.2, ht.2, hT.2]⟩
      (by rw [hf w ⟨by linarith [hw.1], by linarith [hw.2, ht.2]⟩]; simp [fOnly]))
  have h10 := S.item_d10 hn hb hT hf
  have := abs_le.mp (S.near hn 1 (t := t) ⟨by linarith [ht.1, hT.1], by linarith [ht.2, hT.2]⟩)
  have : max (scanM G 1 (T₁ + 10)) (1 / 250) ≤ 4125 / 1000000 := max_le h10 (by norm_num)
  linarith

/-- From ten units into the target item the total activity is at most 10178/10⁴. -/
theorem ScanSetup.item_tot {t : ℝ} (ht : t ∈ Icc (T₁ + 10) (T₁ + 30)) :
    scanTot (G.state t) ≤ 10178 / 10000 := by
  have hs : t ∈ Icc (0 : ℝ) 780 := ⟨by linarith [ht.1, hT.1], by linarith [ht.2, hT.2]⟩
  have hti : t ∈ Icc T₁ (T₁ + 30) := ⟨by linarith [ht.1], ht.2⟩
  obtain ⟨-, hx, -⟩ := S.box_at hn hb hs
  have h1 := S.item_d_late hn hb hT hf ht
  have h2 := S.acts_item hn hb hT hd hf hti 2 (Or.inl rfl)
  have h3 := S.acts_item hn hb hT hd hf hti 3 (Or.inr rfl)
  unfold scanTot; simp only [Fin.sum_univ_four]
  linarith [(hx 0).2]

/-- Twenty units into the target item the distractor's convolution is at most 10184/10⁷. -/
theorem ScanSetup.item_d20 : scanM G 1 (T₁ + 20) ≤ 10184 / 10000000 := by
  have h := scan_M_decay (a := T₁ + 10) (t := T₁ + 20) (U := 10178 / 10000000) (by linarith [hT.1])
    (by linarith) 1 (by norm_num) (fun w hw ↦ by
      have hw' : w ∈ Icc (0 : ℝ) 780 := ⟨by linarith [hw.1, hT.1], by linarith [hw.2, hT.2]⟩
      obtain ⟨hW, hx, -⟩ := S.box_at hn hb hw'
      refine S.unpres_le hn hb hw' (by rw [hf w ⟨by linarith [hw.1], by linarith [hw.2]⟩]; simp [fOnly]) ?_
      refine (scanPred_abs_le (hW 1) (fun c ↦ (hx c).1)).trans ?_
      have := S.item_tot hn hb hT hd hf (t := w) ⟨hw.1.le, by linarith [hw.2]⟩
      have h0 := (S.tot_le hn hb hw').1
      nlinarith)
  have h10 := S.item_d10 hn hb hT hf
  have he : Real.exp (-(T₁ + 20 - (T₁ + 10))) = Real.exp (-10) := by ring_nf
  rw [he] at h
  have he10 := exp_neg_ten_lt
  have h0 := scan_M_nonneg (G := G) 1 (t := T₁ + 10) (by linarith [hT.1])
  nlinarith [Real.exp_pos (-10)]

/-- From twenty units into the target item the distractor is at most 10185/10⁷ active. -/
theorem ScanSetup.item_d_last {t : ℝ} (ht : t ∈ Icc (T₁ + 20) (T₁ + 30)) :
    mindActivity (G.state t) 1 ≤ 10185 / 10000000 := by
  have hm := scan_M_max (a := T₁ + 20) (t := t) (U := 10178 / 10000000) (by linarith [hT.1]) ht.1 1
    (fun w hw ↦ by
      have hw' : w ∈ Icc (0 : ℝ) 780 := ⟨by linarith [hw.1, hT.1], by linarith [hw.2, ht.2, hT.2]⟩
      obtain ⟨hW, hx, -⟩ := S.box_at hn hb hw'
      refine S.unpres_le hn hb hw' (by rw [hf w ⟨by linarith [hw.1], by linarith [hw.2, ht.2]⟩]; simp [fOnly]) ?_
      refine (scanPred_abs_le (hW 1) (fun c ↦ (hx c).1)).trans ?_
      have := S.item_tot hn hb hT hd hf (t := w) ⟨by linarith [hw.1], by linarith [hw.2, ht.2]⟩
      have h0 := (S.tot_le hn hb hw').1
      nlinarith)
  have h20 := S.item_d20 hn hb hT hd hf
  have := abs_le.mp (S.near hn 1 (t := t) ⟨by linarith [ht.1, hT.1], by linarith [ht.2, hT.2]⟩)
  have : max (scanM G 1 (T₁ + 20)) (10178 / 10000000) ≤ 10184 / 10000000 := max_le h20 (by norm_num)
  linarith

/-- The next act's prediction during the target item, from bounds on the distractor and itself. -/
theorem ScanSetup.item_next_pred {s Xd XX : ℝ} (hs : s ∈ Icc T₁ (T₁ + 30))
    (hXd : mindActivity (G.state s) 1 ≤ Xd) (hXX : mindActivity (G.state s) 3 ≤ XX) :
    |scanPred (G.state s) 3| ≤ 2 / 10 ^ 7 * 1 + 1 / 1000 * Xd + 2 / 10 ^ 7 * (68 / 10000) +
      1 / 1000 * XX := by
  have hs' : s ∈ Icc (0 : ℝ) 780 := ⟨by linarith [hs.1, hT.1], by linarith [hs.2, hT.2]⟩
  obtain ⟨hW, hx, -⟩ := S.box_at hn hb hs'
  exact S.pred_le4 hn hb hs' 3
    (S.act_inter hn hb hT hd hf hs (Or.inr rfl) (by decide)) (hW 3 1)
    (S.act_inter hn hb hT hd hf hs (Or.inr rfl) (by decide)) (hW 3 3)
    (hx 0).2.le hXd (S.acts_item hn hb hT hd hf hs 2 (Or.inl rfl)) hXX

/-- Twenty units into the target item the next act's convolution is at most 12/10⁶. -/
theorem ScanSetup.item_X20 : scanM G 3 (T₁ + 20) ≤ 12 / 1000000 := by
  have h := scan_M_decay (a := T₁ + 10) (t := T₁ + 20) (U := 1113 / 100000000) (by linarith [hT.1])
    (by linarith) 3 (by norm_num) (fun w hw ↦ by
      have hw' : w ∈ Icc (0 : ℝ) 780 := ⟨by linarith [hw.1, hT.1], by linarith [hw.2, hT.2]⟩
      have hwi : w ∈ Icc T₁ (T₁ + 30) := ⟨by linarith [hw.1], by linarith [hw.2]⟩
      refine S.unpres_le hn hb hw' (by rw [hf w ⟨by linarith [hw.1], by linarith [hw.2]⟩]; simp [fOnly]) ?_
      refine (S.item_next_pred hn hb hT hd hf hwi
        (S.item_d_late hn hb hT hf ⟨hw.1.le, by linarith [hw.2]⟩)
        (S.acts_item hn hb hT hd hf hwi 3 (Or.inr rfl))).trans ?_
      norm_num)
  have hx10 := S.acts_item hn hb hT hd hf (t := T₁ + 10) ⟨by linarith, by linarith⟩ 3 (Or.inr rfl)
  have hn10 := abs_le.mp (S.near hn 3 (t := T₁ + 10) ⟨by linarith [hT.1], by linarith [hT.2]⟩)
  have he : Real.exp (-(T₁ + 20 - (T₁ + 10))) = Real.exp (-10) := by ring_nf
  rw [he] at h
  have he10 := exp_neg_ten_lt
  have h0 := scan_M_nonneg (G := G) 3 (t := T₁ + 10) (by linarith [hT.1])
  have hM : scanM G 3 (T₁ + 10) ≤ 68 / 10000 + 2 / 10 ^ 8 := by linarith
  nlinarith [Real.exp_pos (-10)]

/-- From twenty units into the target item the next act is at most 1203/10⁸ active. -/
theorem ScanSetup.item_X_late {t : ℝ} (ht : t ∈ Icc (T₁ + 20) (T₁ + 30)) :
    mindActivity (G.state t) 3 ≤ 1203 / 100000000 := by
  have hm := scan_M_max (a := T₁ + 20) (t := t) (U := 81 / 10000000) (by linarith [hT.1]) ht.1 3
    (fun w hw ↦ by
      have hw' : w ∈ Icc (0 : ℝ) 780 := ⟨by linarith [hw.1, hT.1], by linarith [hw.2, ht.2, hT.2]⟩
      have hwi : w ∈ Icc T₁ (T₁ + 30) := ⟨by linarith [hw.1], by linarith [hw.2, ht.2]⟩
      refine S.unpres_le hn hb hw' (by rw [hf w ⟨by linarith [hw.1], by linarith [hw.2, ht.2]⟩]; simp [fOnly]) ?_
      refine (S.item_next_pred hn hb hT hd hf hwi
        (S.item_d_last hn hb hT hd hf ⟨hw.1.le, by linarith [hw.2, ht.2]⟩)
        (S.acts_item hn hb hT hd hf hwi 3 (Or.inr rfl))).trans ?_
      norm_num)
  have h20 := S.item_X20 hn hb hT hd hf
  have := abs_le.mp (S.near hn 3 (t := t) ⟨by linarith [ht.1, hT.1], by linarith [ht.2, hT.2]⟩)
  have : max (scanM G 3 (T₁ + 20)) (81 / 10000000) ≤ 12 / 1000000 := max_le h20 (by norm_num)
  linarith

/-- Thirty units after the target item appears the next act is at most 3/10⁸ active. -/
theorem ScanSetup.item_next_end : mindActivity (G.state (T₁ + 30)) 3 ≤ 3 / 10 ^ 8 := by
  have h := scan_M_decay (a := T₁ + 20) (t := T₁ + 30) (U := 0) (by linarith [hT.1])
    (by linarith) 3 le_rfl (fun w hw ↦ by
      have hw' : w ∈ Icc (0 : ℝ) 780 := ⟨by linarith [hw.1, hT.1], by linarith [hw.2, hT.2]⟩
      have hwi : w ∈ Icc T₁ (T₁ + 30) := ⟨by linarith [hw.1], by linarith [hw.2]⟩
      refine (S.unpres_zero hn hb hw' (by rw [hf w ⟨by linarith [hw.1], by linarith [hw.2]⟩]; simp [fOnly])
        ((S.item_next_pred hn hb hT hd hf hwi
          (S.item_d_last hn hb hT hd hf ⟨hw.1.le, by linarith [hw.2]⟩)
          (S.item_X_late hn hb hT hd hf ⟨hw.1.le, by linarith [hw.2]⟩)).trans_lt (by norm_num))).le)
  have h20 := S.item_X20 hn hb hT hd hf
  have he : Real.exp (-(T₁ + 30 - (T₁ + 20))) = Real.exp (-10) := by ring_nf
  rw [he] at h
  have he10 := exp_neg_ten_lt
  have h0 := scan_M_nonneg (G := G) 3 (t := T₁ + 20) (by linarith [hT.1])
  have := abs_le.mp (S.near hn 3 (t := T₁ + 30) ⟨by linarith [hT.1], by linarith [hT.2]⟩)
  have hM : scanM G 3 (T₁ + 30) ≤ 15 / 10 ^ 10 := by nlinarith [Real.exp_pos (-10)]
  linarith

/-- From three units into the target item the accept act's target is at least 17/10⁷. -/
theorem ScanSetup.item_accept_target {s : ℝ} (hs : s ∈ Ioo (T₁ + 3) (T₁ + 30)) :
    17 / 10000000 ≤ G.target 2 s := by
  have hs' : s ∈ Icc (0 : ℝ) 780 := ⟨by linarith [hs.1, hT.1], by linarith [hs.2, hT.2]⟩
  have hsi : s ∈ Icc T₁ (T₁ + 30) := ⟨by linarith [hs.1], hs.2.le⟩
  obtain ⟨hW, hx, -⟩ := S.box_at hn hb hs'
  have hu : G.input s = fOnly := hf s ⟨by linarith [hs.1], hs.2.le⟩
  have hxf := S.single_activity hn hb (a := T₁) (t := s) (by linarith [hT.1]) hs.1.le
    (by linarith [hs.2, hT.2]) (p := 0) (fun w hw k ↦ by
      rw [hf w ⟨hw.1, by linarith [hw.2, hs.2]⟩]; rfl)
  have hWAf := S.trained_link hn hb (a := 0) (i := 2) (j := 0) (by norm_num) (by norm_num)
    (by decide) (fun w hw k ↦ by
      rw [S.input_E1 ⟨by linarith [hw.1], by linarith [hw.2]⟩ (by linarith [hw.2]) k]
      fin_cases k <;> simp) (t := s) ⟨by linarith [hs.1, hT.1], by linarith [hs.2, hT.2]⟩
  have hWAd := abs_le.mp (S.act_inter hn hb hT hd hf hsi (i := 2) (j := 1) (Or.inl rfl) (by decide))
  have hWAX := abs_le.mp (S.act_inter hn hb hT hd hf hsi (i := 2) (j := 3) (Or.inl rfl) (by decide))
  have hWAA := abs_le.mp (hW 2 2)
  have hxA := S.acts_item hn hb hT hd hf hsi 2 (Or.inl rfl)
  have hxX := S.acts_item hn hb hT hd hf hsi 3 (Or.inr rfl)
  have hpred : 14601 / 1000000000 - 2 / 10 ^ 7 - 1 / 1000 * (68 / 10000) - 2 / 10 ^ 7 * (68 / 10000) ≤
      scanPred (G.state s) 2 := by
    unfold scanPred
    simp only [Fin.sum_univ_four]
    have h0 : 157 / 5000000 * (93 / 200) ≤ mindRelation (G.state s) 2 0 * mindActivity (G.state s) 0 :=
      mul_le_mul hWAf hxf (by norm_num) (by linarith)
    have h1 : -(2 / 10 ^ 7) ≤ mindRelation (G.state s) 2 1 * mindActivity (G.state s) 1 := by
      nlinarith [(hx 1).1, (hx 1).2]
    have h2 : -(1 / 1000 * (68 / 10000)) ≤ mindRelation (G.state s) 2 2 * mindActivity (G.state s) 2 := by
      nlinarith [(hx 2).1]
    have h3 : -(2 / 10 ^ 7 * (68 / 10000)) ≤ mindRelation (G.state s) 2 3 * mindActivity (G.state s) 3 := by
      nlinarith [(hx 3).1]
    norm_num at h0 ⊢
    linarith
  have hJ2 : 14601 / 1000000000 - 2 / 10 ^ 7 - 1 / 1000 * (68 / 10000) - 2 / 10 ^ 7 * (68 / 10000) ≤
      scanJ G s 2 := by
    unfold scanJ
    rw [hu]
    simp only [fOnly, show (2 : Fin 4) ≠ 0 by decide, ite_false, zero_add]
    exact hpred.trans (le_max_left _ _)
  have hJn := S.J_near hn hb hs'
  have hsum : ∑ k, scanJ G s k ≤ (1 + 1 / 250) + 3 * (1 / 250) := by
    calc _ ≤ ∑ k : Fin 4, (fOnly k + 1 / 250) := Finset.sum_le_sum fun k _ ↦ by
          have := (hJn k).2; rw [hu] at this; exact this
      _ = _ := by simp [Fin.sum_univ_four, fOnly]; norm_num
  rw [S.target_J hn hb 2 hs']
  refine le_trans ?_ (tgt4_lower (J := scanJ G s) (i := 2) (a := 14601 / 1000000000 - 2 / 10 ^ 7 -
    1 / 1000 * (68 / 10000) - 2 / 10 ^ 7 * (68 / 10000)) (S := (1 + 1 / 250) + 3 * (1 / 250))
    (by norm_num) hJ2 (scanJ_nonneg s) hsum)
  norm_num

/-- Thirty units after the target item appears the accept act is at least 15/10⁷ active. -/
theorem ScanSetup.item_accept_end : 15 / 10000000 ≤ mindActivity (G.state (T₁ + 30)) 2 := by
  have h := (expConv_restart (x₀ := 0) (a := T₁ + 3) (t := T₁ + 30) (L := 17 / 10000000) (U := 1)
    (by linarith [hT.1]) (by linarith) (G.target_integrable 2 (by linarith [hT.1]))
    (fun w hw ↦ ⟨S.item_accept_target hn hb hT hd hf hw, S.tgt_le_one 2 w⟩)).1
  have hm : 0 ≤ expConv 1 0 (G.target 2) (T₁ + 3) := scan_M_nonneg 2 (by linarith [hT.1])
  have he : Real.exp (-(T₁ + 30 - (T₁ + 3))) ≤ Real.exp (-3) := exp_neg_le_of_ge (by linarith)
  have he3 := exp_neg_three_lt
  have hp := Real.exp_pos (-(T₁ + 30 - (T₁ + 3)))
  have hnear := abs_le.mp (S.near hn 2 (t := T₁ + 30) ⟨by linarith [hT.1], by linarith [hT.2]⟩)
  change _ ≤ scanM G 2 (T₁ + 30) at h
  nlinarith [scan_b_nonneg hn]
end
end MindFormal.A910SearchReturns
