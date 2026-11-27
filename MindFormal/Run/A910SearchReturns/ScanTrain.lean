import MindFormal.Run.A910SearchReturns.ScanBox
set_option linter.style.header false
set_option linter.style.longLine false

/-! The scan family's training: the first block (0 and 2) presented before
200, the second (1 and 3) on [240,440). Both presented contents of an episode
have targets in [8/25,17/50] there, activities at least 3/10 three units in
and traces at least 7/25 six units in, so the full II writer of the trained
link (2 from 0, 3 from 1) is at least (1/1000000)(17/100) for 194 units;
every writer is at least -(1/1000000)(1/400) everywhere, so both trained
links stay at least 157/5000000 through 780. -/

namespace MindFormal.A910SearchReturns
noncomputable section
open Set MeasureTheory MindFormal.CompanionNoisePilot
open scoped NNReal

/-- The training world. -/
def trainSched (t : ℝ) (i : Fin 4) : ℝ :=
  if t < 200 then (if i = 0 ∨ i = 2 then 1 else 0)
  else if t < 240 then 0 else (if i = 1 ∨ i = 3 then 1 else 0)

variable {G : PhysicalGlobalData 4 1 Unit Unit} {n K : ℕ} {b : ℝ}
variable (S : ScanSetup G n K) (hn : ScanNoise G b) (hb : b ≤ 1 / 10 ^ 8)
include S hn hb

omit hn hb in
theorem ScanSetup.input_train {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 780) (h440 : s < 440) :
    G.input s = trainSched s := by
  rw [S.input s hs]
  funext i
  simp only [scanRead, trainSched, h440, ite_true]

theorem ScanSetup.box_at {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 780) :
    (∀ i j, |mindRelation (G.state s) i j| ≤ 1 / 1000) ∧
    (∀ i, 0 ≤ mindActivity (G.state s) i ∧ mindActivity (G.state s) i < 1) ∧
    (∀ i, 0 ≤ mindTrace (G.state s) i () ∧ mindTrace (G.state s) i () ≤ 1) :=
  ⟨fun i j ↦ (S.link_box hn hb s hs i j).le, S.activity_box hn hb s hs, S.trace_box hn hb s hs⟩

theorem ScanSetup.tot_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 780) :
    0 ≤ scanTot (G.state s) ∧ scanTot (G.state s) ≤ 4 := by
  have hx := (S.box_at hn hb hs).2.1
  unfold scanTot
  refine ⟨Finset.sum_nonneg fun c _ ↦ (hx c).1, ?_⟩
  calc _ ≤ ∑ _c : Fin 4, (1 : ℝ) := Finset.sum_le_sum fun c _ ↦ (hx c).2.le
    _ = 4 := by simp

/-- The transformed inputs lie within 1/250 of the world's input. -/
theorem ScanSetup.J_near {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 780) (k : Fin 4) :
    G.input s k - 1 / 250 ≤ scanJ G s k ∧ scanJ G s k ≤ G.input s k + 1 / 250 := by
  obtain ⟨hW, hx, -⟩ := S.box_at hn hb hs
  have hp := abs_le.mp (scanPred_abs_le (hW k) (fun c ↦ (hx c).1))
  have ht := S.tot_le hn hb hs
  have hu := S.input_bounds s hs k
  unfold scanJ
  constructor
  · exact le_trans (by nlinarith) (le_max_left _ _)
  · exact max_le (by nlinarith) (by linarith)

/-- An episode's presented pair has targets in [8/25,17/50]. -/
theorem ScanSetup.episode_target {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 780) {p q : Fin 4} (hpq : p ≠ q)
    (hu : ∀ k, G.input s k = if k = p ∨ k = q then 1 else 0) (i : Fin 4) (hi : i = p ∨ i = q) :
    8 / 25 ≤ G.target i s ∧ G.target i s ≤ 17 / 50 := by
  have hJ := S.J_near hn hb hs
  have hsum : ∑ k, scanJ G s k ≤ 2 * (1 + 1 / 250) + 2 * (1 / 250) ∧
      2 - 4 * (1 / 250) ≤ ∑ k, scanJ G s k := by
    have e : ∀ k, (if k = p ∨ k = q then (1 : ℝ) else 0) - 1 / 250 ≤ scanJ G s k ∧
        scanJ G s k ≤ (if k = p ∨ k = q then (1 : ℝ) else 0) + 1 / 250 := by
      intro k; have := hJ k; rw [hu k] at this; exact this
    have hcount : ∑ k : Fin 4, (if k = p ∨ k = q then (1 : ℝ) else 0) = 2 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      have : (Finset.univ.filter fun k : Fin 4 ↦ k = p ∨ k = q) = {p, q} := by
        ext k; simp
      rw [this, Finset.card_pair hpq]; norm_num
    constructor
    · calc _ ≤ ∑ k : Fin 4, ((if k = p ∨ k = q then (1 : ℝ) else 0) + 1 / 250) :=
            Finset.sum_le_sum fun k _ ↦ (e k).2
        _ = _ := by rw [Finset.sum_add_distrib, hcount]; simp; norm_num
    · have := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ (e k).1
      rw [Finset.sum_sub_distrib, hcount] at this
      simp at this
      linarith
  have hJi := hJ i
  have hui : G.input s i = 1 := by rw [hu i]; simp [hi]
  rw [hui] at hJi
  rw [S.target_J hn hb i hs]
  constructor
  · refine le_trans ?_ (tgt4_lower (J := scanJ G s) (i := i) (a := 1 - 1 / 250)
      (S := 2 * (1 + 1 / 250) + 2 * (1 / 250)) (by norm_num) hJi.1 (scanJ_nonneg s) hsum.1)
    norm_num
  · refine (tgt4_upper (J := scanJ G s) (i := i) (U := 1 + 1 / 250) (L := 2 - 4 * (1 / 250))
      (scanJ_nonneg s) hJi.2 (by norm_num) hsum.2).trans ?_
    norm_num

omit hn hb in
/-- The first episode's inputs. -/
theorem ScanSetup.input_E1 {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 780) (h : s < 200) (k : Fin 4) :
    G.input s k = if k = 0 ∨ k = 2 then 1 else 0 := by
  rw [S.input_train hs (by linarith)]
  simp [trainSched, h]

omit hn hb in
/-- The second episode's inputs. -/
theorem ScanSetup.input_E2 {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 780) (h1 : 240 ≤ s) (h2 : s < 440)
    (k : Fin 4) : G.input s k = if k = 1 ∨ k = 3 then 1 else 0 := by
  rw [S.input_train hs h2]
  simp [trainSched, not_lt.mpr h1, not_lt.mpr (show (200 : ℝ) ≤ s by linarith)]

/-- Three units into an episode its presented contents are at least 3/10 active. -/
theorem ScanSetup.episode_activity {a t : ℝ} (ha : 0 ≤ a) (hat : a + 3 ≤ t) (ht : t ≤ 780)
    {p q : Fin 4} (hpq : p ≠ q)
    (hu : ∀ s ∈ Ioo a t, ∀ k, G.input s k = if k = p ∨ k = q then 1 else 0) (i : Fin 4)
    (hi : i = p ∨ i = q) : 3 / 10 ≤ mindActivity (G.state t) i := by
  have ht0 : 0 ≤ t := by linarith
  have h := (expConv_restart (x₀ := 0) (a := a) (t := t) (L := 8 / 25) (U := 1) ha (by linarith)
    (G.target_integrable i ht0)
    (fun w hw ↦ ⟨(S.episode_target hn hb ⟨by linarith [hw.1], by linarith [hw.2]⟩ hpq (hu w hw) i
      hi).1, S.tgt_le_one i w⟩)).1
  have hm : 0 ≤ expConv 1 0 (G.target i) a := scan_M_nonneg i ha
  have he : Real.exp (-(t - a)) ≤ Real.exp (-3) := exp_neg_le_of_ge (by linarith)
  have he3 := exp_neg_three_lt
  have hp := Real.exp_pos (-(t - a))
  have hnear := abs_le.mp (S.near hn i ⟨ht0, ht⟩)
  change _ ≤ scanM G i t at h
  nlinarith [scan_b_nonneg hn]

/-- Six units into an episode its presented contents' traces are at least 7/25. -/
theorem ScanSetup.episode_trace {a t : ℝ} (ha : 0 ≤ a) (hat : a + 6 ≤ t) (ht : t ≤ 780)
    {p q : Fin 4} (hpq : p ≠ q)
    (hu : ∀ s ∈ Ioo a t, ∀ k, G.input s k = if k = p ∨ k = q then 1 else 0) (j : Fin 4)
    (hj : j = p ∨ j = q) : 7 / 25 ≤ mindTrace (G.state t) j () := by
  have ht0 : 0 ≤ t := by linarith
  rw [S.trace j ht0]
  have hc : Continuous (fun s ↦ mindActivity (G.state s) j) :=
    (continuous_apply _).comp G.state.continuous
  have h := (expConv_restart (x₀ := 0) (a := a + 3) (t := t) (L := 3 / 10) (U := 1) (by linarith)
    (by linarith) (hc.intervalIntegrable _ _)
    (fun w hw ↦ ⟨S.episode_activity hn hb ha (by linarith [hw.1]) (by linarith [hw.2]) hpq
      (fun s hs ↦ hu s ⟨hs.1, by linarith [hs.2, hw.2]⟩) j hj,
      ((S.box_at hn hb ⟨by linarith [hw.1], by linarith [hw.2]⟩).2.1 j).2.le⟩)).1
  have h3 : 0 ≤ expConv 1 0 (fun s ↦ mindActivity (G.state s) j) (a + 3) :=
    (expConv_bounds (M := 1) one_pos (by linarith) le_rfl (hc.intervalIntegrable _ _)
      (fun w _ ↦ (G.realPath w).property.1 j)
      (fun w hw ↦ ((S.box_at hn hb ⟨hw.1, by linarith [hw.2]⟩).2.1 j).2.le)).1
  have he : Real.exp (-(t - (a + 3))) ≤ Real.exp (-3) := exp_neg_le_of_ge (by linarith)
  have he3 := exp_neg_three_lt
  have hp := Real.exp_pos (-(t - (a + 3)))
  nlinarith

/-- Every writer is at least -(1/1000000)(1/400) on the box. -/
theorem ScanSetup.writer_ge (i j : Fin 4) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 780) :
    -(1 / 1000000 * (1 / 400)) ≤
      assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i, j)) := by
  obtain ⟨hW, hx, hr⟩ := S.box_at hn hb hs
  have hp := abs_le.mp (scanPred_abs_le (hW i) (fun c ↦ (hx c).1))
  have ht := S.tot_le hn hb hs
  have hu := S.input_bounds s hs i
  rw [S.drift_eq hn hb i j hs]
  have hWij := abs_le.mp (hW i j)
  have e1 : -(1 / 250) ≤ mindTrace (G.state s) j () * (G.input s i - scanPred (G.state s) i) := by
    nlinarith [(hr j).1, (hr j).2]
  have e2 : -(1 / 1000) ≤ mindActivity (G.state s) i *
      (mindTrace (G.state s) j () - mindRelation (G.state s) i j) := by
    nlinarith [(hx i).1, (hx i).2, (hr j).1]
  nlinarith

/-- A trained link: the episode on (a, a+200) presents i and j; the link from j to i is
at least 157/5000000 from a+200 to 780. -/
theorem ScanSetup.trained_link {a : ℝ} (ha : 0 ≤ a) (ha2 : a + 200 ≤ 780) {i j : Fin 4} (hij : i ≠ j)
    (hu : ∀ s ∈ Ioo a (a + 200), ∀ k, G.input s k = if k = i ∨ k = j then 1 else 0)
    {t : ℝ} (ht : t ∈ Icc (a + 200) 780) :
    157 / 5000000 ≤ mindRelation (G.state t) i j := by
  have ht0 : 0 ≤ t := by linarith [ht.1]
  rw [S.link i j ht0]
  have hint (c e : ℝ) (hc : 0 ≤ c) (hce : c ≤ e) : IntervalIntegrable
      (fun s ↦ assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i, j))) volume c e :=
    physicalGlobal_drift_coordinate_integrable G (.inl (i, j)) hc hce
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (hint 0 (a + 6) le_rfl
    (by linarith)) (hint (a + 6) (a + 200) (by linarith) (by linarith))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hint 0 (a + 200) le_rfl
    (by linarith)) (hint (a + 200) t (by linarith) ht.1)
  have I1 := integral_ge_of_Ioo (L := -(1 / 1000000 * (1 / 400))) (by linarith : (0 : ℝ) ≤ a + 6)
    (hint 0 (a + 6) le_rfl (by linarith)) (fun s hs ↦ S.writer_ge hn hb i j
      ⟨hs.1.le, by linarith [hs.2]⟩)
  have I3 := integral_ge_of_Ioo (L := -(1 / 1000000 * (1 / 400))) ht.1
    (hint (a + 200) t (by linarith) ht.1) (fun s hs ↦ S.writer_ge hn hb i j
      ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩)
  have I2 := integral_ge_of_Ioo (L := 1 / 1000000 * (17 / 100)) (by linarith : a + 6 ≤ a + 200)
    (hint (a + 6) (a + 200) (by linarith) (by linarith)) (fun s hs ↦ by
      have hs' : s ∈ Icc (0 : ℝ) 780 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      obtain ⟨hW, hx, hr⟩ := S.box_at hn hb hs'
      have hp := abs_le.mp (scanPred_abs_le (hW i) (fun c ↦ (hx c).1))
      have ht' := S.tot_le hn hb hs'
      have hui : G.input s i = 1 := by rw [hu s ⟨by linarith [hs.1], hs.2⟩ i]; simp
      have hrj := S.episode_trace hn hb ha (t := s) (by linarith [hs.1]) (by linarith [hs.2]) hij
        (fun w hw ↦ hu w ⟨hw.1, lt_trans hw.2 hs.2⟩) j (Or.inr rfl)
      have hxi := S.episode_activity hn hb ha (t := s) (by linarith [hs.1]) (by linarith [hs.2]) hij
        (fun w hw ↦ hu w ⟨hw.1, lt_trans hw.2 hs.2⟩) i (Or.inl rfl)
      rw [S.drift_eq hn hb i j hs', hui]
      have hWij := abs_le.mp (hW i j)
      have hE : 249 / 250 ≤ 1 - scanPred (G.state s) i := by nlinarith
      have e1 : 7 / 25 * (249 / 250) ≤ mindTrace (G.state s) j () * (1 - scanPred (G.state s) i) :=
        mul_le_mul hrj hE (by norm_num) (by linarith)
      have e2 : 3 / 10 * (279 / 1000) ≤ mindActivity (G.state s) i *
          (mindTrace (G.state s) j () - mindRelation (G.state s) i j) :=
        mul_le_mul hxi (by linarith) (by norm_num) (by linarith)
      nlinarith)
  have hξ := abs_le.mp (hn t ⟨ht0, ht.2⟩ (.inl (i, j)))
  nlinarith [ht.2, hsplit1, hsplit2, I1, I2, I3]

end
end MindFormal.A910SearchReturns
