import MindFormal.Example.A705SupportPrograms.SharedFormWeak

set_option linter.style.header false
set_option linter.style.longLine false

/-! The weak box's faces and closure: every face is strict at every weak time, so the box holds
through time 14000. The block stays in `[-.0001, 1.4323]`, the `C` row's `A`/`B` entries below
`-.4467`, and the `A`/`B` activities above `.0719` from time 5002. -/
namespace MindFormal.A705SupportPrograms.Shared
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- A relation face with a constant drift allowance on the open window. -/
theorem const_up (G : PhysicalGlobalData 6 2 Unit Unit)
    (hdata : G.data = canonicalPresenceData (mind amplitude).drift)
    (htube : ∀ r ∈ Icc (0 : ℝ) (140183 / 10), ∀ d : RelVal, |G.driver r.toNNReal (relValRow d)| ≤ 1 / 20000)
    {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (htH : t ≤ 140183 / 10) (i j : Fin 6) (u Bc : ℝ) (hB : 0 ≤ Bc)
    (hu : G.W a i j ≤ u)
    (hd : ∀ s ∈ Ioo a t, u < G.W s i j → (1 / 100) * ((1 / 100) * G.r s j () * actualError G i s +
      (99 / 100) * G.x s i * (G.r s j () - G.W s i j)) ≤ Bc) :
    G.W t i j ≤ u + Bc * (t - a) + 1 / 10000 := by
  have h := open_upper_face G (.inl (i, j)) rfl ha hat hu
    (fun s hs ↦ relation_noise G htube ⟨ha.trans hs.1, hs.2.trans htH⟩ i j) (fun _ ↦ Bc)
    intervalIntegrable_const (fun _ _ ↦ hB) (fun s hs hsu ↦ by rw [form_drift G hdata]; exact hd s hs hsu)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h
  change G.W t i j ≤ _ at h
  linarith

theorem const_lo (G : PhysicalGlobalData 6 2 Unit Unit)
    (hdata : G.data = canonicalPresenceData (mind amplitude).drift)
    (htube : ∀ r ∈ Icc (0 : ℝ) (140183 / 10), ∀ d : RelVal, |G.driver r.toNNReal (relValRow d)| ≤ 1 / 20000)
    {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (htH : t ≤ 140183 / 10) (i j : Fin 6) (u Bc : ℝ) (hB : 0 ≤ Bc)
    (hu : u ≤ G.W a i j)
    (hd : ∀ s ∈ Ioo a t, G.W s i j < u → -Bc ≤ (1 / 100) * ((1 / 100) * G.r s j () * actualError G i s +
      (99 / 100) * G.x s i * (G.r s j () - G.W s i j))) :
    u - Bc * (t - a) - 1 / 10000 ≤ G.W t i j := by
  have h := open_lower_face G (.inl (i, j)) rfl ha hat hu
    (fun s hs ↦ relation_noise G htube ⟨ha.trans hs.1, hs.2.trans htH⟩ i j) (fun _ ↦ Bc)
    intervalIntegrable_const (fun _ _ ↦ hB) (fun s hs hsu ↦ by rw [form_drift G hdata]; exact hd s hs hsu)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h
  change _ ≤ G.W t i j at h
  linarith

variable (G : PhysicalGlobalData 6 2 Unit Unit)
  (hdata : G.data = canonicalPresenceData (mind amplitude).drift)
  (hreads : G.reads = (mind amplitude).reads)
  (hstart : G.state 0 = (A617PaperConsumers.Formation.start : PhysicalState 6 2 Unit Unit).val)
  (hcell : ∀ k < cellCount, ∀ r ∈ Icc ((k : ℝ) / 100) ((k + 1 : ℝ) / 100), ∀ i : Fin 6,
    |G.driver r.toNNReal (actRow i) - G.driver ((k : ℝ) / 100).toNNReal (actRow i)| ≤ 5 / 10 ^ 8)
  (htube : ∀ r ∈ Icc (0 : ℝ) (140183 / 10), ∀ d : RelVal, |G.driver r.toNNReal (relValRow d)| ≤ 1 / 20000)
  (hside : ∀ s ∈ Icc (0 : ℝ) (140183 / 10), ∀ i : Fin 6, 2 ≤ i.val → G.input s i = 0)
  (hin : ∀ s ∈ Icc (0 : ℝ) 4000, G.input s 0 = 100 ∧ G.input s 1 = 100)
  (hq0 : ∀ s ∈ Ioo 4000 5000, G.input s 0 = 0 ∧ G.input s 1 = 0)
  (hw : ∀ s ∈ Icc (5000 : ℝ) 14000, G.input s 0 = 1 / 2 ∧ G.input s 1 = 1 / 2)

include hdata hreads hstart hcell htube hside hin hq0 hw in
/-- The `A`/`B` activity floor from time 5002 through the weak box. -/
theorem weak_floor {t : ℝ} (ht : t ∈ Icc (5000 : ℝ) 14000) (R : WeakBox G t) {s : ℝ} (hs : s ∈ Icc 5002 t)
    (i : Fin 6) (hi : i.val < 2) : 719 / 10000 ≤ G.x s i := by
  have h5 : ((500000 : ℕ) : ℝ) / 100 = 5000 := by norm_num
  have h := (act_band_at G hdata hcell 500000 (t := s) (by rw [h5]; linarith [hs.1]) (by linarith [hs.2, ht.2]) i
    (lo := 72 / 1000) (hi := 3797 / 10000) (by norm_num) (by norm_num)
    (fun q hq ↦ by
      rw [h5] at hq
      exact (weak_facts G hdata hreads hstart hcell htube hside hin hq0 hw ht R ⟨hq.1, hq.2.trans hs.2⟩).2.2.2.1 i hi)).2
  rw [h5] at h
  have he : Real.exp (-100 * (s - 5000)) ≤ Real.exp (-10) := Real.exp_le_exp.mpr (by linarith [hs.1])
  have hx5 : 0 ≤ G.x 5000 i := (G.realPath 5000).property.1 i
  have hm : max (72 / 1000 - G.x 5000 i) 0 ≤ 72 / 1000 := max_le (by linarith) (by norm_num)
  have hz : zAct ≤ 52 / 10 ^ 8 := by norm_num [zAct]
  nlinarith [mul_le_mul hm (he.trans exp_neg_ten) (Real.exp_pos _).le (by norm_num), le_max_right (72 / 1000 - G.x 5000 i) 0,
    Real.exp_pos (-100 * (s - 5000))]

set_option maxHeartbeats 1000000 in
-- The drift bounds expand the error and trace products.
include hdata hreads hstart hcell htube hside hin hq0 hw in
/-- The block through the weak box. -/
theorem weak_block {t : ℝ} (ht : t ∈ Icc (5000 : ℝ) 14000) (R : WeakBox G t) (i j : Fin 6) (hi : i.val < 2)
    (hj : j.val < 2) : -(1 / 10000) ≤ G.W t i j ∧ G.W t i j ≤ 14323 / 10000 := by
  have RQ := rehearsed_quiet G hdata hreads hstart hcell htube hside hin hq0
  have h5 := quiet_block G hdata hreads hstart hcell htube hside hin (e := 5000) (by norm_num) hq0
    ⟨by norm_num, le_rfl⟩ RQ i j hi hj
  have hf (s : ℝ) (hs : s ∈ Ioo 5000 t) := weak_facts G hdata hreads hstart hcell htube hside hin hq0 hw ht R ⟨hs.1, hs.2.le⟩
  have hx (s : ℝ) (k : Fin 6) : 0 ≤ G.x s k := (G.realPath s).property.1 k
  have hr (s : ℝ) (k : Fin 6) : 0 ≤ G.r s k () := (G.realPath s).property.2 k ()
  have hrt (s : ℝ) (hs : s ∈ Ioo 5000 t) (k : Fin 6) (hk : k.val < 2) : G.r s k () ≤ 4101 / 10000 :=
    weak_traces G hdata hreads hstart hcell htube hside hin hq0 R ⟨by linarith [hs.1], hs.2.le⟩ k hk
  have hW (s : ℝ) (hs : s ∈ Ioo 5000 t) : -(3 / 10000) ≤ G.W s i j ∧ G.W s i j ≤ 145 / 100 := by
    have hl := R.lower s ⟨hs.1.le, hs.2.le⟩ i j; have hu := R.upper s ⟨hs.1.le, hs.2.le⟩ i j
    unfold weakLow at hl; unfold weakCap at hu
    rw [ite_eq_left ⟨hi, hj⟩] at hl hu
    exact ⟨hl, hu⟩
  have hxi (s : ℝ) (hs : s ∈ Ioo 5000 t) : G.x s i ≤ 38 / 100 := R.act s ⟨hs.1.le, hs.2.le⟩ i hi
  have hSs (s : ℝ) (hs : s ∈ Ioo 5000 t) := R.sum s ⟨hs.1.le, hs.2.le⟩
  -- the first two seconds
  have first (b : ℝ) (hb : b ∈ Icc 5000 t) (hb2 : b ≤ 5002) :
      1364 / 1000 - 6 / 1000 * (b - 5000) - 1 / 10000 ≤ G.W b i j ∧ G.W b i j ≤ 1432 / 1000 + 5 / 10 ^ 5 * (b - 5000) + 1 / 10000 := by
    have hbt : b ≤ t := hb.2
    constructor
    · exact const_lo G hdata htube (by norm_num) hb.1 (by linarith [ht.2]) i j _ (6 / 1000) (by norm_num) h5.1
        (fun s hs _ ↦ by
          have hs' : s ∈ Ioo 5000 t := ⟨hs.1, hs.2.trans_le hbt⟩
          have hE := ((hf s hs').1 i hi).1
          have p1 := mul_le_mul_of_nonneg_left hE (hr s j)
          have p2 := mul_le_mul_of_nonneg_right (hrt s hs' j hj) (show 0 ≤ 145 / 100 * (G.x s 0 + G.x s 1) + 2 / 10 ^ 8 - 1 / 2 + 1 by
            linarith [hx s 0, hx s 1])
          have p3 := mul_le_mul_of_nonneg_left (show -(145 / 100) ≤ G.r s j () - G.W s i j by linarith [(hW s hs').2, hr s j]) (hx s i)
          nlinarith [hxi s hs', hSs s hs', hr s j])
    · exact const_up G hdata htube (by norm_num) hb.1 (by linarith [ht.2]) i j _ (5 / 10 ^ 5) (by norm_num) h5.2
        (fun s hs hsu ↦ by
          have hs' : s ∈ Ioo 5000 t := ⟨hs.1, hs.2.trans_le hbt⟩
          have hE := ((hf s hs').1 i hi).2
          have p1 := mul_le_mul_of_nonneg_left hE (hr s j)
          have p3 := mul_nonpos_of_nonneg_of_nonpos (hx s i) (show G.r s j () - G.W s i j ≤ 0 by linarith [hrt s hs' j hj])
          nlinarith [hrt s hs' j hj])
  by_cases ht2 : t ≤ 5002
  · have := first t ⟨ht.1, le_rfl⟩ ht2
    constructor <;> nlinarith [ht.1]
  push Not at ht2
  have h2 := first 5002 ⟨by norm_num, ht2.le⟩ le_rfl
  norm_num at h2
  have hfl (s : ℝ) (hs : s ∈ Ioo 5002 t) (k : Fin 6) (hk : k.val < 2) : 719 / 10000 ≤ G.x s k :=
    weak_floor G hdata hreads hstart hcell htube hside hin hq0 hw ht R ⟨hs.1.le, hs.2.le⟩ k hk
  constructor
  · have h := const_lo G hdata htube (by norm_num) ht2.le (by linarith [ht.2]) i j 0 0 le_rfl (by linarith)
      (fun s hs hsu ↦ by
        have hs' : s ∈ Ioo 5000 t := ⟨by linarith [hs.1], hs.2⟩
        have hE := ((hf s hs').1 i hi).1
        have hpos := mul_nonneg (hr s j) (show 0 ≤ actualError G i s + 99 * G.x s i by
          nlinarith [hfl s hs i hi, hSs s hs', hx s 0, hx s 1])
        have p := mul_le_mul_of_nonneg_left (show G.r s j () ≤ G.r s j () - G.W s i j by linarith) (hx s i)
        nlinarith)
    linarith
  · have h := const_up G hdata htube (by norm_num) ht2.le (by linarith [ht.2]) i j (14322 / 10000) 0 le_rfl (by linarith)
      (fun s hs hsu ↦ by
        have hs' : s ∈ Ioo 5000 t := ⟨by linarith [hs.1], hs.2⟩
        have hE := ((hf s hs').1 i hi).2
        have hrj := hrt s hs' j hj
        have p1 := mul_le_mul_of_nonneg_left hE (hr s j)
        have p2 := mul_le_mul_of_nonneg_right hrj (show (0 : ℝ) ≤ 5102 / 10000 by norm_num)
        have p3 := mul_le_mul_of_nonneg_left (show G.r s j () - G.W s i j ≤ 4101 / 10000 - 14322 / 10000 by linarith)
          (hx s i)
        have p4 := mul_le_mul_of_nonneg_right (hfl s hs i hi) (show (0 : ℝ) ≤ 14322 / 10000 - 4101 / 10000 by norm_num)
        nlinarith)
    linarith

set_option maxHeartbeats 1000000 in
-- The drift bound expands the error and trace products.
include hdata hreads hstart hcell htube hside hin hq0 hw in
/-- The `C` row's `A`/`B` entries through the weak box. -/
theorem weak_C {t : ℝ} (ht : t ∈ Icc (5000 : ℝ) 14000) (R : WeakBox G t) (j : Fin 6) (hj : j.val < 2) :
    G.W t 2 j ≤ -(4467 / 10000) := by
  have RQ := rehearsed_quiet G hdata hreads hstart hcell htube hside hin hq0
  have h5 := quiet_C G hdata hreads hstart hcell htube hside hin (e := 5000) (by norm_num) hq0 ⟨by norm_num, le_rfl⟩ RQ j hj
  obtain ⟨-, -, hsidex⟩ := weak_side G hdata hreads hstart hcell htube hside hin hq0 ht R
  have hz := zAct_pos
  have hz' : zAct ≤ 52 / 10 ^ 8 := by norm_num [zAct]
  have h := const_up G hdata htube (by norm_num) ht.1 (by linarith [ht.2]) 2 j _ (1 / 10 ^ 4) (by norm_num) h5
    (fun s hs _ ↦ by
      have hE := (weak_facts G hdata hreads hstart hcell htube hside hin hq0 hw ht R ⟨hs.1, hs.2.le⟩).2.1
      have hsI : s ∈ Icc 5000 t := ⟨hs.1.le, hs.2.le⟩
      have hWl := (weakLow_ge 2 j).trans (R.lower s hsI 2 j)
      have hWu : G.W s 2 j ≤ -(1 / 10) := by
        have := R.upper s hsI 2 j; unfold weakCap at this
        rwa [ite_eq_right (by omega), ite_eq_left ⟨rfl, hj⟩] at this
      have hx2 := (hsidex s ⟨by linarith [hs.1], hs.2.le⟩ 2 (by decide)).1
      have hr0 : 0 ≤ G.r s j () := (G.realPath s).property.2 j ()
      have hrj := weak_traces G hdata hreads hstart hcell htube hside hin hq0 R ⟨by linarith [hs.1], hs.2.le⟩ j hj
      have hx0 : 0 ≤ G.x s 0 := (G.realPath s).property.1 0
      have hx1 : 0 ≤ G.x s 1 := (G.realPath s).property.1 1
      have hS := R.sum s hsI
      have p1 := mul_le_mul_of_nonneg_left hE.2 hr0
      have p2 := mul_le_mul_of_nonneg_right hrj (show 0 ≤ 403 / 100 * (G.x s 0 + G.x s 1) + 1 / 10 ^ 5 by linarith)
      have p3 := mul_le_mul hx2 (show G.r s j () - G.W s 2 j ≤ 44401 / 10000 by linarith) (by linarith) hz.le
      nlinarith)
  linarith [ht.2]

set_option maxHeartbeats 2000000 in
-- The face cases expand the error and trace products.
include hdata hreads hstart hcell htube hside hin hq0 hw in
/-- Every face of the weak box is strict. -/
theorem weak_faces {t : ℝ} (ht : t ∈ Icc (5000 : ℝ) 14000) (R : WeakBox G t) :
    (∀ i j, G.W t i j < weakCap i j) ∧ (∀ i j, weakLow i j < G.W t i j) ∧
    (∀ i : Fin 6, 2 ≤ i.val → G.x t i < 1 / 1000) ∧ (∀ i : Fin 6, i.val < 2 → G.x t i < 38 / 100) ∧
    G.x t 0 + G.x t 1 < 601 / 1000 := by
  have RQ := rehearsed_quiet G hdata hreads hstart hcell htube hside hin hq0
  have h5 : (5000 : ℝ) ∈ Icc (4000 : ℝ) 5000 := ⟨by norm_num, le_rfl⟩
  obtain ⟨-, -, hsidex⟩ := weak_side G hdata hreads hstart hcell htube hside hin hq0 ht R
  have hz := zAct_pos
  have hz' : zAct ≤ 52 / 10 ^ 8 := by norm_num [zAct]
  have hf (s : ℝ) (hs : s ∈ Ioo 5000 t) := weak_facts G hdata hreads hstart hcell htube hside hin hq0 hw ht R ⟨hs.1, hs.2.le⟩
  have hx (s : ℝ) (k : Fin 6) : 0 ≤ G.x s k := (G.realPath s).property.1 k
  have hr (s : ℝ) (k : Fin 6) : 0 ≤ G.r s k () := (G.realPath s).property.2 k ()
  have hside0 (s : ℝ) (hs : s ∈ Ioo 5000 t) := hsidex s ⟨by linarith [hs.1], hs.2.le⟩
  have hrall (s : ℝ) (hs : s ∈ Ioo 5000 t) (k : Fin 6) : G.r s k () ≤ 4101 / 10000 := by
    by_cases hk : k.val < 2
    · exact weak_traces G hdata hreads hstart hcell htube hside hin hq0 R ⟨by linarith [hs.1], hs.2.le⟩ k hk
    · linarith [(hside0 s hs k (by omega)).2]
  have hSs (s : ℝ) (hs : s ∈ Ioo 5000 t) := R.sum s ⟨hs.1.le, hs.2.le⟩
  have hH : t ≤ 140183 / 10 := by linarith [ht.2]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_, ?_⟩
  · -- upper faces
    by_cases hAB : i.val < 2 ∧ j.val < 2
    · unfold weakCap; rw [ite_eq_left hAB]
      have := (weak_block G hdata hreads hstart hcell htube hside hin hq0 hw ht R i j hAB.1 hAB.2).2; linarith
    by_cases hC : i = 2 ∧ j.val < 2
    · obtain ⟨rfl, hj⟩ := hC
      unfold weakCap; rw [ite_eq_right (by omega), ite_eq_left ⟨rfl, hj⟩]
      have := weak_C G hdata hreads hstart hcell htube hside hin hq0 hw ht R j hj; linarith
    have hcap : weakCap i j = 5 / 1000 := by unfold weakCap; rw [ite_eq_right hAB, ite_eq_right hC]
    rw [hcap]
    have hu0 : G.W 5000 i j ≤ 3 / 1000 := by
      have := RQ.upper 5000 h5 i j; unfold quietCap at this; rwa [ite_eq_right hAB, ite_eq_right hC] at this
    by_cases hiA : i.val < 2
    · have hj : 2 ≤ j.val := by omega
      have h := const_up G hdata htube (by norm_num) ht.1 hH i j _ (1 / 10 ^ 10) (by norm_num) hu0
        (fun s hs hsu ↦ by
          have hE := ((hf s hs).1 i hiA).2
          have hrj := (hside0 s hs j hj).2
          have p1 := mul_le_mul_of_nonneg_left hE (hr s j)
          have p2 := mul_le_mul_of_nonneg_right hrj (show (0 : ℝ) ≤ 5102 / 10000 by norm_num)
          have p3 := mul_nonpos_of_nonneg_of_nonpos (hx s i) (show G.r s j () - G.W s i j ≤ 0 by linarith)
          nlinarith)
      linarith [ht.2]
    have hi2 : 2 ≤ i.val := by omega
    by_cases h3 : 3 ≤ i.val
    · have h := const_up G hdata htube (by norm_num) ht.1 hH i j _ (13 / 10 ^ 8) (by norm_num) hu0
        (fun s hs _ ↦ by
          have hE := (hf s hs).2.2.1 i h3
          have hsI : s ∈ Icc 5000 t := ⟨hs.1.le, hs.2.le⟩
          have hWl : -(5 / 1000) ≤ G.W s i j := by
            have := R.lower s hsI i j; unfold weakLow at this; rwa [ite_eq_right (by omega), ite_eq_left h3] at this
          have hxi := (hside0 s hs i hi2).1
          have hrj := hrall s hs j
          have hS0 : 0 ≤ G.x s 0 + G.x s 1 := by linarith [hx s 0, hx s 1]
          have p1 := mul_le_mul_of_nonneg_left (le_abs_self (actualError G i s)) (hr s j)
          have p2 := mul_le_mul_of_nonneg_left hE (hr s j)
          have p3 := mul_le_mul_of_nonneg_right hrj (show 0 ≤ 5 / 1000 * (G.x s 0 + G.x s 1) + 2 / 10 ^ 8 by linarith)
          have p4 := mul_le_mul_of_nonneg_left (show G.r s j () - G.W s i j ≤ 4151 / 10000 by linarith) (hx s i)
          have p5 := mul_le_mul_of_nonneg_right hxi (show (0 : ℝ) ≤ 4151 / 10000 by norm_num)
          nlinarith [hSs s hs])
      linarith [ht.2]
    · have hi : i = 2 := Fin.ext (by omega)
      subst hi
      have hj : 2 ≤ j.val := by by_contra hh; exact hC ⟨rfl, by omega⟩
      have h := const_up G hdata htube (by norm_num) ht.1 hH 2 j _ (1 / 10 ^ 9) (by norm_num) hu0
        (fun s hs hsu ↦ by
          have hE := (hf s hs).2.1
          have hrj := (hside0 s hs j hj).2
          have hS0 : 0 ≤ G.x s 0 + G.x s 1 := by linarith [hx s 0, hx s 1]
          have p1 := mul_le_mul_of_nonneg_left hE.2 (hr s j)
          have p2 := mul_le_mul_of_nonneg_right hrj (show 0 ≤ 403 / 100 * (G.x s 0 + G.x s 1) + 1 / 10 ^ 5 by linarith)
          have p3 := mul_nonpos_of_nonneg_of_nonpos (hx s 2) (show G.r s j () - G.W s 2 j ≤ 0 by linarith)
          have p4 := mul_le_mul_of_nonneg_left (hSs s hs) hz.le
          nlinarith)
      linarith [ht.2]
  · -- lower faces
    by_cases hAB : i.val < 2 ∧ j.val < 2
    · unfold weakLow; rw [ite_eq_left hAB]
      have := (weak_block G hdata hreads hstart hcell htube hside hin hq0 hw ht R i j hAB.1 hAB.2).1; linarith
    by_cases h3 : 3 ≤ i.val
    · have hlow : weakLow i j = -(5 / 1000) := by unfold weakLow; rw [ite_eq_right hAB, ite_eq_left h3]
      rw [hlow]
      have hu0 : -(3 / 1000) ≤ G.W 5000 i j := by
        have := RQ.lower 5000 h5 i j; unfold quietLow at this; rwa [ite_eq_right hAB, ite_eq_left h3] at this
      have h := const_lo G hdata htube (by norm_num) ht.1 hH i j _ (13 / 10 ^ 8) (by norm_num) hu0
        (fun s hs hsu ↦ by
          have hE := (hf s hs).2.2.1 i h3
          have hrj := hrall s hs j
          have hS0 : 0 ≤ G.x s 0 + G.x s 1 := by linarith [hx s 0, hx s 1]
          have p1 := mul_le_mul_of_nonneg_left (neg_abs_le (actualError G i s)) (hr s j)
          have p2 := mul_le_mul_of_nonneg_left hE (hr s j)
          have p3 := mul_le_mul_of_nonneg_right hrj (show 0 ≤ 5 / 1000 * (G.x s 0 + G.x s 1) + 2 / 10 ^ 8 by linarith)
          have p4 := mul_nonneg (hx s i) (show 0 ≤ G.r s j () - G.W s i j by linarith [hr s j])
          nlinarith [hSs s hs])
      linarith [ht.2]
    · have hlow : weakLow i j = -(403 / 100) := by unfold weakLow; rw [ite_eq_right hAB, ite_eq_right h3]
      rw [hlow]
      have hu0 : -(402 / 100) ≤ G.W 5000 i j := by
        have := RQ.lower 5000 h5 i j; unfold quietLow at this; rwa [ite_eq_right hAB, ite_eq_right h3] at this
      have h := const_lo G hdata htube (by norm_num) ht.1 hH i j _ (1 / 10 ^ 10) (by norm_num) hu0
        (fun s hs hsu ↦ by
          have p4 := mul_nonneg (hx s i) (show 0 ≤ G.r s j () - G.W s i j by linarith [hr s j])
          by_cases hiA : i.val < 2
          · have hj : 2 ≤ j.val := by omega
            have hE := ((hf s hs).1 i hiA).1
            have hrj := (hside0 s hs j hj).2
            have p1 := mul_le_mul_of_nonneg_left hE (hr s j)
            have p2 := mul_le_mul_of_nonneg_right hrj (show (0 : ℝ) ≤ 145 / 100 * (G.x s 0 + G.x s 1) + 2 / 10 ^ 8 by
              linarith [hx s 0, hx s 1])
            have p3 := mul_le_mul_of_nonneg_left (hSs s hs) hz.le
            nlinarith [hr s j]
          · have hi : i = 2 := Fin.ext (by omega)
            subst hi
            have hE := (hf s hs).2.1.1
            have hrj := hrall s hs j
            have p1 := mul_le_mul_of_nonneg_left hE (hr s j)
            have p2 := mul_le_mul_of_nonneg_right hrj (show (0 : ℝ) ≤ 2 / 10 ^ 8 by norm_num)
            nlinarith)
      linarith [ht.2]
  · exact lt_of_le_of_lt (hsidex t ⟨by linarith [ht.1], le_rfl⟩ i hi).1 (by linarith)
  · -- the `A`/`B` activity faces
    have hν : G.data.activity.ν = 100 := (physical_constants G hdata).1
    have hx5 : G.x 5000 i ≤ 1510 / 10000 := by
      have h := RQ.act 5000 h5 i hi
      change G.x 5000 i ≤ psi 4000 (41 / 100) 5000 at h
      unfold psi at h
      have he : Real.exp (-(13 / 10) * (5000 - 4000)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by norm_num)
      nlinarith [exp_neg_one_le]
    have hxdef (s : ℝ) : mindActivity (G.state s) i = G.x s i := rfl
    by_cases hfirst : t ≤ 5000 + 2 / 100
    · have hξ (r : ℝ) (hr : r ∈ Icc 5000 t) := two_cell_noise G hcell 500000 (by unfold cellCount; norm_num)
        (r := r) ⟨by norm_num; linarith [hr.1], by norm_num; linarith [hr.2]⟩ i
      have hb := restarted_level G i (h := 3797 / 10000) (c := 5000) (by norm_num) ht.1
        (fun r hr ↦ by have := hξ r hr; norm_num at this ⊢; exact this)
        (fun r hr ↦ ((hf r hr).2.2.2.1 i hi).2)
      rw [hν, hxdef, hxdef] at hb
      have hE1 : Real.exp (-100 * (t - 5000)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
      have hE0 := Real.exp_pos (-100 * (t - 5000))
      nlinarith [mul_le_mul_of_nonneg_left hx5 hE0.le]
    · push Not at hfirst
      obtain ⟨hc1, hc2, hξ⟩ := window_noise G hcell (t := t) (by linarith) hH
      set c : ℝ := ((⌈100 * t⌉₊ - 2 : ℕ) : ℝ) / 100 with hc_def
      have hc5 : 5000 ≤ c := by linarith
      have hxc := R.act c ⟨hc5, by linarith⟩ i hi
      have hb := restarted_level G i (h := 3797 / 10000) (c := c) (by linarith) (by linarith)
        (fun r hr ↦ hξ r hr i) (fun r hr ↦ ((hf r ⟨by linarith [hr.1], hr.2⟩).2.2.2.1 i hi).2)
      rw [hν, hxdef, hxdef] at hb
      have hEe : Real.exp (-100 * (t - c)) ≤ 3679 / 10000 :=
        (Real.exp_le_exp.mpr (by linarith)).trans exp_neg_one_le
      have hE0 := Real.exp_pos (-100 * (t - c))
      have hx0c := hx c i
      by_cases hcc : G.x c i ≤ 3797 / 10000
      · nlinarith [mul_le_mul_of_nonneg_left hcc hE0.le]
      · push Not at hcc
        nlinarith [mul_le_mul hEe (show G.x c i - 3797 / 10000 ≤ 3 / 10000 by linarith) (by linarith) (by norm_num)]
  · -- the summed activity face
    have hν : G.data.activity.ν = 100 := (physical_constants G hdata).1
    have hS5 : G.x 5000 0 + G.x 5000 1 ≤ 3020 / 10000 := by
      have h0 := RQ.act 5000 h5 0 (by decide); have h1 := RQ.act 5000 h5 1 (by decide)
      change G.x 5000 0 ≤ psi 4000 (41 / 100) 5000 at h0
      change G.x 5000 1 ≤ psi 4000 (41 / 100) 5000 at h1
      unfold psi at h0 h1
      have he : Real.exp (-(13 / 10) * (5000 - 4000)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by norm_num)
      nlinarith [exp_neg_one_le]
    have hxdef (s : ℝ) (k : Fin 6) : mindActivity (G.state s) k = G.x s k := rfl
    by_cases hfirst : t ≤ 5000 + 2 / 100
    · have hb := restarted_pair G 0 1 (h := 535 / 1000) (c := 5000) (δ := 1 / 10 ^ 7) (by norm_num) ht.1
        (fun r hr k _ ↦ by
          have := two_cell_noise G hcell 500000 (by unfold cellCount; norm_num)
            (r := r) ⟨by norm_num; linarith [hr.1], by norm_num; linarith [hr.2]⟩ k
          norm_num at this ⊢; exact this)
        (fun r hr ↦ (hf r hr).2.2.2.2)
      rw [hν, hxdef, hxdef, hxdef, hxdef] at hb
      have hE1 : Real.exp (-100 * (t - 5000)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
      have hE0 := Real.exp_pos (-100 * (t - 5000))
      nlinarith [mul_le_mul_of_nonneg_left hS5 hE0.le]
    · push Not at hfirst
      obtain ⟨hc1, hc2, hξ⟩ := window_noise G hcell (t := t) (by linarith) hH
      set c : ℝ := ((⌈100 * t⌉₊ - 2 : ℕ) : ℝ) / 100 with hc_def
      have hc5 : 5000 ≤ c := by linarith
      have hSc := R.sum c ⟨hc5, by linarith⟩
      have hb := restarted_pair G 0 1 (h := 535 / 1000) (c := c) (δ := 1 / 10 ^ 7) (by linarith) (by linarith)
        (fun r hr k _ ↦ hξ r hr k) (fun r hr ↦ (hf r ⟨by linarith [hr.1], hr.2⟩).2.2.2.2)
      rw [hν, hxdef, hxdef, hxdef, hxdef] at hb
      have hEe : Real.exp (-100 * (t - c)) ≤ 3679 / 10000 :=
        (Real.exp_le_exp.mpr (by linarith)).trans exp_neg_one_le
      have hE0 := Real.exp_pos (-100 * (t - c))
      by_cases hcc : G.x c 0 + G.x c 1 ≤ 535 / 1000
      · nlinarith [mul_le_mul_of_nonneg_left hcc hE0.le]
      · push Not at hcc
        nlinarith [mul_le_mul hEe (show G.x c 0 + G.x c 1 - 535 / 1000 ≤ 66 / 1000 by linarith) (by linarith) (by norm_num)]

/-- The weak box's faces, from time 5000. -/
abbrev WeakFace := (Fin 6 × Fin 6) ⊕ (Fin 6 × Fin 6) ⊕ Fin 6 ⊕ Fin 6 ⊕ Unit

def weakFaceValue (G : PhysicalGlobalData 6 2 Unit Unit) (s : ℝ≥0) : WeakFace → ℝ
  | .inl (i, j) => G.W (5000 + s) i j
  | .inr (.inl (i, j)) => -G.W (5000 + s) i j
  | .inr (.inr (.inl i)) => if 2 ≤ i.val then G.x (5000 + s) i else 0
  | .inr (.inr (.inr (.inl i))) => if i.val < 2 then G.x (5000 + s) i else 0
  | .inr (.inr (.inr (.inr _))) => G.x (5000 + s) 0 + G.x (5000 + s) 1

def weakFaceCap : WeakFace → ℝ
  | .inl (i, j) => weakCap i j
  | .inr (.inl (i, j)) => -weakLow i j
  | .inr (.inr (.inl _)) => 1 / 1000
  | .inr (.inr (.inr (.inl _))) => 38 / 100
  | .inr (.inr (.inr (.inr _))) => 601 / 1000

theorem weak_box_of_faces {t : ℝ≥0}
    (h : ∀ s ≤ t, ∀ c, weakFaceValue G s c ≤ weakFaceCap c) : WeakBox G (5000 + t) := by
  have hs (r : ℝ) (hr : r ∈ Icc 5000 (5000 + (t : ℝ))) : (r - 5000).toNNReal ≤ t :=
    Real.toNNReal_le_iff_le_coe.mpr (by linarith [hr.2])
  have hc (r : ℝ) (hr : r ∈ Icc 5000 (5000 + (t : ℝ))) : 5000 + (((r - 5000).toNNReal : ℝ≥0) : ℝ) = r := by
    rw [Real.coe_toNNReal _ (by linarith [hr.1])]; ring
  refine ⟨fun r hr i j ↦ ?_, fun r hr i j ↦ ?_, fun r hr i hi ↦ ?_, fun r hr i hi ↦ ?_, fun r hr ↦ ?_⟩
  · have hh := h _ (hs r hr) (.inr (.inl (i, j)))
    simp only [weakFaceValue, weakFaceCap, hc r hr] at hh
    linarith
  · have hh := h _ (hs r hr) (.inl (i, j))
    simp only [weakFaceValue, weakFaceCap, hc r hr] at hh
    exact hh
  · have hh := h _ (hs r hr) (.inr (.inr (.inl i)))
    simp only [weakFaceValue, weakFaceCap, hc r hr, hi, ite_true] at hh
    exact hh
  · have hh := h _ (hs r hr) (.inr (.inr (.inr (.inl i))))
    simp only [weakFaceValue, weakFaceCap, hc r hr, hi, ite_true] at hh
    exact hh
  · have hh := h _ (hs r hr) (.inr (.inr (.inr (.inr ()))))
    simp only [weakFaceValue, weakFaceCap, hc r hr] at hh
    exact hh

include hdata hreads hstart hcell htube hside hin hq0 hw in
/-- The weak box holds through time 14000. -/
theorem weak_box : WeakBox G 14000 := by
  let T : ℝ≥0 := 9000
  have hcont (c : WeakFace) : Continuous (fun s : ℝ≥0 ↦ weakFaceValue G s c) := by
    rcases c with ⟨i, j⟩ | (⟨i, j⟩ | (i | (i | u)))
    · unfold weakFaceValue PhysicalGlobalData.W mindRelation; fun_prop
    · unfold weakFaceValue PhysicalGlobalData.W mindRelation; fun_prop
    · by_cases hi : 2 ≤ i.val
      · simp only [weakFaceValue, hi, ite_true]; unfold PhysicalGlobalData.x mindActivity; fun_prop
      · simp only [weakFaceValue, hi, ite_false]; fun_prop
    · by_cases hi : i.val < 2
      · simp only [weakFaceValue, hi, ite_true]; unfold PhysicalGlobalData.x mindActivity; fun_prop
      · simp only [weakFaceValue, hi, ite_false]; fun_prop
    · unfold weakFaceValue PhysicalGlobalData.x mindActivity; fun_prop
  have RQ := rehearsed_quiet G hdata hreads hstart hcell htube hside hin hq0
  have h5 : (5000 : ℝ) ∈ Icc (4000 : ℝ) 5000 := ⟨by norm_num, le_rfl⟩
  have hqb (i j : Fin 6) (hi : i.val < 2) (hj : j.val < 2) :=
    quiet_block G hdata hreads hstart hcell htube hside hin (e := 5000) (by norm_num) hq0 h5 RQ i j hi hj
  have hqc (j : Fin 6) (hj : j.val < 2) :=
    quiet_C G hdata hreads hstart hcell htube hside hin (e := 5000) (by norm_num) hq0 h5 RQ j hj
  have hpsi : qpsi 5000 ≤ 1510 / 10000 := by
    unfold qpsi psi
    have he : Real.exp (-(13 / 10) * (5000 - 4000)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by norm_num)
    nlinarith [exp_neg_one_le]
  have h0 (c : WeakFace) : weakFaceValue G 0 c ≤ weakFaceCap c := by
    rcases c with ⟨i, j⟩ | (⟨i, j⟩ | (i | (i | u)))
    · simp only [weakFaceValue, weakFaceCap, NNReal.coe_zero, add_zero]
      by_cases hAB : i.val < 2 ∧ j.val < 2
      · unfold weakCap; rw [ite_eq_left hAB]; linarith [(hqb i j hAB.1 hAB.2).2]
      by_cases hC : i = 2 ∧ j.val < 2
      · obtain ⟨rfl, hj⟩ := hC
        unfold weakCap; rw [ite_eq_right (by omega), ite_eq_left ⟨rfl, hj⟩]; linarith [hqc j hj]
      have := RQ.upper 5000 h5 i j; unfold quietCap at this; rw [ite_eq_right hAB, ite_eq_right hC] at this
      unfold weakCap; rw [ite_eq_right hAB, ite_eq_right hC]; linarith
    · simp only [weakFaceValue, weakFaceCap, NNReal.coe_zero, add_zero]
      by_cases hAB : i.val < 2 ∧ j.val < 2
      · unfold weakLow; rw [ite_eq_left hAB]; linarith [(hqb i j hAB.1 hAB.2).1]
      have := RQ.lower 5000 h5 i j; unfold quietLow at this; rw [ite_eq_right hAB] at this
      unfold weakLow; rw [ite_eq_right hAB]
      split_ifs at this ⊢ <;> linarith
    · simp only [weakFaceValue, weakFaceCap, NNReal.coe_zero, add_zero]
      split_ifs with hi
      · exact RQ.quiet 5000 h5 i hi
      · norm_num
    · simp only [weakFaceValue, weakFaceCap, NNReal.coe_zero, add_zero]
      split_ifs with hi
      · linarith [RQ.act 5000 h5 i hi]
      · norm_num
    · simp only [weakFaceValue, weakFaceCap, NNReal.coe_zero, add_zero]
      linarith [RQ.act 5000 h5 0 (by decide), RQ.act 5000 h5 1 (by decide)]
  have hall := continuous_prefix_barrier (T := T) (fun s c ↦ weakFaceValue G s c) weakFaceCap hcont h0
    (fun t ht hprefix s hs c ↦ by
      have R := weak_box_of_faces G (t := s) (fun q hq c ↦ hprefix q (hq.trans hs) c)
      have hse : (5000 : ℝ) + s ∈ Icc (5000 : ℝ) 14000 := ⟨by linarith [s.coe_nonneg], by
        have : (s : ℝ) ≤ T := by exact_mod_cast hs.trans ht
        change (s : ℝ) ≤ (9000 : ℝ≥0) at this
        norm_num at this
        linarith⟩
      obtain ⟨hu, hl, hq, ha, hsum⟩ := weak_faces G hdata hreads hstart hcell htube hside hin hq0 hw hse R
      rcases c with ⟨i, j⟩ | (⟨i, j⟩ | (i | (i | u)))
      · exact hu i j
      · change -G.W (5000 + s) i j < -weakLow i j; linarith [hl i j]
      · change (if 2 ≤ i.val then G.x (5000 + s) i else 0) < 1 / 1000
        split_ifs with hi
        · exact hq i hi
        · norm_num
      · change (if i.val < 2 then G.x (5000 + s) i else 0) < 38 / 100
        split_ifs with hi
        · exact ha i hi
        · norm_num
      · exact hsum)
  have hb := weak_box_of_faces G (t := T) (fun s hs c ↦ (hall s hs c).le)
  have hT : (5000 : ℝ) + (T : ℝ) = 14000 := by norm_num [T]
  rw [hT] at hb
  exact hb

end
end MindFormal.A705SupportPrograms.Shared
