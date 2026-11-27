import MindFormal.Example.A705SupportPrograms.SharedFormQuiet

set_option linter.style.header false
set_option linter.style.longLine false

/-! The quiet box's faces and closure: every face is strict at every quiet time, so the box holds
through the quiet end, with the block in `[1.364, 1.432]`. -/
namespace MindFormal.A705SupportPrograms.Shared
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable (G : PhysicalGlobalData 6 2 Unit Unit)
  (hdata : G.data = canonicalPresenceData (mind amplitude).drift)
  (hreads : G.reads = (mind amplitude).reads)
  (hstart : G.state 0 = (A617PaperConsumers.Formation.start : PhysicalState 6 2 Unit Unit).val)
  (hcell : ∀ k < cellCount, ∀ r ∈ Icc ((k : ℝ) / 100) ((k + 1 : ℝ) / 100), ∀ i : Fin 6,
    |G.driver r.toNNReal (actRow i) - G.driver ((k : ℝ) / 100).toNNReal (actRow i)| ≤ 5 / 10 ^ 8)
  (htube : ∀ r ∈ Icc (0 : ℝ) (140183 / 10), ∀ d : RelVal, |G.driver r.toNNReal (relValRow d)| ≤ 1 / 20000)
  (hside : ∀ s ∈ Icc (0 : ℝ) (140183 / 10), ∀ i : Fin 6, 2 ≤ i.val → G.input s i = 0)
  (hin : ∀ s ∈ Icc (0 : ℝ) 4000, G.input s 0 = 100 ∧ G.input s 1 = 100)
  {e : ℝ} (he : e ≤ 14010) (hq0 : ∀ s ∈ Ioo 4000 e, G.input s 0 = 0 ∧ G.input s 1 = 0)

theorem activity_continuous (k : Fin 6) : Continuous fun s ↦ G.x s k := by
  unfold PhysicalGlobalData.x mindActivity; fun_prop

/-- The quiet activity dose of the `A`/`B` pair. -/
theorem quiet_dose {t : ℝ} (ht : 4000 ≤ t) (R : QuietBox G t) :
    ∫ s in (4000 : ℝ)..t, (G.x s 0 + G.x s 1) ≤ 2 * (41 / 100 * (10 / 13) + (t - 4000) / 10 ^ 6) := by
  have hc : Continuous fun s ↦ G.x s 0 + G.x s 1 := (activity_continuous G 0).add (activity_continuous G 1)
  have hm := intervalIntegral.integral_mono_on (g := fun s ↦ 2 * psi 4000 (41 / 100) s) ht (hc.intervalIntegrable (μ := volume) 4000 t)
    ((continuous_const.mul (psi_continuous 4000 (41 / 100))).intervalIntegrable (μ := volume) 4000 t)
    (fun s hs ↦ by
      have h0 := R.act s hs 0 (by decide); have h1 := R.act s hs 1 (by decide)
      change G.x s 0 + G.x s 1 ≤ 2 * psi 4000 (41 / 100) s
      unfold qpsi at h0 h1; linarith)
  rw [intervalIntegral.integral_const_mul] at hm
  have hp := psi_integral (a := 4000) (ψ₀ := 41 / 100) (t := t) (by norm_num)
  linarith

theorem quiet_dose_integral (κ1 κ0 t : ℝ) :
    ∫ s in (4000 : ℝ)..t, (κ1 * (G.x s 0 + G.x s 1) + κ0) =
      κ1 * (∫ s in (4000 : ℝ)..t, (G.x s 0 + G.x s 1)) + κ0 * (t - 4000) := by
  have hc : Continuous fun s ↦ G.x s 0 + G.x s 1 := (activity_continuous G 0).add (activity_continuous G 1)
  rw [intervalIntegral.integral_add (f := fun s ↦ κ1 * (G.x s 0 + G.x s 1)) (g := fun _ ↦ κ0)
      ((hc.intervalIntegrable (μ := volume) 4000 t).const_mul κ1) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
  ring

include hdata htube in
/-- An upper face with a dose-proportional drift allowance. -/
theorem quiet_up {t : ℝ} (ht : t ∈ Icc (4000 : ℝ) 14010) (R : QuietBox G t) (i j : Fin 6) (u κ1 κ0 : ℝ)
    (hκ1 : 0 ≤ κ1) (hκ0 : 0 ≤ κ0) (hu : G.W 4000 i j ≤ u)
    (hd : ∀ s ∈ Ioo 4000 t, u < G.W s i j → (1 / 100) * ((1 / 100) * G.r s j () * actualError G i s +
      (99 / 100) * G.x s i * (G.r s j () - G.W s i j)) ≤ κ1 * (G.x s 0 + G.x s 1) + κ0) :
    G.W t i j ≤ u + κ1 * (2 * (41 / 100 * (10 / 13) + (t - 4000) / 10 ^ 6)) + κ0 * (t - 4000) + 1 / 10000 := by
  have hc : Continuous fun s ↦ G.x s 0 + G.x s 1 := (activity_continuous G 0).add (activity_continuous G 1)
  have h := open_upper_face G (.inl (i, j)) rfl (a := 4000) (by norm_num) ht.1 hu
    (fun s hs ↦ relation_noise G htube ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩ i j)
    (fun s ↦ κ1 * (G.x s 0 + G.x s 1) + κ0) ((hc.intervalIntegrable (μ := volume) 4000 t).const_mul κ1 |>.add intervalIntegrable_const)
    (fun s _ ↦ add_nonneg (mul_nonneg hκ1 (add_nonneg ((G.realPath s).property.1 0) ((G.realPath s).property.1 1))) hκ0)
    (fun s hs hsu ↦ by rw [form_drift G hdata]; exact hd s hs hsu)
  rw [quiet_dose_integral] at h
  have hdose := mul_le_mul_of_nonneg_left (quiet_dose G ht.1 R) hκ1
  change G.W t i j ≤ _ at h
  linarith

include hdata htube in
theorem quiet_lo {t : ℝ} (ht : t ∈ Icc (4000 : ℝ) 14010) (R : QuietBox G t) (i j : Fin 6) (u κ1 κ0 : ℝ)
    (hκ1 : 0 ≤ κ1) (hκ0 : 0 ≤ κ0) (hu : u ≤ G.W 4000 i j)
    (hd : ∀ s ∈ Ioo 4000 t, G.W s i j < u → -(κ1 * (G.x s 0 + G.x s 1) + κ0) ≤
      (1 / 100) * ((1 / 100) * G.r s j () * actualError G i s + (99 / 100) * G.x s i * (G.r s j () - G.W s i j))) :
    u - κ1 * (2 * (41 / 100 * (10 / 13) + (t - 4000) / 10 ^ 6)) - κ0 * (t - 4000) - 1 / 10000 ≤ G.W t i j := by
  have hc : Continuous fun s ↦ G.x s 0 + G.x s 1 := (activity_continuous G 0).add (activity_continuous G 1)
  have h := open_lower_face G (.inl (i, j)) rfl (a := 4000) (by norm_num) ht.1 hu
    (fun s hs ↦ relation_noise G htube ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩ i j)
    (fun s ↦ κ1 * (G.x s 0 + G.x s 1) + κ0) ((hc.intervalIntegrable (μ := volume) 4000 t).const_mul κ1 |>.add intervalIntegrable_const)
    (fun s _ ↦ add_nonneg (mul_nonneg hκ1 (add_nonneg ((G.realPath s).property.1 0) ((G.realPath s).property.1 1))) hκ0)
    (fun s hs hsu ↦ by rw [form_drift G hdata]; exact hd s hs hsu)
  rw [quiet_dose_integral] at h
  have hdose := mul_le_mul_of_nonneg_left (quiet_dose G ht.1 R) hκ1
  change _ ≤ G.W t i j at h
  linarith

set_option maxHeartbeats 1000000 in
-- The drift bounds expand the error and trace products.
include hdata hreads hstart hcell htube hside hin he hq0 in
/-- The block through the quiet phase. -/
theorem quiet_block {t : ℝ} (ht : t ∈ Icc (4000 : ℝ) e) (R : QuietBox G t) (i j : Fin 6) (hi : i.val < 2)
    (hj : j.val < 2) : 1364 / 1000 ≤ G.W t i j ∧ G.W t i j ≤ 1432 / 1000 := by
  have ht' : t ∈ Icc (4000 : ℝ) 14010 := ⟨ht.1, ht.2.trans he⟩
  have hend := (strong_end G hdata hreads hstart hcell htube hside hin).1 i j hi hj
  have hsH (s : ℝ) (hs : s ∈ Ioo 4000 t) : s ∈ Icc (0 : ℝ) (140183 / 10) := ⟨by linarith [hs.1], by linarith [hs.2, ht'.2]⟩
  have hrc (s : ℝ) (hs : s ∈ Ioo 4000 t) (k : Fin 6) : G.r s k () ≤ 901 / 1000 := by
    have := (form_caps G hdata hstart hcell (hsH s hs) k).2; norm_num [zAct] at this ⊢; linarith
  constructor
  · have h := quiet_lo G hdata htube ht' R i j (1374 / 1000) (1449 / 100000) (1 / 10 ^ 12) (by norm_num) (by norm_num)
      hend.1 (fun s hs' hsu ↦ by
        have hf := quiet_facts G hdata hreads hstart hcell htube hside hin he hq0 ht R hs'
        have hE := (hf.1 i hi)
        have hsI : s ∈ Icc 4000 t := ⟨hs'.1.le, hs'.2.le⟩
        have hW := R.upper s hsI i j
        unfold quietCap at hW; rw [ite_eq_left ⟨hi, hj⟩] at hW
        have hx (k : Fin 6) : 0 ≤ G.x s k := (G.realPath s).property.1 k
        have hr0 : 0 ≤ G.r s j () := (G.realPath s).property.2 j ()
        have hxi : G.x s i ≤ G.x s 0 + G.x s 1 := by
          rcases fin_lt_two hi with rfl | rfl <;> linarith [hx 0, hx 1]
        have p1 := mul_le_mul_of_nonneg_left hE.1 hr0
        have p2 := mul_le_mul_of_nonneg_right (hrc s hs' j) (show 0 ≤ 145 / 100 * (G.x s 0 + G.x s 1) + 1 / 10 ^ 8 by
          linarith [hx 0, hx 1])
        have p3 := mul_le_mul_of_nonneg_left (show -(145 / 100) ≤ G.r s j () - G.W s i j by linarith) (hx i)
        nlinarith)
    linarith [ht'.2]
  · have h := quiet_up G hdata htube ht' R i j (142 / 100) 0 (92 / 10 ^ 8) le_rfl (by norm_num) hend.2
      (fun s hs' hsu ↦ by
        have hf := quiet_facts G hdata hreads hstart hcell htube hside hin he hq0 ht R hs'
        have hE := (hf.1 i hi)
        have hx (k : Fin 6) : 0 ≤ G.x s k := (G.realPath s).property.1 k
        have hr0 : 0 ≤ G.r s j () := (G.realPath s).property.2 j ()
        have p1 := mul_le_mul_of_nonneg_left hE.2 hr0
        have p3 := mul_nonpos_of_nonneg_of_nonpos (hx i) (show G.r s j () - G.W s i j ≤ 0 by linarith [hrc s hs' j])
        nlinarith [hrc s hs' j])
    linarith [ht'.2]

set_option maxHeartbeats 2000000 in
-- The face cases expand the error and trace products.
include hdata hreads hstart hcell htube hside hin he hq0 in
/-- Every face of the quiet box is strict. -/
theorem quiet_faces {t : ℝ} (ht : t ∈ Icc (4000 : ℝ) e) (R : QuietBox G t) :
    (∀ i j, G.W t i j < quietCap i j) ∧ (∀ i j, quietLow i j < G.W t i j) ∧
    (∀ i : Fin 6, 2 ≤ i.val → G.x t i < 1 / 1000) ∧ (∀ i : Fin 6, i.val < 2 → G.x t i < qpsi t) := by
  have ht' : t ∈ Icc (4000 : ℝ) 14010 := ⟨ht.1, ht.2.trans he⟩
  have R0 := strong_box G hdata hreads hstart hcell htube hside hin
  have h4 : (4000 : ℝ) ∈ Icc (0 : ℝ) 4000 := ⟨by norm_num, le_rfl⟩
  have hR0u := R0.upper 4000 h4
  have hR0l := R0.lower 4000 h4
  obtain ⟨-, -, hsidex⟩ := quiet_side G hdata hreads hstart hcell htube hside hin ht' R
  have hz := zAct_pos
  have hz' : zAct ≤ 52 / 10 ^ 8 := by norm_num [zAct]
  have hfacts (s : ℝ) (hs : s ∈ Ioo 4000 t) := quiet_facts G hdata hreads hstart hcell htube hside hin he hq0 ht R hs
  have hx (s : ℝ) (k : Fin 6) : 0 ≤ G.x s k := (G.realPath s).property.1 k
  have hr (s : ℝ) (k : Fin 6) : 0 ≤ G.r s k () := (G.realPath s).property.2 k ()
  have hsH (s : ℝ) (hs : s ∈ Ioo 4000 t) : s ∈ Icc (0 : ℝ) (140183 / 10) := ⟨by linarith [hs.1], by linarith [hs.2, ht'.2]⟩
  have hrc (s : ℝ) (hs : s ∈ Ioo 4000 t) (k : Fin 6) : G.r s k () ≤ 901 / 1000 := by
    have := (form_caps G hdata hstart hcell (hsH s hs) k).2; norm_num [zAct] at this ⊢; linarith
  have hS (s : ℝ) (hs : s ∈ Ioo 4000 t) : G.x s 0 + G.x s 1 ≤ 83 / 100 := by
    have hsI : s ∈ Icc 4000 t := ⟨hs.1.le, hs.2.le⟩
    linarith [R.act s hsI 0 (by decide), R.act s hsI 1 (by decide), qpsi_le hs.1.le]
  have hside0 (s : ℝ) (hs : s ∈ Ioo 4000 t) := hsidex s ⟨by linarith [hs.1], hs.2.le⟩
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · -- upper faces
    by_cases hAB : i.val < 2 ∧ j.val < 2
    · unfold quietCap; rw [ite_eq_left hAB]
      have := (quiet_block G hdata hreads hstart hcell htube hside hin he hq0 ht R i j hAB.1 hAB.2).2; linarith
    by_cases hC : i = 2 ∧ j.val < 2
    · obtain ⟨rfl, hj⟩ := hC
      have hcap : quietCap 2 j = -(1 / 2) := by
        unfold quietCap; rw [ite_eq_right (by omega), ite_eq_left ⟨rfl, hj⟩]
      rw [hcap]
      have hu0 : G.W 4000 2 j ≤ -1 := (hR0u 2 j).trans_eq (strongCap_C hj)
      have h := quiet_up G hdata htube ht' R 2 j (-1) (3623 / 10 ^ 7) (3 / 10 ^ 8) (by norm_num) (by norm_num) hu0
        (fun s hs _ ↦ by
          have hE := (hfacts s hs).2.1
          have hsI : s ∈ Icc 4000 t := ⟨hs.1.le, hs.2.le⟩
          have hWl := (quietLow_ge 2 j).trans (R.lower s hsI 2 j)
          have hWu : G.W s 2 j ≤ -(1 / 2) := by have := R.upper s hsI 2 j; rwa [hcap] at this
          have hx2 := (hside0 s hs 2 (by decide)).1
          have hr0 := hr s j; have hrj := hrc s hs j
          have hS0 : 0 ≤ G.x s 0 + G.x s 1 := by linarith [hx s 0, hx s 1]
          have p1 := mul_le_mul_of_nonneg_left hE.2 hr0
          have p2 := mul_le_mul_of_nonneg_right hrj (show 0 ≤ 402 / 100 * (G.x s 0 + G.x s 1) + 1 / 10 ^ 5 by linarith)
          have p3 := mul_le_mul hx2 (show G.r s j () - G.W s 2 j ≤ 4921 / 1000 by linarith) (by linarith) hz.le
          nlinarith)
      linarith [ht'.2]
    have hcap : quietCap i j = 3 / 1000 := by unfold quietCap; rw [ite_eq_right hAB, ite_eq_right hC]
    rw [hcap]
    by_cases hiA : i.val < 2
    · have hj : 2 ≤ j.val := by omega
      have hu0 : G.W 4000 i j ≤ 2 / 1000 := (hR0u i j).trans_eq (strongCap_AB_side hiA hj)
      have h := quiet_up G hdata htube ht' R i j (2 / 1000) 0 (1 / 10 ^ 12) le_rfl (by norm_num) hu0
        (fun s hs hsu ↦ by
          have hE := (hfacts s hs).1 i hiA
          have hrj := (hside0 s hs j hj).2
          have hr0 := hr s j
          have p1 := mul_le_mul_of_nonneg_left hE.2 hr0
          have p2 := mul_le_mul_of_nonneg_right hrj (show (0 : ℝ) ≤ 101 / 10000 by norm_num)
          have p3 := mul_nonpos_of_nonneg_of_nonpos (hx s i) (show G.r s j () - G.W s i j ≤ 0 by linarith)
          nlinarith)
      linarith [ht'.2]
    have hi2 : 2 ≤ i.val := by omega
    have hu0 : G.W 4000 i j ≤ 2 / 1000 := (hR0u i j).trans (strongCap_side hi2 j)
    by_cases h3 : 3 ≤ i.val
    · have h := quiet_up G hdata htube ht' R i j (2 / 1000) (3 / 10 ^ 7) (1 / 10 ^ 8) (by norm_num) (by norm_num) hu0
        (fun s hs _ ↦ by
          have hE := (hfacts s hs).2.2.1 i h3
          have hsI : s ∈ Icc 4000 t := ⟨hs.1.le, hs.2.le⟩
          have hWl : -(3 / 1000) ≤ G.W s i j := by
            have := R.lower s hsI i j; unfold quietLow at this; rwa [ite_eq_right (by omega), ite_eq_left h3] at this
          have hxi := (hside0 s hs i hi2).1
          have hr0 := hr s j; have hrj := hrc s hs j
          have hS0 : 0 ≤ G.x s 0 + G.x s 1 := by linarith [hx s 0, hx s 1]
          have p1 := mul_le_mul_of_nonneg_left (le_abs_self (actualError G i s)) hr0
          have p2 := mul_le_mul_of_nonneg_left hE hr0
          have p3 := mul_le_mul_of_nonneg_right hrj (show 0 ≤ 3 / 1000 * (G.x s 0 + G.x s 1) + 1 / 10 ^ 8 by linarith)
          have p4 := mul_le_mul_of_nonneg_left (show G.r s j () - G.W s i j ≤ 904 / 1000 by linarith) (hx s i)
          have p5 := mul_le_mul_of_nonneg_right hxi (show (0 : ℝ) ≤ 904 / 1000 by norm_num)
          nlinarith)
      linarith [ht'.2]
    · have hi : i = 2 := Fin.ext (by omega)
      subst hi
      have hj : 2 ≤ j.val := by by_contra hh; exact hC ⟨rfl, by omega⟩
      have h := quiet_up G hdata htube ht' R 2 j (2 / 1000) 0 (1 / 10 ^ 9) le_rfl (by norm_num) hu0
        (fun s hs hsu ↦ by
          have hE := (hfacts s hs).2.1
          have hrj := (hside0 s hs j hj).2
          have hr0 := hr s j
          have hS0 : 0 ≤ G.x s 0 + G.x s 1 := by linarith [hx s 0, hx s 1]
          have hSs := hS s hs
          have p1 := mul_le_mul_of_nonneg_left hE.2 hr0
          have p2 := mul_le_mul_of_nonneg_right hrj (show 0 ≤ 402 / 100 * (G.x s 0 + G.x s 1) + 1 / 10 ^ 5 by linarith)
          have p3 := mul_nonpos_of_nonneg_of_nonpos (hx s 2) (show G.r s j () - G.W s 2 j ≤ 0 by linarith)
          have p4 := mul_le_mul_of_nonneg_left hSs hz.le
          nlinarith)
      linarith [ht'.2]
  · -- lower faces
    by_cases hAB : i.val < 2 ∧ j.val < 2
    · unfold quietLow; rw [ite_eq_left hAB]
      have := (quiet_block G hdata hreads hstart hcell htube hside hin he hq0 ht R i j hAB.1 hAB.2).1; linarith
    by_cases h3 : 3 ≤ i.val
    · have hlow : quietLow i j = -(3 / 1000) := by unfold quietLow; rw [ite_eq_right hAB, ite_eq_left h3]
      rw [hlow]
      have hu0 : -(2 / 1000) ≤ G.W 4000 i j := by
        have := hR0l i j; unfold strongLow at this; rwa [ite_eq_left h3] at this
      have h := quiet_lo G hdata htube ht' R i j (-(2 / 1000)) (3 / 10 ^ 7) (1 / 10 ^ 8) (by norm_num) (by norm_num) hu0
        (fun s hs hsu ↦ by
          have hE := (hfacts s hs).2.2.1 i h3
          have hr0 := hr s j; have hrj := hrc s hs j
          have hS0 : 0 ≤ G.x s 0 + G.x s 1 := by linarith [hx s 0, hx s 1]
          have p1 := mul_le_mul_of_nonneg_left (neg_abs_le (actualError G i s)) hr0
          have p2 := mul_le_mul_of_nonneg_left hE hr0
          have p3 := mul_le_mul_of_nonneg_right hrj (show 0 ≤ 3 / 1000 * (G.x s 0 + G.x s 1) + 1 / 10 ^ 8 by linarith)
          have p4 := mul_nonneg (hx s i) (show 0 ≤ G.r s j () - G.W s i j by linarith)
          nlinarith)
      linarith [ht'.2]
    · have hlow : quietLow i j = -(402 / 100) := by unfold quietLow; rw [ite_eq_right hAB, ite_eq_right h3]
      rw [hlow]
      have hu0 : -(401 / 100) ≤ G.W 4000 i j := by
        have := hR0l i j; unfold strongLow at this; rwa [ite_eq_right h3] at this
      have h := quiet_lo G hdata htube ht' R i j (-(401 / 100)) (131 / 10 ^ 6) (1 / 10 ^ 12) (by norm_num) (by norm_num) hu0
        (fun s hs hsu ↦ by
          have hr0 := hr s j; have hrj := hrc s hs j
          have hS0 : 0 ≤ G.x s 0 + G.x s 1 := by linarith [hx s 0, hx s 1]
          have p4 := mul_nonneg (hx s i) (show 0 ≤ G.r s j () - G.W s i j by linarith)
          by_cases hiA : i.val < 2
          · have hE := ((hfacts s hs).1 i hiA).1
            have p1 := mul_le_mul_of_nonneg_left hE hr0
            have p2 := mul_le_mul_of_nonneg_right hrj (show 0 ≤ 145 / 100 * (G.x s 0 + G.x s 1) + 1 / 10 ^ 8 by linarith)
            nlinarith
          · have hi : i = 2 := Fin.ext (by omega)
            subst hi
            have hE := (hfacts s hs).2.1.1
            have p1 := mul_le_mul_of_nonneg_left hE hr0
            have p2 := mul_le_mul_of_nonneg_right hrj (show (0 : ℝ) ≤ 1 / 10 ^ 8 by norm_num)
            nlinarith)
      linarith [ht'.2]
  · exact lt_of_le_of_lt (hsidex t ⟨by linarith [ht.1], le_rfl⟩ i hi).1 (by linarith)
  · have h4' : ((400000 : ℕ) : ℝ) / 100 = 4000 := by norm_num
    have hν : G.data.activity.ν = 100 := (physical_constants G hdata).1
    have hend := (strong_end G hdata hreads hstart hcell htube hside hin).2.1 i hi
    have h := decay_step G hcell 400000 i (ψ₀ := 41 / 100) (t := t) (by norm_num) (by rw [h4']; exact ht.1)
      (by linarith [ht'.2]) (by unfold cellCount; norm_num) hν (by rw [h4']; linarith [hend.2])
      (fun r hr ↦ by rw [h4'] at hr ⊢; exact R.act r hr i hi)
      (fun r hr ↦ by
        rw [h4'] at hr ⊢
        have hf := ((hfacts r hr).2.2.2 i hi)
        have hrI : r ∈ Icc 4000 t := ⟨hr.1.le, hr.2.le⟩
        have h0 := R.act r hrI 0 (by decide); have h1 := R.act r hrI 1 (by decide)
        change G.x r 0 ≤ psi 4000 (41 / 100) r at h0
        change G.x r 1 ≤ psi 4000 (41 / 100) r at h1
        refine ⟨by linarith [hf.1], fun hsm ↦ hf.2 (by linarith)⟩)
    rw [h4'] at h
    exact h

/-- The quiet box's faces, from time 4000. -/
abbrev QuietFace := (Fin 6 × Fin 6) ⊕ (Fin 6 × Fin 6) ⊕ Fin 6 ⊕ Fin 6

def quietFaceValue (G : PhysicalGlobalData 6 2 Unit Unit) (s : ℝ≥0) : QuietFace → ℝ
  | .inl (i, j) => G.W (4000 + s) i j
  | .inr (.inl (i, j)) => -G.W (4000 + s) i j
  | .inr (.inr (.inl i)) => if 2 ≤ i.val then G.x (4000 + s) i else 0
  | .inr (.inr (.inr i)) => if i.val < 2 then G.x (4000 + s) i - qpsi (4000 + s) else -1

def quietFaceCap : QuietFace → ℝ
  | .inl (i, j) => quietCap i j
  | .inr (.inl (i, j)) => -quietLow i j
  | .inr (.inr (.inl _)) => 1 / 1000
  | .inr (.inr (.inr _)) => 0

theorem quiet_box_of_faces {t : ℝ≥0}
    (h : ∀ s ≤ t, ∀ c, quietFaceValue G s c ≤ quietFaceCap c) : QuietBox G (4000 + t) := by
  have hs (r : ℝ) (hr : r ∈ Icc 4000 (4000 + (t : ℝ))) : (r - 4000).toNNReal ≤ t :=
    Real.toNNReal_le_iff_le_coe.mpr (by linarith [hr.2])
  have hc (r : ℝ) (hr : r ∈ Icc 4000 (4000 + (t : ℝ))) : 4000 + (((r - 4000).toNNReal : ℝ≥0) : ℝ) = r := by
    rw [Real.coe_toNNReal _ (by linarith [hr.1])]; ring
  refine ⟨fun r hr i j ↦ ?_, fun r hr i j ↦ ?_, fun r hr i hi ↦ ?_, fun r hr i hi ↦ ?_⟩
  · have hh := h _ (hs r hr) (.inr (.inl (i, j)))
    simp only [quietFaceValue, quietFaceCap, hc r hr] at hh
    linarith
  · have hh := h _ (hs r hr) (.inl (i, j))
    simp only [quietFaceValue, quietFaceCap, hc r hr] at hh
    exact hh
  · have hh := h _ (hs r hr) (.inr (.inr (.inl i)))
    simp only [quietFaceValue, quietFaceCap, hc r hr, hi, ite_true] at hh
    exact hh
  · have hh := h _ (hs r hr) (.inr (.inr (.inr i)))
    simp only [quietFaceValue, quietFaceCap, hc r hr, hi, ite_true] at hh
    linarith

include hdata hreads hstart hcell htube hside hin he hq0 in
/-- The quiet box holds through the quiet end. -/
theorem quiet_box (he4 : 4000 ≤ e) : QuietBox G e := by
  let T : ℝ≥0 := ⟨e - 4000, by linarith⟩
  have hcont (c : QuietFace) : Continuous (fun s : ℝ≥0 ↦ quietFaceValue G s c) := by
    rcases c with ⟨i, j⟩ | (⟨i, j⟩ | (i | i))
    · unfold quietFaceValue PhysicalGlobalData.W mindRelation; fun_prop
    · unfold quietFaceValue PhysicalGlobalData.W mindRelation; fun_prop
    · by_cases hi : 2 ≤ i.val
      · simp only [quietFaceValue, hi, ite_true]; unfold PhysicalGlobalData.x mindActivity; fun_prop
      · simp only [quietFaceValue, hi, ite_false]; fun_prop
    · by_cases hi : i.val < 2
      · simp only [quietFaceValue, hi, ite_true]; unfold PhysicalGlobalData.x mindActivity qpsi psi; fun_prop
      · simp only [quietFaceValue, hi, ite_false]; fun_prop
  have R0 := strong_box G hdata hreads hstart hcell htube hside hin
  have h4 : (4000 : ℝ) ∈ Icc (0 : ℝ) 4000 := ⟨by norm_num, le_rfl⟩
  have hend := strong_end G hdata hreads hstart hcell htube hside hin
  have hsidez := strong_facts G hdata hreads hstart hcell htube hside hin h4 R0
  have h0 (c : QuietFace) : quietFaceValue G 0 c ≤ quietFaceCap c := by
    rcases c with ⟨i, j⟩ | (⟨i, j⟩ | (i | i))
    · simp only [quietFaceValue, quietFaceCap, NNReal.coe_zero, add_zero]
      have hu := R0.upper 4000 h4 i j
      unfold quietCap; unfold strongCap at hu
      split_ifs at hu ⊢ with h1 h2 <;> first | linarith [((hend.1 i j h1.1 h1.2)).2] | linarith
    · simp only [quietFaceValue, quietFaceCap, NNReal.coe_zero, add_zero]
      have hl := R0.lower 4000 h4 i j
      unfold quietLow; unfold strongLow at hl
      split_ifs at hl ⊢ with h1 h2 <;> first | linarith [((hend.1 i j h1.1 h1.2)).1] | linarith
    · simp only [quietFaceValue, quietFaceCap, NNReal.coe_zero, add_zero]
      split_ifs with hi
      · exact R0.quiet 4000 h4 i hi
      · norm_num
    · simp only [quietFaceValue, quietFaceCap, NNReal.coe_zero, add_zero]
      split_ifs with hi
      · have := (hend.2.1 i hi).2
        have hq : qpsi 4000 = 41 / 100 + 1 / 10 ^ 6 := by unfold qpsi psi; simp
        rw [hq]; linarith
      · norm_num
  have hall := continuous_prefix_barrier (T := T) (fun s c ↦ quietFaceValue G s c) quietFaceCap hcont h0
    (fun t ht hprefix s hs c ↦ by
      have R := quiet_box_of_faces G (t := s) (fun q hq c ↦ hprefix q (hq.trans hs) c)
      have hse : (4000 : ℝ) + s ∈ Icc (4000 : ℝ) e := ⟨by linarith [s.coe_nonneg], by
        have : (s : ℝ) ≤ T := by exact_mod_cast hs.trans ht
        change (s : ℝ) ≤ e - 4000 at this
        linarith⟩
      obtain ⟨hu, hl, hq, ha⟩ := quiet_faces G hdata hreads hstart hcell htube hside hin he hq0 hse R
      rcases c with ⟨i, j⟩ | (⟨i, j⟩ | (i | i))
      · exact hu i j
      · change -G.W (4000 + s) i j < -quietLow i j; linarith [hl i j]
      · change (if 2 ≤ i.val then G.x (4000 + s) i else 0) < 1 / 1000
        split_ifs with hi
        · exact hq i hi
        · norm_num
      · change (if i.val < 2 then G.x (4000 + s) i - qpsi (4000 + s) else -1) < 0
        split_ifs with hi
        · linarith [ha i hi]
        · norm_num)
  have hb := quiet_box_of_faces G (t := T) (fun s hs c ↦ (hall s hs c).le)
  have hT : (4000 : ℝ) + (T : ℝ) = e := by change (4000 : ℝ) + (e - 4000) = e; ring
  rw [hT] at hb
  exact hb

end
end MindFormal.A705SupportPrograms.Shared
