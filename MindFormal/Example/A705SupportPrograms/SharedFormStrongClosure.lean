import MindFormal.Example.A705SupportPrograms.SharedFormStrongErrors

set_option linter.style.header false
set_option linter.style.longLine false

/-! The strong box's strict faces and its first-exit closure: the box holds on the whole strong
pairing `[0, 4000]`. -/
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

theorem initial_le (i j : Fin 6) : (A617PaperConsumers.Formation.initialRelation i j : ℝ) ≤ 0 := by
  unfold A617PaperConsumers.Formation.initialRelation; split_ifs <;> norm_num

theorem initial_ge (i j : Fin 6) : -(4 : ℝ) ≤ A617PaperConsumers.Formation.initialRelation i j := by
  unfold A617PaperConsumers.Formation.initialRelation; split_ifs <;> norm_num

theorem initial_side {i j : Fin 6} (h : 3 ≤ i.val ∨ (i = 2 ∧ 2 ≤ j.val)) :
    (A617PaperConsumers.Formation.initialRelation i j : ℝ) = 0 := by
  unfold A617PaperConsumers.Formation.initialRelation
  rcases h with h | ⟨rfl, h⟩
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; norm_num
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; norm_num

include htube in
theorem relation_noise {r : ℝ} (hr : r ∈ Icc (0 : ℝ) (140183 / 10)) (i j : Fin 6) :
    |G.driver r.toNNReal (.inl (i, j))| ≤ 1 / 20000 := htube r hr (.inl (i, j))

set_option maxHeartbeats 2000000 in
-- The six-content case expansions of the prediction bounds are long linear arithmetic.
include hdata hreads hstart hcell htube hside hin in
/-- Every face of the strong box is strict. -/
theorem strong_faces {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 4000) (R : StrongBox G t) :
    (∀ i j, G.W t i j < strongCap i j) ∧ (∀ i j, strongLow i < G.W t i j) ∧
    (∀ i : Fin 6, 2 ≤ i.val → G.x t i < 1 / 1000) ∧ (∀ i : Fin 6, i.val < 2 → G.x t i < 45 / 100) := by
  obtain ⟨-, -, hsidex, -, htarg⟩ := strong_facts G hdata hreads hstart hcell htube hside hin ht R
  have hz := zAct_pos
  have hz' : zAct ≤ 1 / 10 ^ 6 := by norm_num [zAct]
  have hH (s : ℝ) (hs : s ∈ Icc 0 t) : s ∈ Icc (0 : ℝ) (140183 / 10) := ⟨hs.1, hs.2.trans (ht.2.trans (by norm_num))⟩
  have hx0 s (k : Fin 6) : 0 ≤ G.x s k := (G.realPath s).property.1 k
  have hr0 s (k : Fin 6) : 0 ≤ G.r s k () := (G.realPath s).property.2 k ()
  have hrS s (hs : s ∈ Icc 0 t) (k : Fin 6) (hk : 2 ≤ k.val) := (hsidex s hs k hk).2
  have hrA s (hs : s ∈ Icc 0 t) (k : Fin 6) (hk : k.val < 2) := strong_traces G hstart R hs k hk
  have hrall s (hs : s ∈ Icc 0 t) (k : Fin 6) : G.r s k () ≤ 45 / 100 := by
    by_cases hk : k.val < 2
    · exact hrA s hs k hk
    · exact (hrS s hs k (by omega)).trans (by linarith)
  have herr s (hs : s ∈ Icc 0 t) (k : Fin 6) := strong_errors G hdata hreads hstart hcell htube hside hin ht R hs k
  have hdrift s (k l : Fin 6) := form_drift G hdata k l s
  have hW0 (k l : Fin 6) : G.W 0 k l = A617PaperConsumers.Formation.initialRelation k l := start_relation G hstart k l
  have hsW (k l : Fin 6) : G.state 0 (.inl (k, l)) = A617PaperConsumers.Formation.initialRelation k l := hW0 k l
  -- constant-bound faces on any window `[a, e]` inside the box
  have upper_const (i j : Fin 6) (a e u Bc : ℝ) (ha : 0 ≤ a) (hae : a ≤ e) (het : e ≤ t) (hu : G.W a i j ≤ u)
      (hB0 : 0 ≤ Bc)
      (hd : ∀ s ∈ Icc a e, u < G.W s i j → (1 / 100) * ((1 / 100) * G.r s j () * actualError G i s +
        (99 / 100) * G.x s i * (G.r s j () - G.W s i j)) ≤ Bc) :
      G.W e i j ≤ u + Bc * (e - a) + 2 * (1 / 20000) := by
    have h := A617PaperConsumers.coordinate_upper_face G (.inl (i, j)) rfl ha hae hu
      (fun s hs ↦ relation_noise G htube (hH s ⟨ha.trans hs.1, hs.2.trans het⟩) i j) (fun _ ↦ Bc)
      intervalIntegrable_const (fun _ _ ↦ hB0) (fun s hs hsu ↦ by rw [hdrift]; exact hd s hs hsu)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at h
    change G.W e i j ≤ _ at h
    linarith
  have lower_const (i j : Fin 6) (a e u Bc : ℝ) (ha : 0 ≤ a) (hae : a ≤ e) (het : e ≤ t) (hu : u ≤ G.W a i j)
      (hB0 : 0 ≤ Bc)
      (hd : ∀ s ∈ Icc a e, G.W s i j < u → -Bc ≤ (1 / 100) * ((1 / 100) * G.r s j () * actualError G i s +
        (99 / 100) * G.x s i * (G.r s j () - G.W s i j))) :
      u - Bc * (e - a) - 2 * (1 / 20000) ≤ G.W e i j := by
    have h := A617PaperConsumers.coordinate_lower_face G (.inl (i, j)) rfl ha hae hu
      (fun s hs ↦ relation_noise G htube (hH s ⟨ha.trans hs.1, hs.2.trans het⟩) i j) (fun _ ↦ Bc)
      intervalIntegrable_const (fun _ _ ↦ hB0) (fun s hs hsu ↦ by rw [hdrift]; exact hd s hs hsu)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at h
    change _ ≤ G.W e i j at h
    linarith
  have hin' (s : ℝ) (hs : s ∈ Icc 0 t) := (⟨hs.1, hs.2⟩ : s ∈ Icc 0 t)
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · -- upper faces
    by_cases hAB : i.val < 2 ∧ j.val < 2
    · unfold strongCap; rw [ite_eq_left hAB]
      have hfirst (b : ℝ) (hb : b ∈ Icc 0 t) (hb1 : b ≤ 1) : G.W b i j ≤ 72 / 10000 := by
        have h := upper_const i j 0 b 0 (7 / 1000) le_rfl hb.1 hb.2 (by rw [hW0]; exact initial_le i j)
          (by norm_num) (fun s hs hsu ↦ by
            have hss : s ∈ Icc 0 t := ⟨hs.1, hs.2.trans hb.2⟩
            have he := ((herr s hss i).1 hAB.1).2
            have hxa := R.act s hss i hAB.1
            have hra := hrA s hss j hAB.2
            have hx := hx0 s i
            have hr := hr0 s j
            nlinarith [mul_nonneg hx hr, mul_nonneg hx hsu.le])
        nlinarith [hb.1]
      by_cases ht1 : t ≤ 1
      · have := hfirst t ⟨ht.1, le_rfl⟩ ht1; linarith
      · push Not at ht1
        have h1 := hfirst 1 ⟨by norm_num, ht1.le⟩ le_rfl
        have h := upper_const i j 1 t 2 0 (by norm_num) ht1.le le_rfl (by linarith) le_rfl
          (fun s hs hsu ↦ by
            have hss : s ∈ Icc 0 t := ⟨by linarith [hs.1], hs.2⟩
            have he := ((herr s hss i).1 hAB.1).2
            have hfl := strong_floor G hdata hreads hstart hcell htube hside hin ht R ⟨hs.1, hs.2⟩ i hAB.1
            have hra := hrA s hss j hAB.2
            have hr := hr0 s j
            nlinarith)
        linarith
    · by_cases hAS : i.val < 2
      · have hj : 2 ≤ j.val := by omega
        rw [strongCap_AB_side hAS hj]
        have h := upper_const i j 0 t (1 / 1000) ((1 / 100) * ((1 / 100) * zAct * (10362 / 100))) le_rfl ht.1
          le_rfl (by rw [hW0]; linarith [initial_le i j]) (by positivity) (fun s hs hsu ↦ by
            have he := ((herr s hs i).1 hAS).2
            have he0 := ((herr s hs i).1 hAS).1
            have hrj := hrS s hs j hj
            have hr := hr0 s j
            have hx := hx0 s i
            have hneg : G.x s i * (G.r s j () - G.W s i j) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos hx (by linarith)
            nlinarith [mul_le_mul_of_nonneg_right hrj (show (0 : ℝ) ≤ actualError G i s by linarith)])
        nlinarith [ht.2]
      · by_cases hC : i = 2 ∧ j.val < 2
        · obtain ⟨rfl, hj⟩ := hC
          rw [strongCap_C hj]
          have h := upper_const 2 j 0 t (A617PaperConsumers.Formation.initialRelation 2 j) (163 / 10 ^ 6)
            le_rfl ht.1 le_rfl (by rw [hW0]) (by norm_num) (fun s hs _ ↦ by
              have he := ((herr s hs 2).2.1 rfl).2
              have he0 := ((herr s hs 2).2.1 rfl).1
              have hrj := hrA s hs j hj
              have hr := hr0 s j
              have hxC := (hsidex s hs 2 (by decide)).1
              have hx := hx0 s 2
              have hWl : -(401 / 100 : ℝ) ≤ G.W s 2 j := (strongLow_ge 2).trans (R.lower s hs 2 j)
              nlinarith [mul_le_mul_of_nonneg_right hrj (show (0 : ℝ) ≤ 361 / 100 by norm_num),
                mul_nonneg hr (show (0 : ℝ) ≤ actualError G 2 s + 1 / 10 ^ 7 by linarith),
                mul_le_mul_of_nonneg_left (show G.r s j () - G.W s 2 j ≤ 45 / 100 + 401 / 100 by linarith) hx])
          have hinit : (A617PaperConsumers.Formation.initialRelation 2 j : ℝ) ≤ -2 := by
            rcases fin_lt_two hj with rfl | rfl <;> norm_num [A617PaperConsumers.Formation.initialRelation]
          nlinarith [ht.2]
        · have hside' : 3 ≤ i.val ∨ (i = 2 ∧ 2 ≤ j.val) := by
            by_cases h3 : 3 ≤ i.val
            · exact Or.inl h3
            · right; constructor
              · exact Fin.ext (by omega)
              · by_contra hj; exact hC ⟨Fin.ext (by omega), by omega⟩
          have hcap : strongCap i j = 2 / 1000 := by
            unfold strongCap; rw [ite_eq_right hAB, ite_eq_right hC]
          rw [hcap]
          have hiS : 2 ≤ i.val := by
            rcases hside' with h | ⟨h, _⟩
            · omega
            · rw [h]; decide
          have h := upper_const i j 0 t (1 / 1000) (1 / 10 ^ 7) le_rfl ht.1 le_rfl
            (by rw [hW0, initial_side hside']; norm_num) (by norm_num) (fun s hs hsu ↦ by
              have hxi := (hsidex s hs i hiS).1
              have hx := hx0 s i
              have hr := hr0 s j
              have hrj := hrall s hs j
              have hneg : G.x s i * (G.r s j () - G.W s i j) ≤ zAct * (45 / 100) := by
                have : G.r s j () - G.W s i j ≤ 45 / 100 := by linarith
                calc G.x s i * (G.r s j () - G.W s i j) ≤ G.x s i * (45 / 100) :=
                      mul_le_mul_of_nonneg_left this hx
                  _ ≤ zAct * (45 / 100) := by nlinarith
              rcases hside' with h3 | ⟨rfl, hj⟩
              · have he := abs_le.mp ((herr s hs i).2.2 h3)
                nlinarith [mul_le_mul_of_nonneg_left he.2 hr, mul_le_mul_of_nonneg_right hrj
                  (show (0 : ℝ) ≤ 2 / 1000 by norm_num)]
              · have he := ((herr s hs 2).2.1 rfl).2
                have hrz := hrS s hs j hj
                nlinarith [mul_le_mul_of_nonneg_left he hr, mul_le_mul_of_nonneg_right hrz
                  (show (0 : ℝ) ≤ 361 / 100 by norm_num)])
          nlinarith [ht.2]
  · -- lower faces
    by_cases h3 : 3 ≤ i.val
    · unfold strongLow; rw [ite_eq_left h3]
      have h := lower_const i j 0 t (-(1 / 1000)) (1 / 10 ^ 7) le_rfl ht.1 le_rfl
        (by rw [hW0, initial_side (Or.inl h3)]; norm_num) (by norm_num) (fun s hs hsu ↦ by
          have he := abs_le.mp ((herr s hs i).2.2 h3)
          have hx := hx0 s i
          have hr := hr0 s j
          have hrj := hrall s hs j
          have hpos : 0 ≤ G.x s i * (G.r s j () - G.W s i j) := mul_nonneg hx (by linarith)
          nlinarith [mul_le_mul_of_nonneg_left he.1 hr, mul_le_mul_of_nonneg_right hrj
            (show (0 : ℝ) ≤ 2 / 1000 by norm_num)])
      nlinarith [ht.2]
    · unfold strongLow; rw [ite_eq_right h3]
      have hi2 : i.val ≤ 2 := by omega
      have h := lower_const i j 0 t (-4) (1 / 10 ^ 8) le_rfl ht.1 le_rfl
        (by rw [hW0]; exact initial_ge i j) (by norm_num) (fun s hs hsu ↦ by
          have hx := hx0 s i
          have hr := hr0 s j
          have hrj := hrall s hs j
          have hpos : 0 ≤ G.x s i * (G.r s j () - G.W s i j) := mul_nonneg hx (by linarith)
          by_cases hiA : i.val < 2
          · have he := ((herr s hs i).1 hiA).1
            nlinarith [mul_nonneg hr (show (0 : ℝ) ≤ actualError G i s by linarith)]
          · have hi2' : i = 2 := Fin.ext (by omega)
            subst hi2'
            have he := ((herr s hs 2).2.1 rfl).1
            nlinarith [mul_le_mul_of_nonneg_right hrj (show (0 : ℝ) ≤ 1 / 10 ^ 7 by norm_num),
              mul_nonneg hr (show (0 : ℝ) ≤ actualError G 2 s + 1 / 10 ^ 7 by linarith)])
      nlinarith [ht.2]
  · exact lt_of_le_of_lt (hsidex t ⟨ht.1, le_rfl⟩ i hi).1 (by linarith)
  · have h := (act_band_at G hdata hcell 0 (t := t) (by norm_num; exact ht.1) (ht.2.trans (by norm_num)) i
      (lo := 379 / 1000) (hi := 416 / 1000) (by norm_num) (by norm_num)
      (fun q hq ↦ htarg q ⟨by have := hq.1; simp only [Nat.cast_zero, zero_div] at this; linarith, hq.2⟩ i hi)).1
    simp only [Nat.cast_zero, zero_div] at h
    rw [start_activity G hstart i] at h
    have hm : max (0 - 416 / 1000 : ℝ) 0 = 0 := by norm_num
    rw [hm] at h
    linarith

/-- The strong box's faces. -/
abbrev StrongFace := (Fin 6 × Fin 6) ⊕ (Fin 6 × Fin 6) ⊕ Fin 6 ⊕ Fin 6

def strongFaceValue (G : PhysicalGlobalData 6 2 Unit Unit) (s : ℝ≥0) : StrongFace → ℝ
  | .inl (i, j) => G.W s i j
  | .inr (.inl (i, j)) => -G.W s i j
  | .inr (.inr (.inl i)) => if 2 ≤ i.val then G.x s i else 0
  | .inr (.inr (.inr i)) => if i.val < 2 then G.x s i else 0

def strongFaceCap : StrongFace → ℝ
  | .inl (i, j) => strongCap i j
  | .inr (.inl (i, _)) => -strongLow i
  | .inr (.inr (.inl _)) => 1 / 1000
  | .inr (.inr (.inr _)) => 45 / 100

theorem strong_box_of_faces {t : ℝ≥0}
    (h : ∀ s ≤ t, ∀ c, strongFaceValue G s c ≤ strongFaceCap c) : StrongBox G t := by
  have hs (r : ℝ) (hr : r ∈ Icc 0 (t : ℝ)) : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hr.2
  have hc (r : ℝ) (hr : r ∈ Icc 0 (t : ℝ)) : ((r.toNNReal : ℝ≥0) : ℝ) = r := Real.coe_toNNReal r hr.1
  refine ⟨fun r hr i j ↦ ?_, fun r hr i j ↦ ?_, fun r hr i hi ↦ ?_, fun r hr i hi ↦ ?_⟩
  · have hh := h r.toNNReal (hs r hr) (.inr (.inl (i, j)))
    simp only [strongFaceValue, strongFaceCap, hc r hr] at hh
    linarith
  · have hh := h r.toNNReal (hs r hr) (.inl (i, j))
    simp only [strongFaceValue, strongFaceCap, hc r hr] at hh
    exact hh
  · have hh := h r.toNNReal (hs r hr) (.inr (.inr (.inl i)))
    simp only [strongFaceValue, strongFaceCap, hc r hr, hi, ite_true] at hh
    exact hh
  · have hh := h r.toNNReal (hs r hr) (.inr (.inr (.inr i)))
    simp only [strongFaceValue, strongFaceCap, hc r hr, hi, ite_true] at hh
    exact hh

include hdata hreads hstart hcell htube hside hin in
/-- The strong box holds through the whole strong pairing. -/
theorem strong_box : StrongBox G 4000 := by
  have hcont (c : StrongFace) : Continuous (fun s : ℝ≥0 ↦ strongFaceValue G s c) := by
    rcases c with ⟨i, j⟩ | (⟨i, j⟩ | (i | i))
    · unfold strongFaceValue PhysicalGlobalData.W mindRelation; fun_prop
    · unfold strongFaceValue PhysicalGlobalData.W mindRelation; fun_prop
    · by_cases hi : 2 ≤ i.val
      · simp only [strongFaceValue, hi, ite_true]; unfold PhysicalGlobalData.x mindActivity; fun_prop
      · simp only [strongFaceValue, hi, ite_false]; fun_prop
    · by_cases hi : i.val < 2
      · simp only [strongFaceValue, hi, ite_true]; unfold PhysicalGlobalData.x mindActivity; fun_prop
      · simp only [strongFaceValue, hi, ite_false]; fun_prop
  have h0 (c : StrongFace) : strongFaceValue G 0 c ≤ strongFaceCap c := by
    rcases c with ⟨i, j⟩ | (⟨i, j⟩ | (i | i))
    · simp only [strongFaceValue, strongFaceCap, NNReal.coe_zero]
      rw [start_relation G hstart]
      have := initial_le i j
      unfold strongCap; split_ifs with h1 h2
      · linarith
      · obtain ⟨rfl, hj⟩ := h2
        rcases fin_lt_two hj with rfl | rfl <;> norm_num [A617PaperConsumers.Formation.initialRelation]
      · linarith
    · simp only [strongFaceValue, strongFaceCap, NNReal.coe_zero]
      rw [start_relation G hstart]
      have := initial_ge i j
      have := strongLow_ge i
      unfold strongLow; split_ifs with h3
      · rw [initial_side (Or.inl h3)]; norm_num
      · linarith
    · simp only [strongFaceValue, strongFaceCap, NNReal.coe_zero]
      split_ifs
      · rw [start_activity G hstart]; norm_num
      · norm_num
    · simp only [strongFaceValue, strongFaceCap, NNReal.coe_zero]
      split_ifs
      · rw [start_activity G hstart]; norm_num
      · norm_num
  have hall := continuous_prefix_barrier (T := 4000) (strongFaceValue G) strongFaceCap hcont h0
    (by
      intro t ht hprefix s hs c
      have R := strong_box_of_faces G (t := s) (fun q hq c ↦ hprefix q (hq.trans hs) c)
      have hs4 : (s : ℝ) ∈ Icc (0 : ℝ) 4000 := ⟨s.coe_nonneg, by exact_mod_cast hs.trans ht⟩
      obtain ⟨hu, hl, hq, ha⟩ := strong_faces G hdata hreads hstart hcell htube hside hin hs4 R
      rcases c with ⟨i, j⟩ | (⟨i, j⟩ | (i | i))
      · exact hu i j
      · change -G.W s i j < -strongLow i; linarith [hl i j]
      · change (if 2 ≤ i.val then G.x s i else 0) < 1 / 1000
        split_ifs with hi
        · exact hq i hi
        · norm_num
      · change (if i.val < 2 then G.x s i else 0) < 45 / 100
        split_ifs with hi
        · exact ha i hi
        · norm_num)
  have hb := strong_box_of_faces G (t := 4000) (fun s hs c ↦ (hall s hs c).le)
  simpa using hb

end
end MindFormal.A705SupportPrograms.Shared
