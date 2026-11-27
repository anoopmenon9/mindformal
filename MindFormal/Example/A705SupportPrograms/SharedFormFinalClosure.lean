import MindFormal.Example.A705SupportPrograms.SharedFormFinal

set_option linter.style.header false
set_option linter.style.longLine false

/-! The final box's faces and closure, and the rehearsed preparation's state at `T₀`: `A`/`B`
activities below `5·10⁻⁴`. -/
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
  (hq0 : ∀ s ∈ Ioo 4000 5000, G.input s 0 = 0 ∧ G.input s 1 = 0)
  (hw : ∀ s ∈ Icc (5000 : ℝ) 14000, G.input s 0 = 1 / 2 ∧ G.input s 1 = 1 / 2)
  (hf0 : ∀ s ∈ Ioo 14000 14010, G.input s 0 = 0 ∧ G.input s 1 = 0)

set_option maxHeartbeats 2000000 in
-- The face cases expand the error and trace products.
include hdata hreads hstart hcell htube hside hin hq0 hw hf0 in
/-- Every face of the final box is strict. -/
theorem final_faces {t : ℝ} (ht : t ∈ Icc (14000 : ℝ) 14010) (R : FinalBox G t) :
    (∀ i j, G.W t i j < finalCap i j) ∧ (∀ i j, finalLow i j < G.W t i j) ∧
    (∀ i : Fin 6, 2 ≤ i.val → G.x t i < 1 / 1000) ∧ (∀ i : Fin 6, i.val < 2 → G.x t i < 381 / 1000) := by
  have RW := weak_box G hdata hreads hstart hcell htube hside hin hq0 hw
  have h14 : (14000 : ℝ) ∈ Icc (5000 : ℝ) 14000 := ⟨by norm_num, le_rfl⟩
  have hWl := weak_late G hdata hreads hstart hcell htube hside hin hq0 hw
  obtain ⟨-, -, hsidex, htr⟩ := final_side G hdata hreads hstart hcell htube hside hin hq0 hw ht R
  have hz := zAct_pos
  have hz' : zAct ≤ 52 / 10 ^ 8 := by norm_num [zAct]
  have hf (s : ℝ) (hs : s ∈ Ioo 14000 t) := final_facts G hdata hreads hstart hcell htube hside hin hq0 hw hf0 ht R hs
  have hx (s : ℝ) (k : Fin 6) : 0 ≤ G.x s k := (G.realPath s).property.1 k
  have hr (s : ℝ) (k : Fin 6) : 0 ≤ G.r s k () := (G.realPath s).property.2 k ()
  have hside0 (s : ℝ) (hs : s ∈ Ioo 14000 t) := hsidex s ⟨by linarith [hs.1], hs.2.le⟩
  have hrall (s : ℝ) (hs : s ∈ Ioo 14000 t) (k : Fin 6) : G.r s k () ≤ 4101 / 10000 := by
    by_cases hk : k.val < 2
    · exact htr s ⟨by linarith [hs.1], hs.2.le⟩ k hk
    · linarith [(hside0 s hs k (by omega)).2]
  have hSs (s : ℝ) (hs : s ∈ Ioo 14000 t) : G.x s 0 + G.x s 1 ≤ 762 / 1000 := by
    linarith [R.act s ⟨hs.1.le, hs.2.le⟩ 0 (by decide), R.act s ⟨hs.1.le, hs.2.le⟩ 1 (by decide)]
  have hH : t ≤ 140183 / 10 := by linarith [ht.2]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · -- upper faces
    by_cases hAB : i.val < 2 ∧ j.val < 2
    · unfold finalCap; rw [ite_eq_left hAB]
      have h := const_up G hdata htube (by norm_num) ht.1 hH i j (285 / 1000) (48 / 100000) (by norm_num)
        (hWl.2.2.2 i j hAB.1 hAB.2)
        (fun s hs hsu ↦ by
          have hE := ((hf s hs).1 i hAB.1).2
          have hrj := hrall s hs j
          have p1 := mul_le_mul_of_nonneg_left hE (hr s j)
          have p2 := mul_le_mul_of_nonneg_right hrj (show (0 : ℝ) ≤ 104 / 10000 by norm_num)
          have p3 := mul_le_mul_of_nonneg_left (show G.r s j () - G.W s i j ≤ 1251 / 10000 by linarith) (hx s i)
          have p4 := mul_le_mul_of_nonneg_right (R.act s ⟨hs.1.le, hs.2.le⟩ i hAB.1) (show (0 : ℝ) ≤ 1251 / 10000 by norm_num)
          nlinarith)
      linarith [ht.2]
    by_cases hC : i = 2 ∧ j.val < 2
    · obtain ⟨rfl, hj⟩ := hC
      unfold finalCap; rw [ite_eq_right (by omega), ite_eq_left ⟨rfl, hj⟩]
      have h := const_up G hdata htube (by norm_num) ht.1 hH 2 j (-(4467 / 10000)) (13 / 10 ^ 5) (by norm_num)
        (weak_C G hdata hreads hstart hcell htube hside hin hq0 hw h14 RW j hj)
        (fun s hs _ ↦ by
          have hE := (hf s hs).2.1
          have hsI : s ∈ Icc 14000 t := ⟨hs.1.le, hs.2.le⟩
          have hWl' := (finalLow_ge 2 j).trans (R.lower s hsI 2 j)
          have hWu : G.W s 2 j ≤ -(4 / 10) := by
            have := R.upper s hsI 2 j; unfold finalCap at this
            rwa [ite_eq_right (by omega), ite_eq_left ⟨rfl, hj⟩] at this
          have hx2 := (hside0 s hs 2 (by decide)).1
          have hrj := hrall s hs j
          have hS0 : 0 ≤ G.x s 0 + G.x s 1 := by linarith [hx s 0, hx s 1]
          have p1 := mul_le_mul_of_nonneg_left hE.2 (hr s j)
          have p2 := mul_le_mul_of_nonneg_right hrj (show 0 ≤ 404 / 100 * (G.x s 0 + G.x s 1) + 1 / 10 ^ 5 by linarith)
          have p3 := mul_le_mul hx2 (show G.r s j () - G.W s 2 j ≤ 44501 / 10000 by linarith) (by linarith [hr s j]) hz.le
          nlinarith [hSs s hs])
      linarith [ht.2]
    have hcap : finalCap i j = 6 / 1000 := by unfold finalCap; rw [ite_eq_right hAB, ite_eq_right hC]
    rw [hcap]
    have hu0 : G.W 14000 i j ≤ 5 / 1000 := by
      have := RW.upper 14000 h14 i j; unfold weakCap at this; rwa [ite_eq_right hAB, ite_eq_right hC] at this
    by_cases hiA : i.val < 2
    · have hj : 2 ≤ j.val := by omega
      have h := const_up G hdata htube (by norm_num) ht.1 hH i j _ (1 / 10 ^ 10) (by norm_num) hu0
        (fun s hs hsu ↦ by
          have hE := ((hf s hs).1 i hiA).2
          have hrj := (hside0 s hs j hj).2
          have p1 := mul_le_mul_of_nonneg_left hE (hr s j)
          have p2 := mul_le_mul_of_nonneg_right hrj (show (0 : ℝ) ≤ 104 / 10000 by norm_num)
          have p3 := mul_nonpos_of_nonneg_of_nonpos (hx s i) (show G.r s j () - G.W s i j ≤ 0 by linarith)
          nlinarith)
      linarith [ht.2]
    have hi2 : 2 ≤ i.val := by omega
    by_cases h3 : 3 ≤ i.val
    · have h := const_up G hdata htube (by norm_num) ht.1 hH i j _ (2 / 10 ^ 7) (by norm_num) hu0
        (fun s hs _ ↦ by
          have hE := (hf s hs).2.2.1 i h3
          have hsI : s ∈ Icc 14000 t := ⟨hs.1.le, hs.2.le⟩
          have hWl' : -(6 / 1000) ≤ G.W s i j := by
            have := R.lower s hsI i j; unfold finalLow at this; rwa [ite_eq_right (by omega), ite_eq_left h3] at this
          have hxi := (hside0 s hs i hi2).1
          have hrj := hrall s hs j
          have hS0 : 0 ≤ G.x s 0 + G.x s 1 := by linarith [hx s 0, hx s 1]
          have p1 := mul_le_mul_of_nonneg_left (le_abs_self (actualError G i s)) (hr s j)
          have p2 := mul_le_mul_of_nonneg_left hE (hr s j)
          have p3 := mul_le_mul_of_nonneg_right hrj (show 0 ≤ 6 / 1000 * (G.x s 0 + G.x s 1) + 1 / 10 ^ 7 by linarith)
          have p4 := mul_le_mul_of_nonneg_left (show G.r s j () - G.W s i j ≤ 4161 / 10000 by linarith) (hx s i)
          have p5 := mul_le_mul_of_nonneg_right hxi (show (0 : ℝ) ≤ 4161 / 10000 by norm_num)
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
          have p2 := mul_le_mul_of_nonneg_right hrj (show 0 ≤ 404 / 100 * (G.x s 0 + G.x s 1) + 1 / 10 ^ 5 by linarith)
          have p3 := mul_nonpos_of_nonneg_of_nonpos (hx s 2) (show G.r s j () - G.W s 2 j ≤ 0 by linarith)
          have p4 := mul_le_mul_of_nonneg_left (hSs s hs) hz.le
          nlinarith)
      linarith [ht.2]
  · -- lower faces
    by_cases hAB : i.val < 2 ∧ j.val < 2
    · unfold finalLow; rw [ite_eq_left hAB]
      have h := const_lo G hdata htube (by norm_num) ht.1 hH i j (-(1 / 10000)) (1 / 10 ^ 5) (by norm_num)
        (weak_block G hdata hreads hstart hcell htube hside hin hq0 hw h14 RW i j hAB.1 hAB.2).1
        (fun s hs hsu ↦ by
          have hE := ((hf s hs).1 i hAB.1).1
          have hrj := hrall s hs j
          have hS0 : 0 ≤ G.x s 0 + G.x s 1 := by linarith [hx s 0, hx s 1]
          have p1 := mul_le_mul_of_nonneg_left hE (hr s j)
          have p2 := mul_le_mul_of_nonneg_right hrj (show 0 ≤ 291 / 1000 * (G.x s 0 + G.x s 1) + 1 / 10 ^ 7 by linarith)
          have p4 := mul_nonneg (hx s i) (show 0 ≤ G.r s j () - G.W s i j by linarith [hr s j])
          nlinarith [hSs s hs])
      linarith [ht.2]
    by_cases h3 : 3 ≤ i.val
    · have hlow : finalLow i j = -(6 / 1000) := by unfold finalLow; rw [ite_eq_right hAB, ite_eq_left h3]
      rw [hlow]
      have hu0 : -(5 / 1000) ≤ G.W 14000 i j := by
        have := RW.lower 14000 h14 i j; unfold weakLow at this; rwa [ite_eq_right hAB, ite_eq_left h3] at this
      have h := const_lo G hdata htube (by norm_num) ht.1 hH i j _ (2 / 10 ^ 7) (by norm_num) hu0
        (fun s hs hsu ↦ by
          have hE := (hf s hs).2.2.1 i h3
          have hrj := hrall s hs j
          have hS0 : 0 ≤ G.x s 0 + G.x s 1 := by linarith [hx s 0, hx s 1]
          have p1 := mul_le_mul_of_nonneg_left (neg_abs_le (actualError G i s)) (hr s j)
          have p2 := mul_le_mul_of_nonneg_left hE (hr s j)
          have p3 := mul_le_mul_of_nonneg_right hrj (show 0 ≤ 6 / 1000 * (G.x s 0 + G.x s 1) + 1 / 10 ^ 7 by linarith)
          have p4 := mul_nonneg (hx s i) (show 0 ≤ G.r s j () - G.W s i j by linarith [hr s j])
          nlinarith [hSs s hs])
      linarith [ht.2]
    · have hlow : finalLow i j = -(404 / 100) := by unfold finalLow; rw [ite_eq_right hAB, ite_eq_right h3]
      rw [hlow]
      have hu0 : -(403 / 100) ≤ G.W 14000 i j := by
        have := RW.lower 14000 h14 i j; unfold weakLow at this; rwa [ite_eq_right hAB, ite_eq_right h3] at this
      have h := const_lo G hdata htube (by norm_num) ht.1 hH i j _ (1 / 10 ^ 10) (by norm_num) hu0
        (fun s hs hsu ↦ by
          have p4 := mul_nonneg (hx s i) (show 0 ≤ G.r s j () - G.W s i j by linarith [hr s j])
          by_cases hiA : i.val < 2
          · have hj : 2 ≤ j.val := by omega
            have hE := ((hf s hs).1 i hiA).1
            have hrj := (hside0 s hs j hj).2
            have p1 := mul_le_mul_of_nonneg_left hE (hr s j)
            have p2 := mul_le_mul_of_nonneg_right hrj (show (0 : ℝ) ≤ 291 / 1000 * (G.x s 0 + G.x s 1) + 1 / 10 ^ 7 by
              linarith [hx s 0, hx s 1])
            have p3 := mul_le_mul_of_nonneg_left (hSs s hs) hz.le
            nlinarith [hr s j]
          · have hi : i = 2 := Fin.ext (by omega)
            subst hi
            have hE := (hf s hs).2.1.1
            have hrj := hrall s hs j
            have p1 := mul_le_mul_of_nonneg_left hE (hr s j)
            have p2 := mul_le_mul_of_nonneg_right hrj (show (0 : ℝ) ≤ 1 / 10 ^ 7 by norm_num)
            nlinarith)
      linarith [ht.2]
  · exact lt_of_le_of_lt (hsidex t ⟨by linarith [ht.1], le_rfl⟩ i hi).1 (by linarith)
  · have hν : G.data.activity.ν = 100 := (physical_constants G hdata).1
    have hxdef (s : ℝ) : mindActivity (G.state s) i = G.x s i := rfl
    have hx14 := RW.act 14000 h14 i hi
    have hb := restarted_level G i (h := 9 / 100) (c := 14000) (δ := 2 / 10 ^ 4) (by norm_num) ht.1
      (fun r hr ↦ late_noise G hcell le_rfl ⟨hr.1, by linarith [hr.2, ht.2]⟩ i)
      (fun r hr ↦ ((hf r hr).2.2.2 i hi).1)
    rw [hν, hxdef, hxdef] at hb
    have hE1 : Real.exp (-100 * (t - 14000)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
    have hE0 := Real.exp_pos (-100 * (t - 14000))
    nlinarith [mul_le_mul_of_nonneg_left hx14 hE0.le]

abbrev FinalFace := (Fin 6 × Fin 6) ⊕ (Fin 6 × Fin 6) ⊕ Fin 6 ⊕ Fin 6

def finalFaceValue (G : PhysicalGlobalData 6 2 Unit Unit) (s : ℝ≥0) : FinalFace → ℝ
  | .inl (i, j) => G.W (14000 + s) i j
  | .inr (.inl (i, j)) => -G.W (14000 + s) i j
  | .inr (.inr (.inl i)) => if 2 ≤ i.val then G.x (14000 + s) i else 0
  | .inr (.inr (.inr i)) => if i.val < 2 then G.x (14000 + s) i else 0

def finalFaceCap : FinalFace → ℝ
  | .inl (i, j) => finalCap i j
  | .inr (.inl (i, j)) => -finalLow i j
  | .inr (.inr (.inl _)) => 1 / 1000
  | .inr (.inr (.inr _)) => 381 / 1000

theorem final_box_of_faces {t : ℝ≥0}
    (h : ∀ s ≤ t, ∀ c, finalFaceValue G s c ≤ finalFaceCap c) : FinalBox G (14000 + t) := by
  have hs (r : ℝ) (hr : r ∈ Icc 14000 (14000 + (t : ℝ))) : (r - 14000).toNNReal ≤ t :=
    Real.toNNReal_le_iff_le_coe.mpr (by linarith [hr.2])
  have hc (r : ℝ) (hr : r ∈ Icc 14000 (14000 + (t : ℝ))) : 14000 + (((r - 14000).toNNReal : ℝ≥0) : ℝ) = r := by
    rw [Real.coe_toNNReal _ (by linarith [hr.1])]; ring
  refine ⟨fun r hr i j ↦ ?_, fun r hr i j ↦ ?_, fun r hr i hi ↦ ?_, fun r hr i hi ↦ ?_⟩
  · have hh := h _ (hs r hr) (.inr (.inl (i, j)))
    simp only [finalFaceValue, finalFaceCap, hc r hr] at hh
    linarith
  · have hh := h _ (hs r hr) (.inl (i, j))
    simp only [finalFaceValue, finalFaceCap, hc r hr] at hh
    exact hh
  · have hh := h _ (hs r hr) (.inr (.inr (.inl i)))
    simp only [finalFaceValue, finalFaceCap, hc r hr, hi, ite_true] at hh
    exact hh
  · have hh := h _ (hs r hr) (.inr (.inr (.inr i)))
    simp only [finalFaceValue, finalFaceCap, hc r hr, hi, ite_true] at hh
    exact hh

include hdata hreads hstart hcell htube hside hin hq0 hw hf0 in
/-- The final box holds through `T₀`. -/
theorem final_box : FinalBox G 14010 := by
  let T : ℝ≥0 := 10
  have hcont (c : FinalFace) : Continuous (fun s : ℝ≥0 ↦ finalFaceValue G s c) := by
    rcases c with ⟨i, j⟩ | (⟨i, j⟩ | (i | i))
    · unfold finalFaceValue PhysicalGlobalData.W mindRelation; fun_prop
    · unfold finalFaceValue PhysicalGlobalData.W mindRelation; fun_prop
    · by_cases hi : 2 ≤ i.val
      · simp only [finalFaceValue, hi, ite_true]; unfold PhysicalGlobalData.x mindActivity; fun_prop
      · simp only [finalFaceValue, hi, ite_false]; fun_prop
    · by_cases hi : i.val < 2
      · simp only [finalFaceValue, hi, ite_true]; unfold PhysicalGlobalData.x mindActivity; fun_prop
      · simp only [finalFaceValue, hi, ite_false]; fun_prop
  have RW := weak_box G hdata hreads hstart hcell htube hside hin hq0 hw
  have h14 : (14000 : ℝ) ∈ Icc (5000 : ℝ) 14000 := ⟨by norm_num, le_rfl⟩
  have hWl := weak_late G hdata hreads hstart hcell htube hside hin hq0 hw
  have h0 (c : FinalFace) : finalFaceValue G 0 c ≤ finalFaceCap c := by
    rcases c with ⟨i, j⟩ | (⟨i, j⟩ | (i | i))
    · simp only [finalFaceValue, finalFaceCap, NNReal.coe_zero, add_zero]
      by_cases hAB : i.val < 2 ∧ j.val < 2
      · unfold finalCap; rw [ite_eq_left hAB]; linarith [hWl.2.2.2 i j hAB.1 hAB.2]
      by_cases hC : i = 2 ∧ j.val < 2
      · obtain ⟨rfl, hj⟩ := hC
        unfold finalCap; rw [ite_eq_right (by omega), ite_eq_left ⟨rfl, hj⟩]
        linarith [weak_C G hdata hreads hstart hcell htube hside hin hq0 hw h14 RW j hj]
      have := RW.upper 14000 h14 i j; unfold weakCap at this; rw [ite_eq_right hAB, ite_eq_right hC] at this
      unfold finalCap; rw [ite_eq_right hAB, ite_eq_right hC]; linarith
    · simp only [finalFaceValue, finalFaceCap, NNReal.coe_zero, add_zero]
      by_cases hAB : i.val < 2 ∧ j.val < 2
      · unfold finalLow; rw [ite_eq_left hAB]
        linarith [(weak_block G hdata hreads hstart hcell htube hside hin hq0 hw h14 RW i j hAB.1 hAB.2).1]
      have := RW.lower 14000 h14 i j; unfold weakLow at this; rw [ite_eq_right hAB] at this
      unfold finalLow; rw [ite_eq_right hAB]
      split_ifs at this ⊢ <;> linarith
    · simp only [finalFaceValue, finalFaceCap, NNReal.coe_zero, add_zero]
      split_ifs with hi
      · exact RW.quiet 14000 h14 i hi
      · norm_num
    · simp only [finalFaceValue, finalFaceCap, NNReal.coe_zero, add_zero]
      split_ifs with hi
      · linarith [RW.act 14000 h14 i hi]
      · norm_num
  have hall := continuous_prefix_barrier (T := T) (fun s c ↦ finalFaceValue G s c) finalFaceCap hcont h0
    (fun t ht hprefix s hs c ↦ by
      have R := final_box_of_faces G (t := s) (fun q hq c ↦ hprefix q (hq.trans hs) c)
      have hse : (14000 : ℝ) + s ∈ Icc (14000 : ℝ) 14010 := ⟨by linarith [s.coe_nonneg], by
        have : (s : ℝ) ≤ T := by exact_mod_cast hs.trans ht
        change (s : ℝ) ≤ (10 : ℝ≥0) at this
        norm_num at this
        linarith⟩
      obtain ⟨hu, hl, hq, ha⟩ := final_faces G hdata hreads hstart hcell htube hside hin hq0 hw hf0 hse R
      rcases c with ⟨i, j⟩ | (⟨i, j⟩ | (i | i))
      · exact hu i j
      · change -G.W (14000 + s) i j < -finalLow i j; linarith [hl i j]
      · change (if 2 ≤ i.val then G.x (14000 + s) i else 0) < 1 / 1000
        split_ifs with hi
        · exact hq i hi
        · norm_num
      · change (if i.val < 2 then G.x (14000 + s) i else 0) < 381 / 1000
        split_ifs with hi
        · exact ha i hi
        · norm_num)
  have hb := final_box_of_faces G (t := T) (fun s hs c ↦ (hall s hs c).le)
  have hT : (14000 : ℝ) + (T : ℝ) = 14010 := by norm_num [T]
  rw [hT] at hb
  exact hb

include hdata hreads hstart hcell htube hside hin hq0 hw hf0 in
/-- The rehearsed preparation at `T₀`: `A`/`B` activities below `5·10⁻⁴`. -/
theorem final_end (i : Fin 6) (hi : i.val < 2) : G.x 14010 i ≤ 5 / 10 ^ 4 := by
  have R := final_box G hdata hreads hstart hcell htube hside hin hq0 hw hf0
  have ht : (14010 : ℝ) ∈ Icc (14000 : ℝ) 14010 := ⟨by norm_num, le_rfl⟩
  have hf (s : ℝ) (hs : s ∈ Ioo 14000 14010) := final_facts G hdata hreads hstart hcell htube hside hin hq0 hw hf0 ht R hs
  have hν : G.data.activity.ν = 100 := (physical_constants G hdata).1
  have he10 := exp_neg_ten
  have hxdef (s : ℝ) (k : Fin 6) : mindActivity (G.state s) k = G.x s k := rfl
  have hx (s : ℝ) (k : Fin 6) : 0 ≤ G.x s k := (G.realPath s).property.1 k
  -- after a tenth of a second both activities are below `.0905`
  have hearly (s : ℝ) (hs : s ∈ Icc (140001 / 10 : ℝ) 14010) (k : Fin 6) (hk : k.val < 2) : G.x s k ≤ 905 / 10000 := by
    have hb := restarted_level G k (h := 9 / 100) (c := 14000) (δ := 2 / 10 ^ 4) (by norm_num) (by linarith [hs.1])
      (fun r hr ↦ late_noise G hcell le_rfl ⟨hr.1, by linarith [hr.2, hs.2]⟩ k)
      (fun r hr ↦ ((hf r ⟨hr.1, hr.2.trans_le hs.2⟩).2.2.2 k hk).1)
    rw [hν, hxdef, hxdef] at hb
    have hE : Real.exp (-100 * (s - 14000)) ≤ Real.exp (-10) := Real.exp_le_exp.mpr (by linarith [hs.1])
    have hx14 := R.act 14000 ⟨le_rfl, by norm_num⟩ k hk
    have hE0 := Real.exp_pos (-100 * (s - 14000))
    nlinarith [mul_le_mul (hE.trans he10) hx14 (hx 14000 k) (by norm_num), hx 14000 k]
  have hb := restarted_level G i (h := 0) (c := 140001 / 10) (t := 14010) (δ := 2 / 10 ^ 4) (by norm_num) (by norm_num)
    (fun r hr ↦ late_noise G hcell (by norm_num) ⟨hr.1, by linarith [hr.2]⟩ i)
    (fun r hr ↦ by
      have hr' : r ∈ Ioo 14000 14010 := ⟨by linarith [hr.1], hr.2⟩
      have hS : G.x r 0 + G.x r 1 ≤ 3 / 10 := by
        linarith [hearly r ⟨hr.1.le, hr.2.le⟩ 0 (by decide), hearly r ⟨hr.1.le, hr.2.le⟩ 1 (by decide)]
      exact (((hf r hr').2.2.2 i hi).2 hS).le)
  rw [hν, hxdef, hxdef] at hb
  have hE : Real.exp (-100 * (14010 - 140001 / 10)) ≤ Real.exp (-10) := Real.exp_le_exp.mpr (by norm_num)
  have hx1 := hearly (140001 / 10) ⟨le_rfl, by norm_num⟩ i hi
  nlinarith [mul_le_mul (hE.trans he10) hx1 (hx (140001 / 10) i) (by norm_num), Real.exp_pos (-100 * (14010 - 140001 / 10))]

end
end MindFormal.A705SupportPrograms.Shared
