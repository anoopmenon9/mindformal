import MindFormal.Example.A705SupportPrograms.SharedFormQuietClosure

set_option linter.style.header false
set_option linter.style.longLine false

/-! The `C` row's `A`/`B` entries, quantitatively: at most `-1.3479` at the end of the strong
pairing and at most `-1.3468` through the quiet phase. -/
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

include hdata hreads hstart hcell htube hside hin in
/-- The `C` row's `A`/`B` entries at the end of the strong pairing. -/
theorem strong_C_end (j : Fin 6) (hj : j.val < 2) : G.W 4000 2 j ≤ -(13479 / 10000) := by
  have R := strong_box G hdata hreads hstart hcell htube hside hin
  have ht : (4000 : ℝ) ∈ Icc (0 : ℝ) 4000 := ⟨by norm_num, le_rfl⟩
  obtain ⟨-, -, hsidex, -, -⟩ := strong_facts G hdata hreads hstart hcell htube hside hin ht R
  have hz' : zAct ≤ 1 / 10 ^ 6 := by norm_num [zAct]
  have hH (s : ℝ) (hs : s ∈ Icc 0 (4000 : ℝ)) : s ∈ Icc (0 : ℝ) (140183 / 10) := ⟨hs.1, hs.2.trans (by norm_num)⟩
  have hW0 : G.W 0 2 j = A617PaperConsumers.Formation.initialRelation 2 j := start_relation G hstart 2 j
  have h := A617PaperConsumers.coordinate_upper_face G (.inl (2, j)) rfl (a := 0) (t := 4000) le_rfl (by norm_num)
    (u := A617PaperConsumers.Formation.initialRelation 2 j) (by change G.W 0 2 j ≤ _; rw [hW0])
    (fun s hs ↦ relation_noise G htube (hH s hs) 2 j) (fun _ ↦ 163 / 10 ^ 6)
    intervalIntegrable_const (fun _ _ ↦ by norm_num) (fun s hs _ ↦ by
      rw [form_drift G hdata]
      have herr := strong_errors G hdata hreads hstart hcell htube hside hin ht R hs 2
      have he := (herr.2.1 rfl).2
      have he0 := (herr.2.1 rfl).1
      have hrj := strong_traces G hstart R hs j hj
      have hr : 0 ≤ G.r s j () := (G.realPath s).property.2 j ()
      have hxC := (hsidex s hs 2 (by decide)).1
      have hx : 0 ≤ G.x s 2 := (G.realPath s).property.1 2
      have hWl : -(401 / 100 : ℝ) ≤ G.W s 2 j := (strongLow_ge 2).trans (R.lower s hs 2 j)
      nlinarith [mul_le_mul_of_nonneg_right hrj (show (0 : ℝ) ≤ 361 / 100 by norm_num),
        mul_nonneg hr (show (0 : ℝ) ≤ actualError G 2 s + 1 / 10 ^ 7 by linarith),
        mul_le_mul_of_nonneg_left (show G.r s j () - G.W s 2 j ≤ 45 / 100 + 401 / 100 by linarith) hx])
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h
  change G.W 4000 2 j ≤ _ at h
  have hinit : (A617PaperConsumers.Formation.initialRelation 2 j : ℝ) ≤ -2 := by
    rcases fin_lt_two hj with rfl | rfl <;> norm_num [A617PaperConsumers.Formation.initialRelation]
  norm_num at h
  linarith

set_option maxHeartbeats 1000000 in
-- The drift bound expands the error and trace products.
include hdata hreads hstart hcell htube hside hin he hq0 in
/-- The `C` row's `A`/`B` entries through the quiet phase. -/
theorem quiet_C {t : ℝ} (ht : t ∈ Icc (4000 : ℝ) e) (R : QuietBox G t) (j : Fin 6) (hj : j.val < 2) :
    G.W t 2 j ≤ -(13468 / 10000) := by
  have ht' : t ∈ Icc (4000 : ℝ) 14010 := ⟨ht.1, ht.2.trans he⟩
  obtain ⟨-, -, hsidex⟩ := quiet_side G hdata hreads hstart hcell htube hside hin ht' R
  have hz := zAct_pos
  have hz' : zAct ≤ 52 / 10 ^ 8 := by norm_num [zAct]
  have hcap : quietCap 2 j = -(1 / 2) := by
    unfold quietCap; rw [ite_eq_right (by omega), ite_eq_left ⟨rfl, hj⟩]
  have h := quiet_up G hdata htube ht' R 2 j (-(13479 / 10000)) (3623 / 10 ^ 7) (3 / 10 ^ 8) (by norm_num) (by norm_num)
    (strong_C_end G hdata hreads hstart hcell htube hside hin j hj)
    (fun s hs _ ↦ by
      have hE := (quiet_facts G hdata hreads hstart hcell htube hside hin he hq0 ht R hs).2.1
      have hsI : s ∈ Icc 4000 t := ⟨hs.1.le, hs.2.le⟩
      have hWl := (quietLow_ge 2 j).trans (R.lower s hsI 2 j)
      have hWu : G.W s 2 j ≤ -(1 / 2) := by have := R.upper s hsI 2 j; rwa [hcap] at this
      have hx2 := (hsidex s ⟨by linarith [hs.1], hs.2.le⟩ 2 (by decide)).1
      have hr0 : 0 ≤ G.r s j () := (G.realPath s).property.2 j ()
      have hsH : s ∈ Icc (0 : ℝ) (140183 / 10) := ⟨by linarith [hs.1], by linarith [hs.2, ht'.2]⟩
      have hrj : G.r s j () ≤ 901 / 1000 := by
        have := (form_caps G hdata hstart hcell hsH j).2; norm_num [zAct] at this ⊢; linarith
      have hx0 : 0 ≤ G.x s 0 := (G.realPath s).property.1 0
      have hx1 : 0 ≤ G.x s 1 := (G.realPath s).property.1 1
      have p1 := mul_le_mul_of_nonneg_left hE.2 hr0
      have p2 := mul_le_mul_of_nonneg_right hrj (show 0 ≤ 402 / 100 * (G.x s 0 + G.x s 1) + 1 / 10 ^ 5 by linarith)
      have p3 := mul_le_mul hx2 (show G.r s j () - G.W s 2 j ≤ 4921 / 1000 by linarith) (by linarith) hz.le
      nlinarith)
  linarith [ht'.2]

end
end MindFormal.A705SupportPrograms.Shared
