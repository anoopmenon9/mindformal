import MindFormal.Run.A910SearchReturns.ScanCross
set_option linter.style.header false
set_option linter.style.longLine false

/-! The cross-block bootstrap closed: up to T₁ every cross-block link stays
within 11/10⁹, and every quiet content's activity within 3/10⁸ and trace
within 5/10⁸. -/

namespace MindFormal.A910SearchReturns
noncomputable section
open Set MeasureTheory MindFormal.CompanionNoisePilot
open scoped NNReal

variable {G : PhysicalGlobalData 4 1 Unit Unit} {n K : ℕ} {b T₁ : ℝ}
variable (S : ScanSetup G n K) (hn : ScanNoise G b) (hb : b ≤ 1 / 10 ^ 8)
  (hT : T₁ ∈ Icc (440 : ℝ) 780)
  (hd : ∀ s ∈ Icc (440 : ℝ) T₁, G.input s = dOnly)
include S hn hb hT hd

/-- Quiet contents are below 3/10⁸ in activity and 5/10⁸ in trace on [0,t]. -/
theorem ScanSetup.quiet_facts {t : ℝ} (hI : InterSmall G t (4 / 10 ^ 7)) (htT : t ≤ T₁) :
    ∀ w ∈ Icc (0 : ℝ) t, ∀ i, quietAt w i →
      mindActivity (G.state w) i ≤ 3 / 10 ^ 8 ∧ mindTrace (G.state w) i () ≤ 5 / 10 ^ 8 := by
  have hb0 := scan_b_nonneg hn
  intro w hw i hqi
  have hc : Continuous (fun s ↦ mindActivity (G.state s) i) :=
    (continuous_apply _).comp G.state.continuous
  by_cases h240 : w < 240
  · have hqi' : blk2 i = true := by unfold quietAt at hqi; simpa [h240] using hqi
    have hx := S.quiet_window hn hb hT hd hI le_rfl hw.2 htT (t' := w) true (m₀ := 0) (by norm_num)
      (fun v hv j hj ↦ by unfold quietAt; simp [show v < 240 by linarith [hv.2], hj])
      (fun j _ ↦ (scan_M_zero (G := G) j).le)
    refine ⟨(hx w ⟨hw.1, le_rfl⟩ i hqi').trans (by linarith), ?_⟩
    rw [S.trace i hw.1]
    have := expConv_bounds (ν := 1) (x₀ := 0) (M := 2 * b) one_pos hw.1 le_rfl
      (hc.intervalIntegrable _ _) (fun v _ ↦ (G.realPath v).property.1 i)
      (fun v hv ↦ by have := hx v hv i hqi'; linarith)
    exact this.2.trans (max_le (by norm_num) (by linarith))
  · have hqi' : blk2 i = false := by unfold quietAt at hqi; simpa [h240] using hqi
    have h240' : (240 : ℝ) ≤ w := le_of_not_gt h240
    have hx := S.quiet_window hn hb hT hd hI (s₀ := 240) (by norm_num) hw.2 htT (t' := w) false
      (m₀ := 1 / 10 ^ 12) le_rfl
      (fun v hv j hj ↦ by unfold quietAt; simp [show ¬ v < 240 by linarith [hv.1], hj])
      (fun j _ ↦ S.blank_240 hn hb j)
    refine ⟨(hx w ⟨h240', le_rfl⟩ i hqi').trans (by linarith), ?_⟩
    rw [S.trace i hw.1]
    have := expConv_restart_max (x₀ := 0) (a := 240) (t := w) (U := 1 / 10 ^ 12 + 2 * b)
      (by norm_num) h240' (hc.intervalIntegrable _ _) (fun v _ ↦ (G.realPath v).property.1 i)
      (fun v hv ↦ hx v ⟨hv.1.le, hv.2.le⟩ i hqi')
    have h240t : expConv 1 0 (fun s ↦ mindActivity (G.state s) i) 240 ≤ 5 / 10 ^ 8 := by
      rw [← S.trace i (by norm_num)]; exact S.blank_trace_240 hn hb i
    exact this.trans (max_le h240t (by linarith))

/-- A cross-block writer is at most 1/10¹² in size on [0,t]. -/
theorem ScanSetup.inter_drift {t : ℝ} (hI : InterSmall G t (4 / 10 ^ 7)) (htT : t ≤ T₁)
    {w : ℝ} (hw : w ∈ Icc (0 : ℝ) t) {i j : Fin 4} (hij : blk2 j ≠ blk2 i) :
    |assembledDrift G.data (G.input w) (G.pulse w) (G.state w) (.inl (i, j))| ≤ 1 / 10 ^ 12 := by
  have hw' : w ∈ Icc (0 : ℝ) 780 := ⟨hw.1, by linarith [hw.2, hT.2]⟩
  obtain ⟨hWin, hx, hr⟩ := S.box_at hn hb hw'
  have hq := S.quiet_facts hn hb hT hd hI htT
  have hWij := abs_le.mp (hI w hw i j hij)
  rw [S.drift_eq hn hb i j hw', abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 1000000)]
  have hsame (a c : Fin 4) (hac : blk2 c = blk2 a) (ha : quietAt w a) : quietAt w c := by
    unfold quietAt at *; rw [hac]; exact ha
  have hcase : quietAt w i ∨ quietAt w j := by
    unfold quietAt
    by_cases h : w < 240
    · simp only [h, ite_true]
      cases hi : blk2 i <;> cases hj : blk2 j <;> simp_all
    · simp only [h, ite_false]
      cases hi : blk2 i <;> cases hj : blk2 j <;> simp_all
  rcases hcase with hqi | hqj
  · have hu : G.input w i = 0 := S.quiet_input hT.2 hd ⟨hw.1, hw.2.trans htT⟩ hqi
    have hxi := (hq w hw i hqi).1
    have hp := abs_le.mp (quiet_pred_le (X := 3 / 10 ^ 8) (fun c hc ↦ hI w hw i c hc) (hWin i) hx
      (fun c hc ↦ (hq w hw c (hsame i c hc hqi)).1))
    rw [hu, zero_sub]
    have e1 : |1 / 2 * mindTrace (G.state w) j () * -scanPred (G.state w) i| ≤
        1 / 2 * (4 * (4 / 10 ^ 7 + 1 / 1000 * (3 / 10 ^ 8))) := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_nonneg (hr j).1]
      have : |scanPred (G.state w) i| ≤ 4 * (4 / 10 ^ 7 + 1 / 1000 * (3 / 10 ^ 8)) := abs_le.mpr hp
      have := mul_le_mul (hr j).2 this (abs_nonneg _) (by norm_num)
      nlinarith
    have e2 : |1 / 2 * mindActivity (G.state w) i * (mindTrace (G.state w) j () -
        mindRelation (G.state w) i j)| ≤ 1 / 2 * (3 / 10 ^ 8 * (1 + 4 / 10 ^ 7)) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg (hx i).1]
      have h2 : |mindTrace (G.state w) j () - mindRelation (G.state w) i j| ≤ 1 + 4 / 10 ^ 7 := by
        rw [abs_le]; constructor <;> linarith [(hr j).1, (hr j).2]
      have := mul_le_mul hxi h2 (abs_nonneg _) (by norm_num)
      nlinarith
    have := abs_add_le (1 / 2 * mindTrace (G.state w) j () * -scanPred (G.state w) i)
      (1 / 2 * mindActivity (G.state w) i * (mindTrace (G.state w) j () - mindRelation (G.state w) i j))
    nlinarith
  · have hrj := (hq w hw j hqj).2
    have hp := abs_le.mp (scanPred_abs_le (hWin i) (fun c ↦ (hx c).1))
    have ht := S.tot_le hn hb hw'
    have hu := S.input_bounds w hw' i
    have e1 : |1 / 2 * mindTrace (G.state w) j () * (G.input w i - scanPred (G.state w) i)| ≤
        1 / 2 * (5 / 10 ^ 8 * (1 + 4 / 1000)) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg (hr j).1]
      have h2 : |G.input w i - scanPred (G.state w) i| ≤ 1 + 4 / 1000 := by
        rw [abs_le]; constructor <;> nlinarith
      have := mul_le_mul hrj h2 (abs_nonneg _) (by norm_num)
      nlinarith
    have e2 : |1 / 2 * mindActivity (G.state w) i * (mindTrace (G.state w) j () -
        mindRelation (G.state w) i j)| ≤ 1 / 2 * (5 / 10 ^ 8 + 4 / 10 ^ 7) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg (hx i).1]
      have h2 : |mindTrace (G.state w) j () - mindRelation (G.state w) i j| ≤ 5 / 10 ^ 8 + 4 / 10 ^ 7 := by
        rw [abs_le]; constructor <;> linarith [(hr j).1]
      have := mul_le_mul (hx i).2.le h2 (abs_nonneg _) (by norm_num)
      nlinarith
    have := abs_add_le (1 / 2 * mindTrace (G.state w) j () * (G.input w i - scanPred (G.state w) i))
      (1 / 2 * mindActivity (G.state w) i * (mindTrace (G.state w) j () - mindRelation (G.state w) i j))
    nlinarith

/-- The cross-block link at t from the bootstrap hypothesis on [0,t]. -/
theorem ScanSetup.inter_at {t : ℝ} (hI : InterSmall G t (4 / 10 ^ 7)) (ht : t ∈ Icc (0 : ℝ) T₁)
    {i j : Fin 4} (hij : blk2 j ≠ blk2 i) : |mindRelation (G.state t) i j| ≤ 11 / 10 ^ 9 := by
  have ht780 : t ≤ 780 := by linarith [ht.2, hT.2]
  rw [S.link i j ht.1]
  have hdrift : ∀ s ∈ Set.uIoc (0 : ℝ) t, ‖assembledDrift G.data (G.input s) (G.pulse s)
      (G.state s) (.inl (i, j))‖ ≤ 1 / 10 ^ 12 := by
    intro s hs
    rw [uIoc_of_le ht.1] at hs
    rw [Real.norm_eq_abs]
    exact S.inter_drift hn hb hT hd hI ht.2 ⟨hs.1.le, hs.2⟩ hij
  have hI' := intervalIntegral.norm_integral_le_of_norm_le_const hdrift
  rw [sub_zero, abs_of_nonneg ht.1, Real.norm_eq_abs] at hI'
  have hξ := abs_le.mp (hn t ⟨ht.1, ht780⟩ (.inl (i, j)))
  have hI'' := abs_le.mp hI'
  rw [abs_le]
  constructor <;> nlinarith

/-- The cross-block bootstrap: every cross-block link within 11/10⁹ on [0,T₁]. -/
theorem ScanSetup.inter_small : InterSmall G T₁ (11 / 10 ^ 9) := by
  classical
  let f : ℝ → ℝ := fun t ↦ ∑ i, ∑ j, if blk2 j ≠ blk2 i then |mindRelation (G.state t) i j| else 0
  have hf : Continuous f := by
    have hc (i j : Fin 4) : Continuous (fun t ↦ mindRelation (G.state t) i j) :=
      (continuous_apply _).comp G.state.continuous
    exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      continuous_if_const _ (fun _ ↦ (hc i j).abs) (fun _ ↦ continuous_const)
  have hcomp (t : ℝ) (i j : Fin 4) (hij : blk2 j ≠ blk2 i) : |mindRelation (G.state t) i j| ≤ f t := by
    have hnn (i' j' : Fin 4) : 0 ≤ if blk2 j' ≠ blk2 i' then |mindRelation (G.state t) i' j'| else 0 := by
      split_ifs <;> simp
    have h1 : (if blk2 j ≠ blk2 i then |mindRelation (G.state t) i j| else 0) ≤
        ∑ j', if blk2 j' ≠ blk2 i then |mindRelation (G.state t) i j'| else 0 :=
      Finset.single_le_sum (f := fun j' ↦ if blk2 j' ≠ blk2 i then |mindRelation (G.state t) i j'| else 0)
        (fun j' _ ↦ hnn i j') (Finset.mem_univ j)
    have h2 : (∑ j', if blk2 j' ≠ blk2 i then |mindRelation (G.state t) i j'| else 0) ≤ f t :=
      Finset.single_le_sum (f := fun i' ↦ ∑ j', if blk2 j' ≠ blk2 i' then |mindRelation (G.state t) i' j'|
        else 0) (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hnn i' j') (Finset.mem_univ i)
    simp only [ne_eq, hij, not_false_eq_true, ite_true] at h1
    linarith
  have h0 : f 0 < 4 / 10 ^ 7 := by
    have : f 0 = 0 := by
      apply Finset.sum_eq_zero; intro i _
      apply Finset.sum_eq_zero; intro j _
      split_ifs
      · rw [S.start]; simp [mindRelation]
      · rfl
    rw [this]; norm_num
  have hboot := strict_bootstrap (H := T₁) f hf.continuousOn h0 (fun t ht hprev ↦ by
    have hI : InterSmall G t (4 / 10 ^ 7) := fun s hs i j hij ↦
      (hcomp s i j hij).trans (hprev s hs)
    have hk (i j : Fin 4) : (if blk2 j ≠ blk2 i then |mindRelation (G.state t) i j| else 0) ≤
        11 / 10 ^ 9 := by
      split_ifs with hij
      · exact S.inter_at hn hb hT hd hI ht hij
      · norm_num
    calc f t ≤ ∑ _i : Fin 4, ∑ _j : Fin 4, (11 / 10 ^ 9 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hk i j
      _ < 4 / 10 ^ 7 := by norm_num)
  intro t ht i j hij
  have hI : InterSmall G t (4 / 10 ^ 7) := fun s hs i' j' hij' ↦
    (hcomp s i' j' hij').trans (hboot s ⟨hs.1, hs.2.trans ht.2⟩).le
  exact S.inter_at hn hb hT hd hI ht hij

end
end MindFormal.A910SearchReturns
