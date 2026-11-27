import MindFormal.Example.A705SupportPrograms.SharedFormLateNoise

set_option linter.style.header false
set_option linter.style.longLine false

/-! 06.14's naive preparation: with every input zero before `T₀ = 14010` every activity stays
below `4·10⁻⁷` and every relation within `.001` of its start through `T₀`. -/
namespace MindFormal.A705SupportPrograms.Shared
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

structure NaiveBox (G : PhysicalGlobalData 6 2 Unit Unit) (t : ℝ) : Prop where
  rel : ∀ r ∈ Icc 0 t, ∀ i j, |G.W r i j - A617PaperConsumers.Formation.initialRelation i j| ≤ 1 / 1000
  act : ∀ r ∈ Icc 0 t, ∀ i, G.x r i ≤ 4 / 10 ^ 7

variable (G : PhysicalGlobalData 6 2 Unit Unit)
  (hdata : G.data = canonicalPresenceData (mind amplitude).drift)
  (hreads : G.reads = (mind amplitude).reads)
  (hstart : G.state 0 = (A617PaperConsumers.Formation.start : PhysicalState 6 2 Unit Unit).val)
  (hcell : ∀ k < cellCount, ∀ r ∈ Icc ((k : ℝ) / 100) ((k + 1 : ℝ) / 100), ∀ i : Fin 6,
    |G.driver r.toNNReal (actRow i) - G.driver ((k : ℝ) / 100).toNNReal (actRow i)| ≤ 5 / 10 ^ 8)
  (htube : ∀ r ∈ Icc (0 : ℝ) (140183 / 10), ∀ d : RelVal, |G.driver r.toNNReal (relValRow d)| ≤ 1 / 20000)
  (hzero : ∀ s ∈ Ico (0 : ℝ) 14010, ∀ i : Fin 6, G.input s i = 0)

include hdata hreads hstart hzero in
/-- Inside the naive box: no pulse, traces below `4·10⁻⁷`, small errors, zero targets. -/
theorem naive_facts {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 14010) (R : NaiveBox G t) :
    (∀ r ∈ Icc 0 t, ∀ i, G.pulse r i = 0) ∧ (∀ r ∈ Icc 0 t, ∀ i, G.r r i () ≤ 4 / 10 ^ 7) ∧
    (∀ r ∈ Ioo 0 t, ∀ i, |actualError G i r| ≤ 1 / 10 ^ 5) ∧ (∀ r ∈ Ioo 0 t, ∀ i, G.target i r = 0) := by
  have hbar : G.reads.awarenessBar = 1 / 20 := by
    rw [hreads]; norm_num [mind, base, A617PaperConsumers.Formation.base, RationalMind.toInstance]
  have hpulse : ∀ r ∈ Icc 0 t, ∀ i, G.pulse r i = 0 := fun r hr i ↦
    A617PaperConsumers.actual_focus_excluded G (H := ⟨t, ht.1⟩) (fun _ ↦ True)
      (fun s hs k _ ↦ by rw [hbar]; exact lt_of_le_of_lt (R.act s hs k) (by norm_num)) hr i trivial
  have htr : ∀ r ∈ Icc 0 t, ∀ i, G.r r i () ≤ 4 / 10 ^ 7 := fun r hr i ↦
    A617PaperConsumers.single_trace_cap G i () le_rfl hr.1
      (by rw [show mindTrace (G.state 0) i () = G.r 0 i () from rfl, start_trace G hstart i]; norm_num)
      (fun s hs ↦ R.act s ⟨hs.1, hs.2.trans hr.2⟩ i)
  have hx0 r (k : Fin 6) : 0 ≤ G.x r k := (G.realPath r).property.1 k
  have hW (r : ℝ) (hr : r ∈ Icc 0 t) (i k : Fin 6) : -(4001 / 1000) ≤ G.W r i k ∧ G.W r i k ≤ 1 / 1000 := by
    have h := abs_le.mp (R.rel r hr i k)
    constructor <;> linarith [h.1, h.2, initial_le i k, initial_ge i k]
  have hD (r : ℝ) (hr : r ∈ Ioo 0 t) (i : Fin 6) :
      A617PaperConsumers.Formation.drive (G.input r i) (G.pulse r i) (G.v r i) = 0 := by
    rw [hzero r ⟨hr.1.le, hr.2.trans_le ht.2⟩ i, hpulse r ⟨hr.1.le, hr.2.le⟩ i, drive_zero_zero]
  have hterm (r : ℝ) (hr : r ∈ Icc 0 t) (i k : Fin 6) :
      -(4001 / 1000) * (4 / 10 ^ 7) ≤ G.W r i k * G.x r k ∧ G.W r i k * G.x r k ≤ 1 / 1000 * (4 / 10 ^ 7) :=
    term_bounds (by norm_num) (by norm_num) (hW r hr i k) ⟨hx0 r k, R.act r hr k⟩
  refine ⟨hpulse, htr, fun r hr i ↦ ?_, fun r hr i ↦ ?_⟩
  · have hr' : r ∈ Icc 0 t := ⟨hr.1.le, hr.2.le⟩
    rw [form_error G hdata, hD r hr i, sum_six, abs_le]
    have a0 := hterm r hr' i 0; have a1 := hterm r hr' i 1; have a2 := hterm r hr' i 2
    have a3 := hterm r hr' i 3; have a4 := hterm r hr' i 4; have a5 := hterm r hr' i 5
    constructor <;> linarith [a0.1, a0.2, a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2]
  · have hr' : r ∈ Icc 0 t := ⟨hr.1.le, hr.2.le⟩
    have hJ0 (k : Fin 6) : 0 ≤ G.J r k := G.data.transform.nonneg _
    have hJ (k : Fin 6) : G.J r k ≤ 1 / 10 ^ 8 := by
      rw [form_raw G hdata, hD r hr k, sum_six]
      have a0 := hterm r hr' k 0; have a1 := hterm r hr' k 1; have a2 := hterm r hr' k 2
      have a3 := hterm r hr' k 3; have a4 := hterm r hr' k 4; have a5 := hterm r hr' k 5
      have hrk := htr r hr' k
      apply max_le _ (by norm_num)
      linarith [a0.2, a1.2, a2.2, a3.2, a4.2, a5.2]
    rw [form_target G hdata]
    apply le_antisymm _ (le_max_right _ _)
    apply (A617PaperConsumers.full_target_le (G.J r) (by norm_num) (fun k ↦ hJ0 k) le_rfl i).mpr
    rw [A617PaperConsumers.pool_six]
    have := hJ i
    linarith [hJ0 0, hJ0 1, hJ0 2, hJ0 3, hJ0 4, hJ0 5]

include hdata hreads hstart hcell htube hzero in
/-- Every face of the naive box is strict. -/
theorem naive_faces {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 14010) (R : NaiveBox G t) :
    (∀ i j, |G.W t i j - A617PaperConsumers.Formation.initialRelation i j| < 1 / 1000) ∧ (∀ i, G.x t i < 4 / 10 ^ 7) := by
  obtain ⟨-, htr, herr, htarg⟩ := naive_facts G hdata hreads hstart hzero ht R
  have hx0 r (k : Fin 6) : 0 ≤ G.x r k := (G.realPath r).property.1 k
  have hr0 r (k : Fin 6) : 0 ≤ G.r r k () := (G.realPath r).property.2 k ()
  have hH : t ≤ 140183 / 10 := by linarith [ht.2]
  have hW (r : ℝ) (hr : r ∈ Icc 0 t) (i k : Fin 6) : -(4001 / 1000) ≤ G.W r i k ∧ G.W r i k ≤ 1 / 1000 := by
    have h := abs_le.mp (R.rel r hr i k)
    constructor <;> linarith [h.1, h.2, initial_le i k, initial_ge i k]
  have hdrift (r : ℝ) (hr : r ∈ Ioo 0 t) (i j : Fin 6) :
      |(1 / 100) * ((1 / 100) * G.r r j () * actualError G i r + (99 / 100) * G.x r i * (G.r r j () - G.W r i j))| ≤
        2 / 10 ^ 8 := by
    have hr' : r ∈ Icc 0 t := ⟨hr.1.le, hr.2.le⟩
    have hE := abs_le.mp (herr r hr i)
    have hrj := htr r hr' j; have hxi := R.act r hr' i
    have hWij := hW r hr' i j
    have p1 := mul_le_mul_of_nonneg_left hE.2 (hr0 r j)
    have p1' := mul_le_mul_of_nonneg_left hE.1 (hr0 r j)
    have p2 := mul_le_mul_of_nonneg_left (show G.r r j () - G.W r i j ≤ 4 / 10 ^ 7 + 4001 / 1000 by linarith) (hx0 r i)
    have p2' := mul_le_mul_of_nonneg_left (show -(1 / 1000) ≤ G.r r j () - G.W r i j by linarith [hr0 r j]) (hx0 r i)
    rw [abs_le]; constructor <;> nlinarith
  have hW0 (i j : Fin 6) : G.W 0 i j = A617PaperConsumers.Formation.initialRelation i j := start_relation G hstart i j
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · have hu := const_up G hdata htube le_rfl ht.1 hH i j _ (2 / 10 ^ 8) (by norm_num) (hW0 i j).le
      (fun s hs _ ↦ (abs_le.mp (hdrift s hs i j)).2)
    have hl := const_lo G hdata htube le_rfl ht.1 hH i j _ (2 / 10 ^ 8) (by norm_num) (hW0 i j).ge
      (fun s hs _ ↦ (abs_le.mp (hdrift s hs i j)).1)
    rw [abs_lt]; constructor <;> nlinarith [ht.2]
  · have hν : G.data.activity.ν = 100 := (physical_constants G hdata).1
    have hxdef (s : ℝ) : mindActivity (G.state s) i = G.x s i := rfl
    by_cases hfirst : t ≤ 2 / 100
    · have hξ (r : ℝ) (hr : r ∈ Icc 0 t) := two_cell_noise G hcell 0 (by unfold cellCount; norm_num)
        (r := r) ⟨by norm_num; linarith [hr.1], by norm_num; linarith [hr.2]⟩ i
      have hb := restarted_level G i (h := 0) (c := 0) le_rfl ht.1
        (fun r hr ↦ by have := hξ r hr; norm_num at this ⊢; exact this)
        (fun r hr ↦ (htarg r hr i).le)
      rw [hν, hxdef, hxdef, show G.x 0 i = 0 from start_activity G hstart i] at hb
      linarith
    · push Not at hfirst
      obtain ⟨hc1, hc2, hξ⟩ := window_noise G hcell (t := t) (by linarith) hH
      set c : ℝ := ((⌈100 * t⌉₊ - 2 : ℕ) : ℝ) / 100 with hc_def
      have hc0 : 0 ≤ c := by positivity
      have hxc := R.act c ⟨hc0, by linarith⟩ i
      have hb := restarted_level G i (h := 0) (c := c) hc0 (by linarith)
        (fun r hr ↦ hξ r hr i) (fun r hr ↦ (htarg r ⟨by linarith [hr.1], hr.2⟩ i).le)
      rw [hν, hxdef, hxdef] at hb
      have hEe : Real.exp (-100 * (t - c)) ≤ 3679 / 10000 :=
        (Real.exp_le_exp.mpr (by linarith)).trans exp_neg_one_le
      nlinarith [mul_le_mul_of_nonneg_left hxc (Real.exp_pos (-100 * (t - c))).le, hx0 c i]

abbrev NaiveFace := (Fin 6 × Fin 6) ⊕ (Fin 6 × Fin 6) ⊕ Fin 6

def naiveFaceValue (G : PhysicalGlobalData 6 2 Unit Unit) (s : ℝ≥0) : NaiveFace → ℝ
  | .inl (i, j) => G.W s i j - A617PaperConsumers.Formation.initialRelation i j
  | .inr (.inl (i, j)) => A617PaperConsumers.Formation.initialRelation i j - G.W s i j
  | .inr (.inr i) => G.x s i

def naiveFaceCap : NaiveFace → ℝ
  | .inl _ => 1 / 1000
  | .inr (.inl _) => 1 / 1000
  | .inr (.inr _) => 4 / 10 ^ 7

theorem naive_box_of_faces {t : ℝ≥0} (h : ∀ s ≤ t, ∀ c, naiveFaceValue G s c ≤ naiveFaceCap c) :
    NaiveBox G t := by
  have hs (r : ℝ) (hr : r ∈ Icc 0 (t : ℝ)) : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hr.2
  have hc (r : ℝ) (hr : r ∈ Icc 0 (t : ℝ)) : ((r.toNNReal : ℝ≥0) : ℝ) = r := Real.coe_toNNReal r hr.1
  refine ⟨fun r hr i j ↦ ?_, fun r hr i ↦ ?_⟩
  · have h1 := h r.toNNReal (hs r hr) (.inl (i, j))
    have h2 := h r.toNNReal (hs r hr) (.inr (.inl (i, j)))
    simp only [naiveFaceValue, naiveFaceCap, hc r hr] at h1 h2
    rw [abs_le]; constructor <;> linarith
  · have hh := h r.toNNReal (hs r hr) (.inr (.inr i))
    simp only [naiveFaceValue, naiveFaceCap, hc r hr] at hh
    exact hh

include hdata hreads hstart hcell htube hzero in
/-- The naive box holds through `T₀`. -/
theorem naive_box : NaiveBox G 14010 := by
  have hcont (c : NaiveFace) : Continuous (fun s : ℝ≥0 ↦ naiveFaceValue G s c) := by
    rcases c with ⟨i, j⟩ | (⟨i, j⟩ | i)
    · unfold naiveFaceValue PhysicalGlobalData.W mindRelation; fun_prop
    · unfold naiveFaceValue PhysicalGlobalData.W mindRelation; fun_prop
    · unfold naiveFaceValue PhysicalGlobalData.x mindActivity; fun_prop
  have h0 (c : NaiveFace) : naiveFaceValue G 0 c ≤ naiveFaceCap c := by
    rcases c with ⟨i, j⟩ | (⟨i, j⟩ | i)
    · simp only [naiveFaceValue, naiveFaceCap, NNReal.coe_zero]; rw [start_relation G hstart]; norm_num
    · simp only [naiveFaceValue, naiveFaceCap, NNReal.coe_zero]; rw [start_relation G hstart]; norm_num
    · simp only [naiveFaceValue, naiveFaceCap, NNReal.coe_zero]; rw [start_activity G hstart]; norm_num
  have hall := continuous_prefix_barrier (T := (14010 : ℝ≥0)) (fun s c ↦ naiveFaceValue G s c) naiveFaceCap hcont h0
    (fun t ht hprefix s hs c ↦ by
      have R := naive_box_of_faces G (t := s) (fun q hq c ↦ hprefix q (hq.trans hs) c)
      have hs' : (s : ℝ) ∈ Icc (0 : ℝ) 14010 := ⟨s.coe_nonneg, by exact_mod_cast hs.trans ht⟩
      obtain ⟨hW, hx⟩ := naive_faces G hdata hreads hstart hcell htube hzero hs' R
      rcases c with ⟨i, j⟩ | (⟨i, j⟩ | i)
      · change G.W s i j - _ < 1 / 1000; linarith [(abs_lt.mp (hW i j)).2]
      · change _ - G.W s i j < 1 / 1000; linarith [(abs_lt.mp (hW i j)).1]
      · exact hx i)
  have hb := naive_box_of_faces G (t := 14010) (fun s hs c ↦ (hall s hs c).le)
  simpa using hb

end
end MindFormal.A705SupportPrograms.Shared
