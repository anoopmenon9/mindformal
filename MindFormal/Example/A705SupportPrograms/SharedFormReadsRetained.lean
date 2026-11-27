import MindFormal.Example.A705SupportPrograms.SharedFormReadsRehearsed

set_option linter.style.header false
set_option linter.style.longLine false

/-! 06.14's retained queries: within the last letter's aperture the presented letter's activity
exceeds `.26` and, through the retained block, the unpresented partner's exceeds `.063`; the
empty word's reads are below awareness. -/
namespace MindFormal.A705SupportPrograms.Shared
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
open A617PaperConsumers.Formation (Word ready horizon wordInput readTime aperture letter)
attribute [local instance] Classical.decEq Classical.propDecidable

variable (G : PhysicalGlobalData 6 2 Unit Unit) {w : Word} (F : FormRun G 1 w)

include F in
/-- The retained entry at `T₀`. -/
theorem retained_entry : QueryEntry G (1432 / 1000) := by
  have hin := F.strong (by decide)
  have R0 := strong_box G F.data F.reads F.start F.cell F.tube F.side hin
  have RQ := quiet_box G F.data F.reads F.start F.cell F.tube F.side hin (e := 14010) (by norm_num) F.retained_quiet
    (by norm_num)
  have h14 : (14010 : ℝ) ∈ Icc (4000 : ℝ) 14010 := ⟨by norm_num, le_rfl⟩
  obtain ⟨-, -, hsidex⟩ := quiet_side G F.data F.reads F.start F.cell F.tube F.side hin h14 RQ
  have hz : zAct ≤ 52 / 10 ^ 8 := by norm_num [zAct]
  have hend := strong_end G F.data F.reads F.start F.cell F.tube F.side hin
  refine ⟨fun r hr i hi ↦ (hsidex r hr i hi).1.trans (by linarith), fun i j ↦ ?_, fun i j hi hj ↦ ?_,
    fun i j hi hC ↦ ?_, fun j hj ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ hsidex 14010 ⟨by norm_num, le_rfl⟩ i hi,
    fun i hi ↦ ?_, fun s hs i _ ↦ ?_⟩
  · have hl := (quietLow_ge i j).trans (RQ.lower 14010 h14 i j)
    have hu := (RQ.upper 14010 h14 i j).trans (quietCap_le i j)
    rw [abs_le]; constructor <;> linarith
  · have := quiet_block G F.data F.reads F.start F.cell F.tube F.side hin (e := 14010) (by norm_num) F.retained_quiet
      h14 RQ i j hi hj
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  · have hu := RQ.upper 14010 h14 i j
    unfold quietCap at hu
    rw [ite_eq_right (by omega), ite_eq_right hC] at hu
    linarith
  · have := quiet_C G F.data F.reads F.start F.cell F.tube F.side hin (e := 14010) (by norm_num) F.retained_quiet
      h14 RQ j hj
    linarith
  · have h := RQ.act 14010 h14 i hi
    change G.x 14010 i ≤ psi 4000 (41 / 100) 14010 at h
    unfold psi at h
    have he : Real.exp (-(13 / 10) * (14010 - 4000)) ≤ Real.exp (-10) := Real.exp_le_exp.mpr (by norm_num)
    nlinarith [exp_neg_ten]
  · have h4 : (4000 : ℝ) ∈ Icc (0 : ℝ) 4000 := ⟨by norm_num, le_rfl⟩
    exact A617PaperConsumers.single_trace_cap G i () (a := 4000) (t := 14010) (by norm_num) (by norm_num)
      (by change G.r 4000 i () ≤ _; linarith [(hend.2.2 i hi).2])
      (fun s hs ↦ by
        have := RQ.act s hs i hi; have := qpsi_le hs.1
        change G.x s i ≤ _; linarith)
  · rw [F.query_input hs i]; exact word_input_values w s i

include F in
/-- The retained block during the queries. -/
theorem retained_block {t : ℝ} (R : QueryBox G (8 / 100) (45 / 100) t) {r : ℝ} (hr : r ∈ Icc 14010 t)
    (k l : Fin 6) (hk : k.val < 2) (hl : l.val < 2) : 1284 / 1000 ≤ G.W r k l ∧ G.W r k l ≤ 1512 / 1000 := by
  have hin := F.strong (by decide)
  have RQ := quiet_box G F.data F.reads F.start F.cell F.tube F.side hin (e := 14010) (by norm_num) F.retained_quiet
    (by norm_num)
  have h14 : (14010 : ℝ) ∈ Icc (4000 : ℝ) 14010 := ⟨by norm_num, le_rfl⟩
  have hb := quiet_block G F.data F.reads F.start F.cell F.tube F.side hin (e := 14010) (by norm_num) F.retained_quiet
    h14 RQ k l hk hl
  have h1 := R.rel r hr k l; unfold qtol at h1; rw [ite_eq_left ⟨hk, hl⟩] at h1
  constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2, hb.1, hb.2]

include F in
/-- The retained targets during the queries: capped by `.449`; the presented letter's and the
partner's lower comparisons through the activity sum. -/
theorem retained_targets {t : ℝ} (ht : t ∈ Icc (14010 : ℝ) (140183 / 10)) (R : QueryBox G (8 / 100) (45 / 100) t)
    {r : ℝ} (hr : r ∈ Icc 14010 t) (i : Fin 6) (hi : i.val < 2) :
    G.target i r ≤ 449 / 1000 ∧
    (∀ z S0 : ℝ, 0 < z → z ≤ 9 / 10 →
      (1 / 10 + z) * (10815 / 10000 + 1512 / 1000 * S0) ≤ (9 / 10 - z) * (493 / 1000 + 1284 / 1000 * S0) →
      (1 / 10 + z) * (1512 / 1000) ≤ (9 / 10 - z) * (1284 / 1000) → S0 ≤ G.x r 0 + G.x r 1 →
      G.input r i = 1 / 2 → (∀ k : Fin 6, k.val < 2 → k ≠ i → G.input r k = 0) → z ≤ G.target i r) ∧
    (∀ z S0 : ℝ, 0 < z → z ≤ 9 / 10 →
      (1 / 10 + z) * (15815 / 10000 + 1512 / 1000 * S0) ≤ (9 / 10 - z) * (1284 / 1000 * S0 - 7 / 1000) →
      (1 / 10 + z) * (1512 / 1000) ≤ (9 / 10 - z) * (1284 / 1000) → S0 ≤ G.x r 0 + G.x r 1 →
      G.input r i = 0 → (∀ k : Fin 6, k.val < 2 → k ≠ i → G.input r k = 1 / 2) → z ≤ G.target i r) := by
  have QE := retained_entry G F
  obtain ⟨hab, hside⟩ := query_loads G F.data F.reads F.start F.cell F.tube F.side QE (by norm_num) ht R hr
  have hx (k : Fin 6) : 0 ≤ G.x r k := (G.realPath r).property.1 k
  have hJ0 (k : Fin 6) : 0 ≤ G.J r k := G.data.transform.nonneg _
  have hprod (k : Fin 6) (hk : k.val < 2) :
      1284 / 1000 * (G.x r 0 + G.x r 1) ≤ G.W r k 0 * G.x r 0 + G.W r k 1 * G.x r 1 ∧
        G.W r k 0 * G.x r 0 + G.W r k 1 * G.x r 1 ≤ 1512 / 1000 * (G.x r 0 + G.x r 1) := by
    have b0 := retained_block G F R hr k 0 hk (by decide); have b1 := retained_block G F R hr k 1 hk (by decide)
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right b0.1 (hx 0), mul_le_mul_of_nonneg_right b0.2 (hx 0),
      mul_le_mul_of_nonneg_right b1.1 (hx 1), mul_le_mul_of_nonneg_right b1.2 (hx 1)]
  have hu0 (k : Fin 6) (hk : k.val < 2) : 0 ≤ G.input r k := by
    rcases QE.input r ⟨hr.1, hr.2.trans ht.2⟩ k hk with h | h <;> rw [h]
    norm_num
  have hu (k : Fin 6) (hk : k.val < 2) : G.input r k ≤ 1 / 2 := by
    rcases QE.input r ⟨hr.1, hr.2.trans ht.2⟩ k hk with h | h <;> rw [h]
    norm_num
  have hJup (k : Fin 6) (hk : k.val < 2) : G.J r k ≤ G.input r k + 175 / 10000 + 1512 / 1000 * (G.x r 0 + G.x r 1) :=
    (hab k hk).2.trans (max_le (by linarith [(hprod k hk).2]) (by nlinarith [hx 0, hx 1, hu0 k hk]))
  have hJlo (k : Fin 6) (hk : k.val < 2) : G.input r k + 1284 / 1000 * (G.x r 0 + G.x r 1) - 7 / 1000 ≤ G.J r k := by
    have := (hab k hk).1; have := (hprod k hk).1; linarith
  have hs : G.J r 2 + G.J r 3 + G.J r 4 + G.J r 5 ≤ 64 / 1000 := by
    linarith [hside 2 (by decide), hside 3 (by decide), hside 4 (by decide), hside 5 (by decide)]
  have hS0 : 0 ≤ G.x r 0 + G.x r 1 := by linarith [hx 0, hx 1]
  refine ⟨?_, fun z S0 hz hz9 hc hsl hS hi5 hoth ↦ ?_, fun z S0 hz hz9 hc hsl hS hi0 hoth ↦ ?_⟩
  · apply target_le_pair G F.data r i (by norm_num)
    have := hJup i hi; have := hu i hi
    rcases fin_lt_two hi with rfl | rfl
    · have := hJlo 1 (by decide); have := hu0 1 (by decide); nlinarith
    · have := hJlo 0 (by decide); have := hu0 0 (by decide); nlinarith
  · have hJ := hJlo i hi
    rw [hi5] at hJ
    have hd := mul_nonneg (sub_nonneg.mpr hS) (sub_nonneg.mpr hsl)
    rcases fin_lt_two hi with rfl | rfl
    · have hk := hJup 1 (by decide); rw [hoth 1 (by decide) (by decide)] at hk
      exact target_ge_two G F.data r 0 (a := 175 / 10000 + 1512 / 1000 * (G.x r 0 + G.x r 1)) (s := 64 / 1000) hz
        (by linarith) hs (by nlinarith [mul_le_mul_of_nonneg_left hJ (show (0 : ℝ) ≤ 9 / 10 - z by linarith)])
    · have hk := hJup 0 (by decide); rw [hoth 0 (by decide) (by decide)] at hk
      exact target_ge_two G F.data r 1 (a := 175 / 10000 + 1512 / 1000 * (G.x r 0 + G.x r 1)) (s := 64 / 1000) hz
        (by linarith) hs (by nlinarith [mul_le_mul_of_nonneg_left hJ (show (0 : ℝ) ≤ 9 / 10 - z by linarith)])
  · have hJ := hJlo i hi
    rw [hi0] at hJ
    have hd := mul_nonneg (sub_nonneg.mpr hS) (sub_nonneg.mpr hsl)
    rcases fin_lt_two hi with rfl | rfl
    · have hk := hJup 1 (by decide); rw [hoth 1 (by decide) (by decide)] at hk
      exact target_ge_two G F.data r 0 (a := 1 / 2 + 175 / 10000 + 1512 / 1000 * (G.x r 0 + G.x r 1)) (s := 64 / 1000) hz
        (by linarith) hs (by nlinarith [mul_le_mul_of_nonneg_left hJ (show (0 : ℝ) ≤ 9 / 10 - z by linarith)])
    · have hk := hJup 0 (by decide); rw [hoth 0 (by decide) (by decide)] at hk
      exact target_ge_two G F.data r 1 (a := 1 / 2 + 175 / 10000 + 1512 / 1000 * (G.x r 0 + G.x r 1)) (s := 64 / 1000) hz
        (by linarith) hs (by nlinarith [mul_le_mul_of_nonneg_left hJ (show (0 : ℝ) ≤ 9 / 10 - z by linarith)])

theorem pair_sum (x : Fin 6 → ℝ) {c0 c1 : Fin 2} (h : c1 ≠ c0) : x 0 + x 1 = x (letter c0) + x (letter c1) := by
  have hv : c0.val + c1.val = 1 := by
    have h1 : c1.val ≠ c0.val := fun e ↦ h (Fin.ext e)
    have := c0.isLt; have := c1.isLt; omega
  rcases (show c0.val = 0 ∨ c0.val = 1 by omega) with h0 | h0
  · have h1 : c1.val = 1 := by omega
    have e0 : letter c0 = 0 := Fin.ext (by rw [letter_val, h0]; rfl)
    have e1 : letter c1 = 1 := Fin.ext (by rw [letter_val, h1]; rfl)
    rw [e0, e1]
  · have h1 : c1.val = 0 := by omega
    have e0 : letter c0 = 1 := Fin.ext (by rw [letter_val, h0]; rfl)
    have e1 : letter c1 = 0 := Fin.ext (by rw [letter_val, h1]; rfl)
    rw [e0, e1]; ring

include F in
/-- The retained reads: below awareness for the empty word; for a nonempty word, above `.063`
for both letters. -/
theorem retained_reads :
    (w.1.val = 0 → ∀ c : Fin 2, G.x (readTime w) (letter c) < 1 / 20) ∧
    (w.1.val ≠ 0 → ∀ c : Fin 2, 1 / 20 ≤ G.x (readTime w) (letter c)) := by
  have QE := retained_entry G F
  have hH : (140183 / 10 : ℝ) ∈ Icc (14010 : ℝ) (140183 / 10) := ⟨by norm_num, le_rfl⟩
  have RQ := query_box G F.data F.reads F.start F.cell F.tube F.side QE (τ := 8 / 100) (X := 45 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num [qcb])
    (fun t ht R r hr i hi ↦ (retained_targets G F ht R ⟨hr.1.le, hr.2.le⟩ i hi).1.trans (by norm_num))
  have hT (r : ℝ) (hr : r ∈ Icc (14010 : ℝ) (140183 / 10)) (i : Fin 6) (hi : i.val < 2) :=
    retained_targets G F hH RQ hr i hi
  have hx (s : ℝ) (k : Fin 6) : 0 ≤ G.x s k := (G.realPath s).property.1 k
  refine ⟨fun hk c ↦ ?_, fun hk c ↦ ?_⟩
  · rw [read_empty w hk]; have := QE.act0 (letter c) c.isLt; linarith
  set j : Fin w.1.val := ⟨w.1.val - 1, by omega⟩ with hj
  have hrange := aperture_range w j
  set a := aperture j.val with ha
  rw [read_last w hk]
  change 1 / 20 ≤ G.x (a + 3 / 10) (letter c)
  set c0 := w.2 j with hc0
  obtain ⟨c1, hc1⟩ : ∃ c1 : Fin 2, c1 ≠ c0 :=
    ⟨⟨1 - c0.val, by omega⟩, fun h ↦ by have := congrArg Fin.val h; simp at this; omega⟩
  have hcue (r : ℝ) (hr : r ∈ Icc a (a + 3 / 10)) (d : Fin 2) :
      G.input r (letter d) = if d = c0 then 1 / 2 else 0 := by
    rw [F.query_input ⟨by linarith [hrange.1, hr.1], by linarith [hrange.2, hr.2]⟩ (letter d)]
    exact word_cue w j hr d
  have hrI (r : ℝ) (hr : r ∈ Icc a (a + 3 / 10)) : r ∈ Icc (14010 : ℝ) (140183 / 10) :=
    ⟨by linarith [hrange.1, hr.1], by linarith [hr.2, hrange.2]⟩
  have hsum (r : ℝ) : G.x r 0 + G.x r 1 = G.x r (letter c0) + G.x r (letter c1) := pair_sum (G.x r) hc1
  -- one lower comparison for the presented letter, one for the partner
  have stepA (c₀ e z S0 l : ℝ) (hc₀ : a ≤ c₀) (hce : c₀ + 5 / 100 ≤ e) (he : e ≤ a + 3 / 10) (hz : 0 < z)
      (hz45 : z ≤ 45 / 100)
      (hc : (1 / 10 + z) * (10815 / 10000 + 1512 / 1000 * S0) ≤ (9 / 10 - z) * (493 / 1000 + 1284 / 1000 * S0))
      (hsl : (1 / 10 + z) * (1512 / 1000) ≤ (9 / 10 - z) * (1284 / 1000))
      (hS : ∀ r ∈ Ioc c₀ e, S0 ≤ G.x r (letter c0) + G.x r (letter c1)) (hl : l ≤ 9932 / 10000 * z - 4 / 10 ^ 4) :
      l ≤ G.x e (letter c0) := by
    have h := late_lower G F.data F.cell (letter c0) (c := c₀) (t := e) (z := z) (by linarith [hrange.1]) hce
      (by linarith [hrange.2]) hz.le hz45
      (fun r hr ↦ by
        have hr' : r ∈ Icc a (a + 3 / 10) := ⟨by linarith [hr.1], hr.2.trans he⟩
        have hT' := hT r (hrI r hr') (letter c0) c0.isLt
        refine ⟨hT'.2.1 z S0 hz (by linarith) hc hsl (by rw [hsum r]; exact hS r hr)
          (by rw [hcue r hr' c0, ite_eq_left rfl]) (fun k hk hne ↦ ?_), hT'.1.trans (by norm_num)⟩
        obtain ⟨d, rfl⟩ := letter_cases hk
        have hd : d ≠ c0 := fun h ↦ hne (by rw [h])
        rw [hcue r hr' d, ite_eq_right hd])
    linarith
  have stepB (c₀ e z S0 l : ℝ) (hc₀ : a ≤ c₀) (hce : c₀ + 5 / 100 ≤ e) (he : e ≤ a + 3 / 10) (hz : 0 < z)
      (hz45 : z ≤ 45 / 100)
      (hc : (1 / 10 + z) * (15815 / 10000 + 1512 / 1000 * S0) ≤ (9 / 10 - z) * (1284 / 1000 * S0 - 7 / 1000))
      (hsl : (1 / 10 + z) * (1512 / 1000) ≤ (9 / 10 - z) * (1284 / 1000))
      (hS : ∀ r ∈ Ioc c₀ e, S0 ≤ G.x r (letter c0) + G.x r (letter c1)) (hl : l ≤ 9932 / 10000 * z - 4 / 10 ^ 4) :
      l ≤ G.x e (letter c1) := by
    have h := late_lower G F.data F.cell (letter c1) (c := c₀) (t := e) (z := z) (by linarith [hrange.1]) hce
      (by linarith [hrange.2]) hz.le hz45
      (fun r hr ↦ by
        have hr' : r ∈ Icc a (a + 3 / 10) := ⟨by linarith [hr.1], hr.2.trans he⟩
        have hT' := hT r (hrI r hr') (letter c1) c1.isLt
        refine ⟨hT'.2.2 z S0 hz (by linarith) hc hsl (by rw [hsum r]; exact hS r hr)
          (by rw [hcue r hr' c1, ite_eq_right hc1]) (fun k hk hne ↦ ?_), hT'.1.trans (by norm_num)⟩
        obtain ⟨d, rfl⟩ := letter_cases hk
        have hd : d ≠ c1 := fun h ↦ hne (by rw [h])
        have hd0 : d = c0 := by
          by_contra hne'
          exact hd (fin2_other hne' hc1)
        rw [hcue r hr' d, ite_eq_left hd0])
    linarith
  -- the six comparisons
  have L1 (e : ℝ) (he : e ∈ Icc (a + 5 / 100) (a + 3 / 10)) : 21 / 100 ≤ G.x e (letter c0) :=
    stepA a e (212 / 1000) 0 _ le_rfl he.1 he.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun r _ ↦ by linarith [hx r (letter c0), hx r (letter c1)]) (by norm_num)
  have L2 (e : ℝ) (he : e ∈ Icc (a + 10 / 100) (a + 3 / 10)) :
      248 / 1000 ≤ G.x e (letter c0) ∧ 2 / 100 ≤ G.x e (letter c1) := by
    have hS (r : ℝ) (hr : r ∈ Ioc (a + 5 / 100) e) : 21 / 100 ≤ G.x r (letter c0) + G.x r (letter c1) := by
      linarith [L1 r ⟨hr.1.le, hr.2.trans he.2⟩, hx r (letter c1)]
    exact ⟨stepA (a + 5 / 100) e (251 / 1000) (21 / 100) _ (by linarith) (by linarith [he.1]) he.2 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hS (by norm_num),
      stepB (a + 5 / 100) e (21 / 1000) (21 / 100) _ (by linarith) (by linarith [he.1]) he.2 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hS (by norm_num)⟩
  have L3 (e : ℝ) (he : e ∈ Icc (a + 15 / 100) (a + 3 / 10)) :
      256 / 1000 ≤ G.x e (letter c0) ∧ 437 / 10000 ≤ G.x e (letter c1) := by
    have hS (r : ℝ) (hr : r ∈ Ioc (a + 10 / 100) e) : 268 / 1000 ≤ G.x r (letter c0) + G.x r (letter c1) := by
      have := L2 r ⟨hr.1.le, hr.2.trans he.2⟩; linarith
    exact ⟨stepA (a + 10 / 100) e (259 / 1000) (268 / 1000) _ (by linarith) (by linarith [he.1]) he.2 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hS (by norm_num),
      stepB (a + 10 / 100) e (445 / 10000) (268 / 1000) _ (by linarith) (by linarith [he.1]) he.2 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hS (by norm_num)⟩
  have L4 (e : ℝ) (he : e ∈ Icc (a + 20 / 100) (a + 3 / 10)) :
      26 / 100 ≤ G.x e (letter c0) ∧ 552 / 10000 ≤ G.x e (letter c1) := by
    have hS (r : ℝ) (hr : r ∈ Ioc (a + 15 / 100) e) : 2997 / 10000 ≤ G.x r (letter c0) + G.x r (letter c1) := by
      have := L3 r ⟨hr.1.le, hr.2.trans he.2⟩; linarith
    exact ⟨stepA (a + 15 / 100) e (263 / 1000) (2997 / 10000) _ (by linarith) (by linarith [he.1]) he.2 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hS (by norm_num),
      stepB (a + 15 / 100) e (56 / 1000) (2997 / 10000) _ (by linarith) (by linarith [he.1]) he.2 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hS (by norm_num)⟩
  have L5 (e : ℝ) (he : e ∈ Icc (a + 25 / 100) (a + 3 / 10)) :
      262 / 1000 ≤ G.x e (letter c0) ∧ 606 / 10000 ≤ G.x e (letter c1) := by
    have hS (r : ℝ) (hr : r ∈ Ioc (a + 20 / 100) e) : 3152 / 10000 ≤ G.x r (letter c0) + G.x r (letter c1) := by
      have := L4 r ⟨hr.1.le, hr.2.trans he.2⟩; linarith
    exact ⟨stepA (a + 20 / 100) e (265 / 1000) (3152 / 10000) _ (by linarith) (by linarith [he.1]) he.2 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hS (by norm_num),
      stepB (a + 20 / 100) e (615 / 10000) (3152 / 10000) _ (by linarith) (by linarith [he.1]) he.2 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hS (by norm_num)⟩
  have L6 : 63 / 1000 ≤ G.x (a + 3 / 10) (letter c1) := by
    have hS (r : ℝ) (hr : r ∈ Ioc (a + 25 / 100) (a + 3 / 10)) : 3226 / 10000 ≤ G.x r (letter c0) + G.x r (letter c1) := by
      have := L5 r ⟨hr.1.le, hr.2⟩; linarith
    exact stepB (a + 25 / 100) (a + 3 / 10) (64 / 1000) (3226 / 10000) _ (by linarith) (by linarith) le_rfl
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hS (by norm_num)
  by_cases hc : c = c0
  · rw [hc]; linarith [(L5 (a + 3 / 10) ⟨by linarith, le_rfl⟩).1]
  · have : c = c1 := fin2_other hc hc1
    rw [this]; linarith

end
end MindFormal.A705SupportPrograms.Shared
