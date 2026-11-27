import MindFormal.Example.A705SupportPrograms.SharedFormWords

set_option linter.style.header false
set_option linter.style.longLine false

/-! 06.14's naive queries: the presented letter's activity exceeds `.158` at the read and the
other letter's stays below `.0013`; the empty word's reads are below awareness. -/
namespace MindFormal.A705SupportPrograms.Shared
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
open A617PaperConsumers.Formation (Word ready horizon wordInput readTime aperture letter)
attribute [local instance] Classical.decEq Classical.propDecidable

theorem pool_ab (J : Fin 6 → ℝ) : pool 1 J = 1 + J 0 + J 1 + (J 2 + J 3 + J 4 + J 5) := by
  rw [A617PaperConsumers.pool_six]; ring

theorem target_ge_two (G : PhysicalGlobalData 6 2 Unit Unit)
    (hdata : G.data = canonicalPresenceData (mind amplitude).drift) (r : ℝ) (i : Fin 6) {z a s : ℝ} (hz : 0 < z)
    (hsum : G.J r 0 + G.J r 1 ≤ a + G.J r i) (hside : G.J r 2 + G.J r 3 + G.J r 4 + G.J r 5 ≤ s)
    (hcond : (1 / 10 + z) * (1 + a + s) + (1 / 10 + z) * G.J r i ≤ G.J r i) :
    z ≤ G.target i r := by
  have hJ0 (k : Fin 6) : 0 ≤ G.J r k := G.data.transform.nonneg _
  rw [form_target G hdata]
  apply (A617PaperConsumers.full_target_ge (G.J r) (by norm_num) (fun k ↦ hJ0 k) hz i).mpr
  rw [pool_ab]
  nlinarith

theorem target_le_two (G : PhysicalGlobalData 6 2 Unit Unit)
    (hdata : G.data = canonicalPresenceData (mind amplitude).drift) (r : ℝ) (i : Fin 6) {z : ℝ} (hz : 0 ≤ z)
    (hcond : G.J r i ≤ (1 / 10 + z) * (1 + G.J r i)) : G.target i r ≤ z := by
  have hJ0 (k : Fin 6) : 0 ≤ G.J r k := G.data.transform.nonneg _
  rw [form_target G hdata]
  apply (A617PaperConsumers.full_target_le (G.J r) (by norm_num) (fun k ↦ hJ0 k) hz i).mpr
  have hP : 1 + G.J r i ≤ pool 1 (G.J r) := by
    rw [A617PaperConsumers.pool_six]
    have := hJ0 0; have := hJ0 1; have := hJ0 2; have := hJ0 3; have := hJ0 4; have := hJ0 5
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith
  nlinarith

variable (G : PhysicalGlobalData 6 2 Unit Unit) {w : Word} (F : FormRun G 0 w)

include F in
/-- The naive entry at `T₀`. -/
theorem naive_entry : QueryEntry G (4001 / 1000) := by
  have hzero := F.zero_before rfl
  have NB := naive_box G F.data F.reads F.start F.cell F.tube hzero
  have h14 : (14010 : ℝ) ∈ Icc (0 : ℝ) 14010 := ⟨by norm_num, le_rfl⟩
  obtain ⟨-, htr, -, -⟩ := naive_facts G F.data F.reads F.start hzero h14 NB
  have hW (i j : Fin 6) := abs_le.mp (NB.rel 14010 h14 i j)
  have hz : (4 / 10 ^ 7 : ℝ) ≤ zAct := by norm_num [zAct]
  refine ⟨fun r hr i _ ↦ (NB.act r hr i).trans (by norm_num), fun i j ↦ ?_, fun i j _ _ ↦ ?_, fun i j hi hC ↦ ?_,
    fun j hj ↦ ?_, fun i _ ↦ (NB.act 14010 h14 i).trans (by norm_num),
    fun i _ ↦ ⟨(NB.act 14010 h14 i).trans hz, (htr 14010 h14 i).trans hz⟩,
    fun i _ ↦ (htr 14010 h14 i).trans (by norm_num), fun s hs i _ ↦ ?_⟩
  · have := hW i j; have := initial_le i j; have := initial_ge i j
    rw [abs_le]; constructor <;> linarith
  · have := hW i j; have := initial_le i j; have := initial_ge i j
    rw [abs_le]; constructor <;> linarith
  · have h0 : (A617PaperConsumers.Formation.initialRelation i j : ℝ) = 0 := by
      apply initial_side
      by_cases h3 : 3 ≤ i.val
      · exact Or.inl h3
      · right; refine ⟨Fin.ext (by omega), ?_⟩
        by_contra hj; exact hC ⟨Fin.ext (by omega), by omega⟩
    have := (hW i j).2; linarith
  · have hinit : (A617PaperConsumers.Formation.initialRelation 2 j : ℝ) ≤ -2 := by
      rcases fin_lt_two hj with rfl | rfl <;> norm_num [A617PaperConsumers.Formation.initialRelation]
    have := (hW 2 j).2; linarith
  · rw [F.query_input hs i]; exact word_input_values w s i

include F in
/-- The naive block during the queries. -/
theorem naive_block {t : ℝ} (R : QueryBox G (1 / 4) (3 / 10) t) {r : ℝ} (hr : r ∈ Icc 14010 t) :
    |G.W r 0 0| ≤ 251 / 1000 ∧ |G.W r 1 1| ≤ 251 / 1000 ∧ G.W r 0 1 ≤ 0 ∧ G.W r 1 0 ≤ 0 ∧
      -(4251 / 1000) ≤ G.W r 0 1 ∧ -(4251 / 1000) ≤ G.W r 1 0 := by
  have hzero := F.zero_before rfl
  have NB := naive_box G F.data F.reads F.start F.cell F.tube hzero
  have h14 : (14010 : ℝ) ∈ Icc (0 : ℝ) 14010 := ⟨by norm_num, le_rfl⟩
  have hW (i j : Fin 6) := abs_le.mp (NB.rel 14010 h14 i j)
  have hR (i j : Fin 6) (hi : i.val < 2) (hj : j.val < 2) : |G.W r i j - G.W 14010 i j| ≤ 1 / 4 := by
    have := R.rel r hr i j; unfold qtol at this; rwa [ite_eq_left ⟨hi, hj⟩] at this
  have h00 := abs_le.mp (hR 0 0 (by decide) (by decide)); have h11 := abs_le.mp (hR 1 1 (by decide) (by decide))
  have h01 := abs_le.mp (hR 0 1 (by decide) (by decide)); have h10 := abs_le.mp (hR 1 0 (by decide) (by decide))
  have i00 := hW 0 0; have i11 := hW 1 1; have i01 := hW 0 1; have i10 := hW 1 0
  norm_num [A617PaperConsumers.Formation.initialRelation] at i00 i11 i01 i10
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩, by linarith, by linarith,
    by linarith, by linarith⟩

include F in
/-- The naive targets during the queries: capped by `.299`, zero without input, at least `.16`
with input while the other letter's activity is below `.002`. -/
theorem naive_targets {t : ℝ} (ht : t ∈ Icc (14010 : ℝ) (140183 / 10)) (R : QueryBox G (1 / 4) (3 / 10) t)
    {r : ℝ} (hr : r ∈ Icc 14010 t) (i : Fin 6) (hi : i.val < 2) :
    G.target i r ≤ 299 / 1000 ∧ (G.input r i = 0 → G.target i r = 0) ∧
      (G.input r i = 1 / 2 → (∀ k : Fin 6, k.val < 2 → k ≠ i → G.input r k = 0 ∧ G.x r k ≤ 2 / 1000) →
        16 / 100 ≤ G.target i r) := by
  have QE := naive_entry G F
  obtain ⟨hab, hside⟩ := query_loads G F.data F.reads F.start F.cell F.tube F.side QE (by norm_num) ht R hr
  obtain ⟨b00, b11, b01, b10, l01, l10⟩ := naive_block G F R hr
  have hx (k : Fin 6) : 0 ≤ G.x r k := (G.realPath r).property.1 k
  have hxc (k : Fin 6) (hk : k.val < 2) := R.act r hr k hk
  have hJ0 (k : Fin 6) : 0 ≤ G.J r k := G.data.transform.nonneg _
  have b00' := abs_le.mp b00; have b11' := abs_le.mp b11
  have hu (k : Fin 6) (hk : k.val < 2) : G.input r k ≤ 1 / 2 := by
    rcases QE.input r ⟨hr.1, hr.2.trans ht.2⟩ k hk with h | h <;> rw [h]
    norm_num
  -- products of the block with the activities
  have p00 := mul_le_mul_of_nonneg_right b00'.2 (hx 0); have p00' := mul_le_mul_of_nonneg_right b00'.1 (hx 0)
  have p11 := mul_le_mul_of_nonneg_right b11'.2 (hx 1); have p11' := mul_le_mul_of_nonneg_right b11'.1 (hx 1)
  have p01 := mul_nonpos_of_nonpos_of_nonneg b01 (hx 1); have p10 := mul_nonpos_of_nonpos_of_nonneg b10 (hx 0)
  have p01' := mul_le_mul_of_nonneg_right l01 (hx 1); have p10' := mul_le_mul_of_nonneg_right l10 (hx 0)
  have hx0 := hxc 0 (by decide); have hx1 := hxc 1 (by decide)
  have hupper : G.J r i ≤ 5928 / 10000 := by
    rcases fin_lt_two hi with rfl | rfl
    · have h := (hab 0 (by decide)).2; have := hu 0 (by decide)
      refine h.trans (max_le ?_ (by norm_num)); nlinarith
    · have h := (hab 1 (by decide)).2; have := hu 1 (by decide)
      refine h.trans (max_le ?_ (by norm_num)); nlinarith
  refine ⟨target_le_two G F.data r i (by norm_num) (by nlinarith), fun h0 ↦ ?_, fun h5 hoth ↦ ?_⟩
  · apply le_antisymm _ (by rw [form_target G F.data]; exact le_max_right _ _)
    apply target_le_two G F.data r i le_rfl
    have hJ : G.J r i ≤ 928 / 10000 := by
      rcases fin_lt_two hi with rfl | rfl
      · apply (hab 0 (by decide)).2.trans; rw [h0]; apply max_le _ (by norm_num); nlinarith
      · apply (hab 1 (by decide)).2.trans; rw [h0]; apply max_le _ (by norm_num); nlinarith
    nlinarith [hJ0 i]
  · have hs : G.J r 2 + G.J r 3 + G.J r 4 + G.J r 5 ≤ 64 / 1000 := by
      linarith [hside 2 (by decide), hside 3 (by decide), hside 4 (by decide), hside 5 (by decide)]
    rcases fin_lt_two hi with rfl | rfl
    · obtain ⟨hu1, hx1'⟩ := hoth 1 (by decide) (by decide)
      have hlo := (hab 0 (by decide)).1
      have hJ1 : G.J r 1 ≤ 19 / 1000 := by
        apply (hab 1 (by decide)).2.trans; rw [hu1]; apply max_le _ (by norm_num); nlinarith
      rw [h5] at hlo
      exact target_ge_two G F.data r 0 (a := 19 / 1000) (s := 64 / 1000) (by norm_num) (by linarith) hs
        (by nlinarith)
    · obtain ⟨hu0, hx0'⟩ := hoth 0 (by decide) (by decide)
      have hlo := (hab 1 (by decide)).1
      have hJ0' : G.J r 0 ≤ 19 / 1000 := by
        apply (hab 0 (by decide)).2.trans; rw [hu0]; apply max_le _ (by norm_num); nlinarith
      rw [h5] at hlo
      exact target_ge_two G F.data r 1 (a := 19 / 1000) (s := 64 / 1000) (by norm_num) (by linarith) hs
        (by nlinarith)

theorem letter_val (c : Fin 2) : (letter c).val = c.val := rfl

theorem letter_cases {k : Fin 6} (hk : k.val < 2) : ∃ c : Fin 2, k = letter c :=
  ⟨⟨k.val, hk⟩, Fin.ext rfl⟩

theorem exp_neg_370 : Real.exp (-100 * (37 / 10 : ℝ)) ≤ 5 / 100000 :=
  (Real.exp_le_exp.mpr (by norm_num)).trans exp_neg_ten

include F in
/-- The naive reads: below awareness for the empty word; for a nonempty word, above `.158` for
its last letter and below `.0013` for the other. -/
theorem naive_reads :
    (w.1.val = 0 → ∀ c : Fin 2, G.x (readTime w) (letter c) < 1 / 20) ∧
    (∀ hk : w.1.val ≠ 0, ∀ c : Fin 2,
      (c = w.2 ⟨w.1.val - 1, by omega⟩ → 1 / 20 ≤ G.x (readTime w) (letter c)) ∧
      (c ≠ w.2 ⟨w.1.val - 1, by omega⟩ → G.x (readTime w) (letter c) < 1 / 20)) := by
  have QE := naive_entry G F
  have hH : (140183 / 10 : ℝ) ∈ Icc (14010 : ℝ) (140183 / 10) := ⟨by norm_num, le_rfl⟩
  have RQ := query_box G F.data F.reads F.start F.cell F.tube F.side QE (τ := 1 / 4) (X := 3 / 10)
    (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num [qcb])
    (fun t ht R r hr i hi ↦ (naive_targets G F ht R ⟨hr.1.le, hr.2.le⟩ i hi).1.trans (by norm_num))
  have hT (r : ℝ) (hr : r ∈ Icc (14010 : ℝ) (140183 / 10)) (i : Fin 6) (hi : i.val < 2) :=
    naive_targets G F hH RQ hr i hi
  have hx (s : ℝ) (k : Fin 6) : 0 ≤ G.x s k := (G.realPath s).property.1 k
  refine ⟨fun hk c ↦ ?_, fun hk c ↦ ?_⟩
  · rw [read_empty w hk]; have := QE.act0 (letter c) c.isLt; linarith
  set j : Fin w.1.val := ⟨w.1.val - 1, by omega⟩ with hj
  have hrange := aperture_range w j
  set a := aperture j.val with ha
  rw [read_last w hk]
  change (c = w.2 j → 1 / 20 ≤ G.x (a + 3 / 10) (letter c)) ∧ (c ≠ w.2 j → G.x (a + 3 / 10) (letter c) < 1 / 20)
  have hjv : j.val = w.1.val - 1 := rfl
  -- the state when the last letter begins
  have hstart (k : Fin 6) (hk2 : k.val < 2) : G.x a k ≤ 9 / 10000 := by
    by_cases h1 : w.1.val = 1
    · have : a = 14010 := by rw [ha, hjv, h1]; simp [aperture, ready]
      rw [this]; linarith [QE.act0 k hk2]
    · have hk2' : 2 ≤ w.1.val := by omega
      have hg := gap_aperture w hk2'
      rw [← hjv, ← ha] at hg
      have hg0 : 14010 ≤ aperture (w.1.val - 2) := by
        unfold aperture ready; have : (0 : ℝ) ≤ ((w.1.val - 2 : ℕ) : ℝ) := Nat.cast_nonneg _; linarith
      have hup := late_upper G F.data F.cell k (c := aperture (w.1.val - 2) + 3 / 10) (t := a) (h := 0)
        (by linarith) (by linarith) (by linarith [hrange.2])
        (fun r hr ↦ by
          have hrI : r ∈ Icc (14010 : ℝ) (140183 / 10) := ⟨by linarith [hr.1], by linarith [hr.2, hrange.2]⟩
          have hzero : G.input r k = 0 := by
            rw [F.query_input hrI k]
            exact word_gap w hk2' ⟨hr.1, by rw [← hjv, ← ha]; exact hr.2⟩ k
          rw [(hT r hrI k hk2).2.1 hzero])
      have hxg := RQ.act (aperture (w.1.val - 2) + 3 / 10) ⟨by linarith, by linarith [hrange.2]⟩ k hk2
      have he : Real.exp (-100 * (a - (aperture (w.1.val - 2) + 3 / 10))) ≤ 5 / 100000 := by
        rw [show a - (aperture (w.1.val - 2) + 3 / 10) = 37 / 10 by linarith]; exact exp_neg_370
      nlinarith [mul_le_mul he hxg (hx _ k) (by norm_num)]
  have hcue (r : ℝ) (hr : r ∈ Icc a (a + 3 / 10)) (d : Fin 2) :
      G.input r (letter d) = if d = w.2 j then 1 / 2 else 0 := by
    rw [F.query_input ⟨by linarith [hrange.1, hr.1], by linarith [hrange.2, hr.2]⟩ (letter d)]
    exact word_cue w j hr d
  -- the other letter stays below `.0013` through the last aperture
  have hother (d : Fin 2) (hd : d ≠ w.2 j) (t : ℝ) (ht : t ∈ Icc a (a + 3 / 10)) : G.x t (letter d) ≤ 13 / 10000 := by
    have hup := late_upper G F.data F.cell (letter d) (c := a) (t := t) (h := 0) (by linarith [hrange.1]) ht.1
      (by linarith [ht.2, hrange.2])
      (fun r hr ↦ by
        have hin := hcue r ⟨hr.1.le, hr.2.le.trans ht.2⟩ d
        rw [ite_eq_right hd] at hin
        rw [(hT r ⟨by linarith [hrange.1, hr.1], by linarith [hr.2, ht.2, hrange.2]⟩ (letter d) d.isLt).2.1 hin])
    have := hstart (letter d) d.isLt
    have hE1 : Real.exp (-100 * (t - a)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
    nlinarith [mul_le_mul_of_nonneg_right hE1 (hx a (letter d)), Real.exp_pos (-100 * (t - a))]
  constructor
  · intro hc
    have hlow := late_lower G F.data F.cell (letter c) (c := a) (t := a + 3 / 10) (z := 16 / 100)
      (by linarith [hrange.1]) (by linarith) (by linarith [hrange.2]) (by norm_num) (by norm_num)
      (fun r hr ↦ by
        have hrI : r ∈ Icc (14010 : ℝ) (140183 / 10) := ⟨by linarith [hrange.1, hr.1], by linarith [hr.2, hrange.2]⟩
        have hT' := hT r hrI (letter c) c.isLt
        refine ⟨hT'.2.2 (by rw [hcue r ⟨hr.1.le, hr.2⟩ c, ite_eq_left hc]) (fun k hk hne ↦ ?_), hT'.1.trans (by norm_num)⟩
        obtain ⟨d, rfl⟩ := letter_cases hk
        have hd : d ≠ w.2 j := fun h ↦ hne (by rw [h, hc])
        exact ⟨by rw [hcue r ⟨hr.1.le, hr.2⟩ d, ite_eq_right hd], (hother d hd r ⟨hr.1.le, hr.2⟩).trans (by norm_num)⟩)
    linarith
  · intro hc
    have := hother c hc (a + 3 / 10) ⟨by linarith, le_rfl⟩
    linarith
end
end MindFormal.A705SupportPrograms.Shared
