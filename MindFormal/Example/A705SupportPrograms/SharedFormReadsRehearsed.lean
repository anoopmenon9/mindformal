import MindFormal.Example.A705SupportPrograms.SharedFormReadsNaive

set_option linter.style.header false
set_option linter.style.longLine false

/-! 06.14's rehearsed queries: the presented letter's activity exceeds `.158` at the read and the
other letter's stays below `.0425`; the empty word's reads are below awareness. -/
namespace MindFormal.A705SupportPrograms.Shared
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
open A617PaperConsumers.Formation (Word ready horizon wordInput readTime aperture letter)
attribute [local instance] Classical.decEq Classical.propDecidable

theorem target_le_pair (G : PhysicalGlobalData 6 2 Unit Unit)
    (hdata : G.data = canonicalPresenceData (mind amplitude).drift) (r : ℝ) (i : Fin 6) {z : ℝ} (hz : 0 ≤ z)
    (hcond : G.J r i ≤ (1 / 10 + z) * (1 + G.J r 0 + G.J r 1)) : G.target i r ≤ z := by
  have hJ0 (k : Fin 6) : 0 ≤ G.J r k := G.data.transform.nonneg _
  rw [form_target G hdata]
  apply (A617PaperConsumers.full_target_le (G.J r) (by norm_num) (fun k ↦ hJ0 k) hz i).mpr
  rw [pool_ab]
  nlinarith [hJ0 2, hJ0 3, hJ0 4, hJ0 5]

theorem fin2_other {d c e : Fin 2} (hd : d ≠ e) (hc : c ≠ e) : d = c := by
  apply Fin.ext
  have h1 : d.val ≠ e.val := fun h ↦ hd (Fin.ext h)
  have h2 : c.val ≠ e.val := fun h ↦ hc (Fin.ext h)
  have := d.isLt; have := c.isLt; have := e.isLt
  omega

variable (G : PhysicalGlobalData 6 2 Unit Unit) {w : Word} (F : FormRun G 2 w)

include F in
/-- The rehearsed entry at `T₀`. -/
theorem rehearsed_entry : QueryEntry G (291 / 1000) := by
  have R := final_box G F.data F.reads F.start F.cell F.tube F.side (F.strong (by decide)) F.pause F.weak F.final_quiet
  have ht : (14010 : ℝ) ∈ Icc (14000 : ℝ) 14010 := ⟨by norm_num, le_rfl⟩
  obtain ⟨-, -, hsidex, htr⟩ := final_side G F.data F.reads F.start F.cell F.tube F.side (F.strong (by decide)) F.pause
    F.weak ht R
  have h14 : (14010 : ℝ) ∈ Icc (14000 : ℝ) 14010 := ht
  have hz : zAct ≤ 52 / 10 ^ 8 := by norm_num [zAct]
  refine ⟨fun r hr i hi ↦ (hsidex r hr i hi).1.trans (by linarith), fun i j ↦ ?_, fun i j hi hj ↦ ?_,
    fun i j hi hC ↦ ?_, fun j hj ↦ ?_,
    fun i hi ↦ final_end G F.data F.reads F.start F.cell F.tube F.side (F.strong (by decide)) F.pause F.weak F.final_quiet i hi,
    fun i hi ↦ hsidex 14010 ⟨by norm_num, le_rfl⟩ i hi, fun i hi ↦ htr 14010 ⟨by norm_num, le_rfl⟩ i hi,
    fun s hs i _ ↦ ?_⟩
  · have hl := (finalLow_ge i j).trans (R.lower 14010 h14 i j)
    have hu : G.W 14010 i j ≤ 291 / 1000 := (R.upper 14010 h14 i j).trans (by unfold finalCap; split_ifs <;> norm_num)
    rw [abs_le]; constructor <;> linarith
  · have hl := R.lower 14010 h14 i j; have hu := R.upper 14010 h14 i j
    unfold finalLow at hl; unfold finalCap at hu
    rw [ite_eq_left ⟨hi, hj⟩] at hl hu
    rw [abs_le]; constructor <;> linarith
  · have hu := R.upper 14010 h14 i j
    unfold finalCap at hu
    rwa [ite_eq_right (by omega), ite_eq_right hC] at hu
  · have hu := R.upper 14010 h14 2 j
    unfold finalCap at hu
    rwa [ite_eq_right (by omega), ite_eq_left ⟨rfl, hj⟩] at hu
  · rw [F.query_input hs i]; exact word_input_values w s i

include F in
/-- The rehearsed targets during the queries. -/
theorem rehearsed_targets {t : ℝ} (ht : t ∈ Icc (14010 : ℝ) (140183 / 10)) (R : QueryBox G (3 / 100) (35 / 100) t)
    {r : ℝ} (hr : r ∈ Icc 14010 t) (i : Fin 6) (hi : i.val < 2) :
    G.target i r ≤ 349 / 1000 ∧
    (G.input r 0 = 0 → G.input r 1 = 0 → G.target i r ≤ 96 / 1000) ∧
    (G.input r 0 = 0 → G.input r 1 = 0 → G.x r 0 + G.x r 1 ≤ 2 / 10 → G.target i r = 0) ∧
    (G.input r i = 0 → (∀ k : Fin 6, k.val < 2 → k ≠ i → G.input r k = 1 / 2) → G.target i r ≤ 42 / 1000) ∧
    (G.input r i = 1 / 2 → (∀ k : Fin 6, k.val < 2 → k ≠ i → G.input r k = 0) → 16 / 100 ≤ G.target i r) := by
  have QE := rehearsed_entry G F
  obtain ⟨hab, hside⟩ := query_loads G F.data F.reads F.start F.cell F.tube F.side QE (by norm_num) ht R hr
  have hx (k : Fin 6) : 0 ≤ G.x r k := (G.realPath r).property.1 k
  have hJ0 (k : Fin 6) : 0 ≤ G.J r k := G.data.transform.nonneg _
  have hblk (k l : Fin 6) (hk : k.val < 2) (hl : l.val < 2) : -(304 / 10000) ≤ G.W r k l ∧ G.W r k l ≤ 321 / 1000 := by
    have h1 := R.rel r hr k l; unfold qtol at h1; rw [ite_eq_left ⟨hk, hl⟩] at h1
    have h2 := abs_le.mp (QE.block k l hk hl)
    have hl0 := R.act r hr
    have : -(4 / 10000) ≤ G.W 14010 k l := by
      have R' := final_box G F.data F.reads F.start F.cell F.tube F.side (F.strong (by decide)) F.pause F.weak F.final_quiet
      have := R'.lower 14010 ⟨by norm_num, le_rfl⟩ k l; unfold finalLow at this; rwa [ite_eq_left ⟨hk, hl⟩] at this
    constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2]
  have hx0 := R.act r hr 0 (by decide); have hx1 := R.act r hr 1 (by decide)
  have hprod (k : Fin 6) (hk : k.val < 2) :
      -(304 / 10000) * (G.x r 0 + G.x r 1) ≤ G.W r k 0 * G.x r 0 + G.W r k 1 * G.x r 1 ∧
        G.W r k 0 * G.x r 0 + G.W r k 1 * G.x r 1 ≤ 321 / 1000 * (G.x r 0 + G.x r 1) := by
    have b0 := hblk k 0 hk (by decide); have b1 := hblk k 1 hk (by decide)
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right b0.1 (hx 0), mul_le_mul_of_nonneg_right b0.2 (hx 0),
      mul_le_mul_of_nonneg_right b1.1 (hx 1), mul_le_mul_of_nonneg_right b1.2 (hx 1)]
  have hu (k : Fin 6) (hk : k.val < 2) : G.input r k ≤ 1 / 2 := by
    rcases QE.input r ⟨hr.1, hr.2.trans ht.2⟩ k hk with h | h <;> rw [h]
    norm_num
  have hJup (k : Fin 6) (hk : k.val < 2) : G.J r k ≤ G.input r k + 175 / 10000 + 321 / 1000 * (G.x r 0 + G.x r 1) :=
    (hab k hk).2.trans (max_le (by linarith [(hprod k hk).2]) (by
      have := hprod k hk; have : 0 ≤ G.input r k := by rcases QE.input r ⟨hr.1, hr.2.trans ht.2⟩ k hk with h | h <;> rw [h]; norm_num
      nlinarith [hx 0, hx 1]))
  have hJlo (k : Fin 6) (hk : k.val < 2) : G.input r k - 304 / 10000 * (G.x r 0 + G.x r 1) - 7 / 1000 ≤ G.J r k := by
    have := (hab k hk).1; have := (hprod k hk).1; linarith
  have hs : G.J r 2 + G.J r 3 + G.J r 4 + G.J r 5 ≤ 64 / 1000 := by
    linarith [hside 2 (by decide), hside 3 (by decide), hside 4 (by decide), hside 5 (by decide)]
  refine ⟨?_, fun h0 h1 ↦ ?_, fun h0 h1 hS ↦ ?_, fun hi0 hoth ↦ ?_, fun hi5 hoth ↦ ?_⟩
  · apply target_le_two G F.data r i (by norm_num)
    have := hJup i hi; have := hu i hi; nlinarith [hJ0 i]
  · apply target_le_two G F.data r i (by norm_num)
    have hJ := hJup i hi
    have h' : G.input r i = 0 := by rcases fin_lt_two hi with rfl | rfl <;> assumption
    rw [h'] at hJ; nlinarith [hJ0 i]
  · apply le_antisymm _ (by rw [form_target G F.data]; exact le_max_right _ _)
    apply target_le_two G F.data r i le_rfl
    have hJ := hJup i hi
    have h' : G.input r i = 0 := by rcases fin_lt_two hi with rfl | rfl <;> assumption
    rw [h'] at hJ; nlinarith [hJ0 i]
  · apply target_le_pair G F.data r i (by norm_num)
    have hJ := hJup i hi
    rw [hi0] at hJ
    rcases fin_lt_two hi with rfl | rfl
    · have hk := hJlo 1 (by decide); rw [hoth 1 (by decide) (by decide)] at hk
      nlinarith [hJ0 0]
    · have hk := hJlo 0 (by decide); rw [hoth 0 (by decide) (by decide)] at hk
      nlinarith [hJ0 1]
  · have hJ := hJlo i hi
    rw [hi5] at hJ
    rcases fin_lt_two hi with rfl | rfl
    · have hk := hJup 1 (by decide); rw [hoth 1 (by decide) (by decide)] at hk
      exact target_ge_two G F.data r 0 (a := 2422 / 10000) (s := 64 / 1000) (by norm_num) (by linarith) hs (by nlinarith)
    · have hk := hJup 0 (by decide); rw [hoth 0 (by decide) (by decide)] at hk
      exact target_ge_two G F.data r 1 (a := 2422 / 10000) (s := 64 / 1000) (by norm_num) (by linarith) hs (by nlinarith)

include F in
/-- The rehearsed reads: below awareness for the empty word; for a nonempty word, above `.158`
for its last letter and below `.0425` for the other. -/
theorem rehearsed_reads :
    (w.1.val = 0 → ∀ c : Fin 2, G.x (readTime w) (letter c) < 1 / 20) ∧
    (∀ hk : w.1.val ≠ 0, ∀ c : Fin 2,
      (c = w.2 ⟨w.1.val - 1, by omega⟩ → 1 / 20 ≤ G.x (readTime w) (letter c)) ∧
      (c ≠ w.2 ⟨w.1.val - 1, by omega⟩ → G.x (readTime w) (letter c) < 1 / 20)) := by
  have QE := rehearsed_entry G F
  have hH : (140183 / 10 : ℝ) ∈ Icc (14010 : ℝ) (140183 / 10) := ⟨by norm_num, le_rfl⟩
  have RQ := query_box G F.data F.reads F.start F.cell F.tube F.side QE (τ := 3 / 100) (X := 35 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [qcb])
    (fun t ht R r hr i hi ↦ (rehearsed_targets G F ht R ⟨hr.1.le, hr.2.le⟩ i hi).1.trans (by norm_num))
  have hT (r : ℝ) (hr : r ∈ Icc (14010 : ℝ) (140183 / 10)) (i : Fin 6) (hi : i.val < 2) :=
    rehearsed_targets G F hH RQ hr i hi
  have hx (s : ℝ) (k : Fin 6) : 0 ≤ G.x s k := (G.realPath s).property.1 k
  have he10 := exp_neg_ten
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
      set g0 := aperture (w.1.val - 2) + 3 / 10 with hg0def
      have hzero (r : ℝ) (hr : r ∈ Ioo g0 a) (l : Fin 6) : G.input r l = 0 := by
        rw [F.query_input ⟨by linarith [hr.1], by linarith [hr.2, hrange.2]⟩ l]
        exact word_gap w hk2' ⟨hr.1, by rw [← hjv, ← ha]; exact hr.2⟩ l
      -- after a tenth of a second both activities are below `.0965`
      have hmid (r : ℝ) (hr : r ∈ Icc (g0 + 1 / 10) a) (l : Fin 6) (hl : l.val < 2) : G.x r l ≤ 965 / 10000 := by
        have hup := late_upper G F.data F.cell l (c := g0) (t := r) (h := 96 / 1000) (by linarith) (by linarith [hr.1])
          (by linarith [hr.2, hrange.2])
          (fun q hq ↦ (hT q ⟨by linarith [hq.1], by linarith [hq.2, hr.2, hrange.2]⟩ l hl).2.1
            (hzero q ⟨hq.1, hq.2.trans_le hr.2⟩ 0) (hzero q ⟨hq.1, hq.2.trans_le hr.2⟩ 1))
        have hxg := RQ.act g0 ⟨by linarith, by linarith [hrange.2]⟩ l hl
        have he : Real.exp (-100 * (r - g0)) ≤ 5 / 100000 :=
          (Real.exp_le_exp.mpr (by linarith [hr.1])).trans he10
        have hE0 := Real.exp_pos (-100 * (r - g0))
        nlinarith [mul_le_mul he hxg (hx g0 l) (by norm_num)]
      have hup := late_upper G F.data F.cell k (c := g0 + 1 / 10) (t := a) (h := 0) (by linarith) (by linarith)
        (by linarith [hrange.2])
        (fun q hq ↦ by
          have hq' : q ∈ Icc (14010 : ℝ) (140183 / 10) := ⟨by linarith [hq.1], by linarith [hq.2, hrange.2]⟩
          rw [(hT q hq' k hk2).2.2.1 (hzero q ⟨by linarith [hq.1], hq.2⟩ 0) (hzero q ⟨by linarith [hq.1], hq.2⟩ 1)
            (by linarith [hmid q ⟨hq.1.le, hq.2.le⟩ 0 (by decide), hmid q ⟨hq.1.le, hq.2.le⟩ 1 (by decide)])])
      have hxm := hmid (g0 + 1 / 10) ⟨le_rfl, by linarith⟩ k hk2
      have he : Real.exp (-100 * (a - (g0 + 1 / 10))) ≤ 5 / 100000 :=
        (Real.exp_le_exp.mpr (by linarith)).trans he10
      nlinarith [mul_le_mul he hxm (hx _ k) (by norm_num)]
  have hcue (r : ℝ) (hr : r ∈ Icc a (a + 3 / 10)) (d : Fin 2) :
      G.input r (letter d) = if d = w.2 j then 1 / 2 else 0 := by
    rw [F.query_input ⟨by linarith [hrange.1, hr.1], by linarith [hrange.2, hr.2]⟩ (letter d)]
    exact word_cue w j hr d
  constructor
  · intro hc
    have hlow := late_lower G F.data F.cell (letter c) (c := a) (t := a + 3 / 10) (z := 16 / 100)
      (by linarith [hrange.1]) (by linarith) (by linarith [hrange.2]) (by norm_num) (by norm_num)
      (fun r hr ↦ by
        have hrI : r ∈ Icc (14010 : ℝ) (140183 / 10) := ⟨by linarith [hrange.1, hr.1], by linarith [hr.2, hrange.2]⟩
        have hT' := hT r hrI (letter c) c.isLt
        refine ⟨hT'.2.2.2.2 (by rw [hcue r ⟨hr.1.le, hr.2⟩ c, ite_eq_left hc]) (fun k hk hne ↦ ?_), hT'.1.trans (by norm_num)⟩
        obtain ⟨d, rfl⟩ := letter_cases hk
        have hd : d ≠ w.2 j := fun h ↦ hne (by rw [h, hc])
        rw [hcue r ⟨hr.1.le, hr.2⟩ d, ite_eq_right hd])
    linarith
  · intro hc
    have hup := late_upper G F.data F.cell (letter c) (c := a) (t := a + 3 / 10) (h := 42 / 1000) (by linarith [hrange.1])
      (by linarith) (by linarith [hrange.2])
      (fun r hr ↦ by
        have hrI : r ∈ Icc (14010 : ℝ) (140183 / 10) := ⟨by linarith [hrange.1, hr.1], by linarith [hr.2, hrange.2]⟩
        refine (hT r hrI (letter c) c.isLt).2.2.2.1 (by rw [hcue r ⟨hr.1.le, hr.2.le⟩ c, ite_eq_right hc]) (fun k hk hne ↦ ?_)
        obtain ⟨d, rfl⟩ := letter_cases hk
        have hd : d = w.2 j := by
          by_contra hd'
          exact hne (by rw [fin2_other hd' hc])
        rw [hcue r ⟨hr.1.le, hr.2.le⟩ d, ite_eq_left hd])
    have := hstart (letter c) c.isLt
    have hE1 : Real.exp (-100 * (a + 3 / 10 - a)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hE0 := Real.exp_pos (-100 * (a + 3 / 10 - a))
    nlinarith [mul_le_mul_of_nonneg_left this hE0.le]

end
end MindFormal.A705SupportPrograms.Shared
