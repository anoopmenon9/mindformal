import MindFormal.Example.A705SupportPrograms.SharedFormStrongClosure

set_option linter.style.header false
set_option linter.style.longLine false

/-! The strong pairing's contraction: Equation II's scalar contraction toward
`r_j(1 + E_i/(99 x_i))` puts the `A`/`B` block in `[1.18, 1.71]` from time 2000 and in
`[1.374, 1.42]` at time 4000, with `A`, `B` activities in `[.395, .401]`. -/
namespace MindFormal.A705SupportPrograms.Shared
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem exp_neg_seven : Real.exp (-7) ≤ 92 / 100000 := by
  have h := pow_le_pow_left₀ (Real.exp_pos (-1)).le exp_neg_one_le 7
  have he : Real.exp (-7) = Real.exp (-1) ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
  rw [he]; exact h.trans (by norm_num)

theorem exp_neg_ten : Real.exp (-10) ≤ 5 / 100000 := by
  have h := pow_le_pow_left₀ (Real.exp_pos (-1)).le exp_neg_one_le 10
  have he : Real.exp (-10) = Real.exp (-1) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
  rw [he]; exact h.trans (by norm_num)

variable (G : PhysicalGlobalData 6 2 Unit Unit)
  (hdata : G.data = canonicalPresenceData (mind amplitude).drift)
  (hreads : G.reads = (mind amplitude).reads)
  (hstart : G.state 0 = (A617PaperConsumers.Formation.start : PhysicalState 6 2 Unit Unit).val)
  (hcell : ∀ k < cellCount, ∀ r ∈ Icc ((k : ℝ) / 100) ((k + 1 : ℝ) / 100), ∀ i : Fin 6,
    |G.driver r.toNNReal (actRow i) - G.driver ((k : ℝ) / 100).toNNReal (actRow i)| ≤ 5 / 10 ^ 8)
  (htube : ∀ r ∈ Icc (0 : ℝ) (140183 / 10), ∀ d : RelVal, |G.driver r.toNNReal (relValRow d)| ≤ 1 / 20000)
  (hside : ∀ s ∈ Icc (0 : ℝ) (140183 / 10), ∀ i : Fin 6, 2 ≤ i.val → G.input s i = 0)
  (hin : ∀ s ∈ Icc (0 : ℝ) 4000, G.input s 0 = 100 ∧ G.input s 1 = 100)

include htube in
theorem relation_increment {a s : ℝ} (ha : 0 ≤ a) (has : a ≤ s) (hs : s ≤ 140183 / 10) (i j : Fin 6) :
    |G.driver s.toNNReal (.inl (i, j)) - G.driver a.toNNReal (.inl (i, j))| ≤ 1 / 10000 := by
  have h1 := htube s ⟨ha.trans has, hs⟩ (.inl (i, j))
  have h2 := htube a ⟨ha, has.trans hs⟩ (.inl (i, j))
  calc _ ≤ |G.driver s.toNNReal (.inl (i, j))| + |G.driver a.toNNReal (.inl (i, j))| := abs_sub _ _
    _ ≤ _ := by change |G.driver s.toNNReal (relValRow (.inl (i, j)))| + |G.driver a.toNNReal (relValRow (.inl (i, j)))| ≤ _
                linarith

include hdata in
/-- The contraction band from bounds on the error, the receiving activity and the sender's trace. -/
theorem band_of_bounds {i j : Fin 6} {s lo hi el eh xl xh rl rh : ℝ} (hxl : 0 < xl)
    (hE : el ≤ actualError G i s ∧ actualError G i s ≤ eh) (hx : xl ≤ G.x s i ∧ G.x s i ≤ xh)
    (hr : rl ≤ G.r s j () ∧ G.r s j () ≤ rh) (hrl : 0 ≤ rl) (hel : 0 ≤ el)
    (hlo : lo ≤ rl * (1 + el / (99 * xh))) (hhi : rh * (1 + eh / (99 * xl)) ≤ hi) :
    ProjectedHistory.loss G i s * lo ≤ A617PaperConsumers.receivingForcing G i j s ∧
      A617PaperConsumers.receivingForcing G i j s ≤ ProjectedHistory.loss G i s * hi := by
  rw [form_loss G hdata, form_forcing G hdata]
  have hxp : 0 < G.x s i := lt_of_lt_of_le hxl hx.1
  have hxh : 0 < xh := lt_of_lt_of_le hxp hx.2
  -- r_j (1 + E/(99x)) between the bounds
  have hq : rl * (1 + el / (99 * xh)) ≤ G.r s j () * (1 + actualError G i s / (99 * G.x s i)) := by
    apply mul_le_mul hr.1 _ (by positivity) (hrl.trans hr.1)
    have : el / (99 * xh) ≤ actualError G i s / (99 * G.x s i) := by
      apply div_le_div₀ (hel.trans hE.1) hE.1 (by positivity)
      nlinarith [hx.2]
    linarith
  have hq2 : G.r s j () * (1 + actualError G i s / (99 * G.x s i)) ≤ rh * (1 + eh / (99 * xl)) := by
    apply mul_le_mul hr.2 _ (by have := div_nonneg (hel.trans hE.1) (show 0 ≤ 99 * G.x s i by positivity); linarith)
      (hrl.trans (hr.1.trans hr.2))
    have : actualError G i s / (99 * G.x s i) ≤ eh / (99 * xl) := by
      apply div_le_div₀ (hel.trans (hE.1.trans hE.2)) hE.2 (by positivity)
      nlinarith [hx.1]
    linarith
  have hid : (1 / 100) * ((1 / 100) * actualError G i s + (99 / 100) * G.x s i) * G.r s j () =
      (1 / 100) * ((99 / 100) * G.x s i) * (G.r s j () * (1 + actualError G i s / (99 * G.x s i))) := by
    field_simp
    ring
  rw [hid]
  have hl0 : 0 ≤ (1 / 100) * ((99 / 100) * G.x s i) := by positivity
  exact ⟨mul_le_mul_of_nonneg_left (hlo.trans hq) hl0, mul_le_mul_of_nonneg_left (hq2.trans hhi) hl0⟩

theorem retention_bound {μ : ℝ → ℝ} {t c : ℝ} (ht : 0 ≤ t) (hμ : IntervalIntegrable μ volume 0 t)
    (hc : ∀ s ∈ Icc 0 t, c ≤ μ s) (hct : 7 ≤ c * t) :
    0 ≤ doseRetention μ t ∧ doseRetention μ t ≤ 92 / 100000 := by
  refine ⟨(Real.exp_pos _).le, ?_⟩
  have h := A617PaperConsumers.retention_le_exp ht hμ hc
  refine h.trans ((Real.exp_le_exp.mpr ?_).trans exp_neg_seven)
  linarith

theorem loss_integrable_shift (i : Fin 6) {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    IntervalIntegrable (fun s ↦ ProjectedHistory.loss G i (a + s)) volume 0 t :=
  A617PaperConsumers.shifted_integrable ha ht _ (ProjectedHistory.loss_integrable G i (add_nonneg ha ht))

set_option maxHeartbeats 1000000 in
-- The six-content case expansions of the prediction bounds are long linear arithmetic.
include hdata hreads hstart hcell htube hside hin in
/-- The strong pairing's end state: the `A`/`B` block in `[1.374, 1.42]`, activities in `[.395, .401]`,
traces in `[.3949, .4011]`. -/
theorem strong_end :
    (∀ i j : Fin 6, i.val < 2 → j.val < 2 → 1374 / 1000 ≤ G.W 4000 i j ∧ G.W 4000 i j ≤ 142 / 100) ∧
    (∀ i : Fin 6, i.val < 2 → 395 / 1000 ≤ G.x 4000 i ∧ G.x 4000 i ≤ 401 / 1000) ∧
    (∀ i : Fin 6, i.val < 2 → 3949 / 10000 ≤ G.r 4000 i () ∧ G.r 4000 i () ≤ 4011 / 10000) := by
  have R := strong_box G hdata hreads hstart hcell htube hside hin
  have h4 : (4000 : ℝ) ∈ Icc (0 : ℝ) 4000 := ⟨by norm_num, le_rfl⟩
  obtain ⟨-, -, hsidex, hJ, -⟩ := strong_facts G hdata hreads hstart hcell htube hside hin h4 R
  have hz := zAct_pos
  have hz' : zAct ≤ 1 / 10 ^ 6 := by norm_num [zAct]
  have hrate : G.data.rate () = 10 := (physical_constants G hdata).2.2.2.1
  have hβ : (0 : ℝ) ≤ G.data.β := by rw [(physical_constants G hdata).2.2.2.2]; norm_num
  have hgain (s : ℝ) : 0 ≤ G.gain s := by
    change 0 ≤ actualGain G s; rw [form_gain G hdata]; norm_num
  have hx0 s (k : Fin 6) : 0 ≤ G.x s k := (G.realPath s).property.1 k
  have hr0 s (k : Fin 6) : 0 ≤ G.r s k () := (G.realPath s).property.2 k ()
  have hfloor (s : ℝ) (hs : s ∈ Icc 1 4000) (i : Fin 6) (hi : i.val < 2) :=
    strong_floor G hdata hreads hstart hcell htube hside hin h4 R hs i hi
  have hact (s : ℝ) (hs : s ∈ Icc 0 4000) (i : Fin 6) (hi : i.val < 2) := R.act s hs i hi
  have herr (s : ℝ) (hs : s ∈ Icc 0 4000) (k : Fin 6) := strong_errors G hdata hreads hstart hcell htube hside hin h4 R hs k
  -- traces from the second second
  have htr (s : ℝ) (hs : s ∈ Icc 2 4000) (j : Fin 6) (hj : j.val < 2) : 377 / 1000 ≤ G.r s j () ∧ G.r s j () ≤ 45 / 100 := by
    refine ⟨?_, strong_traces G hstart R ⟨by linarith [hs.1], hs.2⟩ j hj⟩
    have h := (A695LogicPaper.TC7.native_trace_from_bounds G j () (a := 1) (t := s - 1) (by norm_num) (by linarith [hs.1])
      (by rw [hrate]; norm_num) (fun q hq ↦ ⟨hfloor q ⟨hq.1, by linarith [hq.2, hs.2]⟩ j hj,
        hact q ⟨by linarith [hq.1], by linarith [hq.2, hs.2]⟩ j hj⟩)).1
    rw [hrate, show (1 : ℝ) + (s - 1) = s by ring] at h
    have he : Real.exp (-10 * (s - 1)) ≤ Real.exp (-10) := Real.exp_le_exp.mpr (by linarith [hs.1])
    have hr1 : 0 ≤ mindTrace (G.state 1) j () := hr0 1 j
    have hp := Real.exp_pos (-10 * (s - 1))
    change _ ≤ G.r s j () at h
    nlinarith [exp_neg_ten, mul_nonneg hr1 hp.le]
  -- the first band on [2, 4000]
  have hband1 (s : ℝ) (hs : s ∈ Icc 2 4000) (i j : Fin 6) (hi : i.val < 2) (hj : j.val < 2) :=
    band_of_bounds G hdata (s := s) (i := i) (j := j) (lo := 119 / 100) (hi := 170 / 100)
      (el := 9639 / 100) (eh := 10362 / 100) (xl := 378 / 1000) (xh := 45 / 100) (rl := 377 / 1000) (rh := 45 / 100)
      (by norm_num) ((herr s ⟨by linarith [hs.1], hs.2⟩ i).1 hi)
      ⟨hfloor s ⟨by linarith [hs.1], hs.2⟩ i hi, hact s ⟨by linarith [hs.1], hs.2⟩ i hi⟩ (htr s hs j hj)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  -- the block from 2000
  have hblock (s : ℝ) (hs : s ∈ Icc 2000 4000) (i j : Fin 6) (hi : i.val < 2) (hj : j.val < 2) :
      118 / 100 ≤ G.W s i j ∧ G.W s i j ≤ 171 / 100 := by
    have hb := A617PaperConsumers.receiving_band G i j (a := 2) (t := s - 2) (lo := 119 / 100) (hi := 170 / 100)
      (b := 1 / 10000) (by norm_num) (by linarith [hs.1]) hβ (fun q _ ↦ hgain q)
      (fun q hq ↦ relation_increment G htube (by norm_num) hq.1 (by linarith [hq.2, hs.2]) i j)
      (fun q hq ↦ (hband1 q ⟨hq.1, by linarith [hq.2, hs.2]⟩ i j hi hj).1)
      (fun q hq ↦ (hband1 q ⟨hq.1, by linarith [hq.2, hs.2]⟩ i j hi hj).2)
    simp only at hb
    rw [show (2 : ℝ) + (s - 2) = s by ring] at hb
    have hR := retention_bound (μ := fun q ↦ ProjectedHistory.loss G i (2 + q)) (t := s - 2)
      (c := (1 / 100) * ((99 / 100) * (378 / 1000))) (by linarith [hs.1])
      (loss_integrable_shift G i (by norm_num) (by linarith [hs.1]))
      (fun q hq ↦ by
        rw [form_loss G hdata]
        have := hfloor (2 + q) ⟨by linarith [hq.1], by linarith [hq.2, hs.2]⟩ i hi
        nlinarith)
      (by nlinarith [hs.1])
    have hW2 := R.absW 2 ⟨by norm_num, by norm_num⟩ i j
    have hW2' := abs_le.mp hW2
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right (show G.W 2 i j - 119 / 100 ≥ -(119 / 100 + 401 / 100) by linarith)
        hR.1, hR.2, mul_le_mul_of_nonneg_left hR.2 (show (0 : ℝ) ≤ 119 / 100 + 401 / 100 by norm_num)]
    · nlinarith [mul_le_mul_of_nonneg_left hR.2 (show (0 : ℝ) ≤ 401 / 100 - 170 / 100 by norm_num),
        mul_le_mul_of_nonneg_right (show G.W 2 i j - 170 / 100 ≤ 401 / 100 - 170 / 100 by linarith) hR.1]
  -- side raw inputs and the refined `A`/`B` raw inputs from 2000
  have hpulse (r : ℝ) (hr : r ∈ Icc 0 4000) (i : Fin 6) (hi : 2 ≤ i.val) : G.pulse r i = 0 :=
    side_pulse_zero G hreads (by norm_num) (fun q hq k hk ↦ lt_of_le_of_lt (R.quiet q hq k hk) (by norm_num)) hr i hi
  have hports (b : Fin 2) : 2 ≤ (A617PaperConsumers.Formation.port b).val := by
    simp [A617PaperConsumers.Formation.port]; omega
  have hrH (r : ℝ) (hr : r ∈ Icc 0 4000) : r ∈ Icc (0 : ℝ) (140183 / 10) := ⟨hr.1, hr.2.trans (by norm_num)⟩
  have hsideJ (r : ℝ) (hr : r ∈ Icc 0 4000) (i : Fin 6) (hi : 2 ≤ i.val) : G.J r i ≤ 1 / 50 := by
    rw [form_raw G hdata, hside r (hrH r hr) i hi, hpulse r hr i hi, drive_zero_zero, sum_six]
    have hxle (k : Fin 6) : G.x r k ≤ 1 := by
      have := (form_caps G hdata hstart hcell (hrH r hr) k).1; linarith
    have hterm (k : Fin 6) : G.W r i k * G.x r k ≤ 2 / 1000 :=
      ((term_bounds (lo := -(401 / 100)) (hi := 2 / 1000) (X := 1) (by norm_num) (by norm_num)
        ⟨(strongLow_ge i).trans (R.lower r hr i k), (R.upper r hr i k).trans (strongCap_side hi k)⟩
        ⟨hx0 r k, hxle k⟩).2).trans_eq (by norm_num)
    have := (form_caps G hdata hstart hcell (hrH r hr) i).2
    apply max_le _ (by norm_num)
    linarith [hterm 0, hterm 1, hterm 2, hterm 3, hterm 4, hterm 5]
  have hJ0 r (k : Fin 6) : 0 ≤ G.J r k := G.data.transform.nonneg _
  have hvals (r : ℝ) (hr : r ∈ Icc 0 4000) := form_values G hdata hstart hcell htube (hrH r hr)
    (fun q hq b ↦ hside q ⟨hq.1.le, hq.2.trans (hrH r hr).2⟩ _ (hports b))
  -- the refined prediction and error bounds, given activity floors `xl` on `A`, `B`
  have hpred (r : ℝ) (hr : r ∈ Icc 2000 4000) (i : Fin 6) (hi : i.val < 2) {xl xh : ℝ} (hxl : 0 ≤ xl)
      (hx : ∀ k : Fin 6, k.val < 2 → xl ≤ G.x r k ∧ G.x r k ≤ xh) :
      2 * (118 / 100 * xl) - 4 * (401 / 100 * zAct) ≤ ∑ k, G.W r i k * G.x r k ∧
        ∑ k, G.W r i k * G.x r k ≤ 2 * (171 / 100 * xh) + 4 * (2 / 1000 * zAct) := by
    have hr0' : r ∈ Icc 0 4000 := ⟨by linarith [hr.1], hr.2⟩
    have tA (k : Fin 6) (hk : k.val < 2) : 118 / 100 * xl ≤ G.W r i k * G.x r k ∧
        G.W r i k * G.x r k ≤ 171 / 100 * xh := by
      have hb := hblock r hr i k hi hk
      have hxk := hx k hk
      constructor
      · exact mul_le_mul hb.1 hxk.1 hxl (by linarith)
      · exact mul_le_mul hb.2 hxk.2 (hx0 r k) (by norm_num)
    have tS (k : Fin 6) (hk : 2 ≤ k.val) := term_bounds (by norm_num) (by norm_num)
      ⟨(strongLow_ge i).trans (R.lower r hr0' i k), (R.upper r hr0' i k).trans_eq (strongCap_AB_side hi hk)⟩
      ⟨hx0 r k, (hsidex r hr0' k hk).1⟩
    rw [sum_six]
    have a0 := tA 0 (by decide); have a1 := tA 1 (by decide)
    have a2 := tS 2 (by decide); have a3 := tS 3 (by decide); have a4 := tS 4 (by decide); have a5 := tS 5 (by decide)
    constructor <;> linarith [a0.1, a0.2, a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2]
  have hDu (r : ℝ) (hr : r ∈ Icc 0 4000) (i : Fin 6) (hi : i.val < 2) :
      100 ≤ A617PaperConsumers.Formation.drive (G.input r i) (G.pulse r i) (G.v r i) ∧
        A617PaperConsumers.Formation.drive (G.input r i) (G.pulse r i) (G.v r i) ≤ 100 + 1 / 100 + 5 / 10 ^ 6 := by
    have hu : G.input r i = 100 := by
      rcases fin_lt_two hi with rfl | rfl
      · exact (hin r hr).1
      · exact (hin r hr).2
    rw [hu]
    have hD := drive_close (u := 100) (q := G.pulse r i) (by norm_num) (G.pulse_mem r i) (G.v r i) (hvals r hr i)
    have hq : 0 ≤ G.pulse r i ∧ G.pulse r i ≤ 1 := by
      rcases G.pulse_mem r i with he | he <;> (rw [he]; norm_num)
    constructor <;> linarith [hD.1, hD.2, hq.1, hq.2]
  -- refined targets on [2000, 4000]
  have htarg2 (r : ℝ) (hr : r ∈ Icc 2000 4000) (i : Fin 6) (hi : i.val < 2) :
      3957 / 10000 ≤ G.target i r ∧ G.target i r ≤ 3992 / 10000 := by
    have hr0' : r ∈ Icc 0 4000 := ⟨by linarith [hr.1], hr.2⟩
    have hJb (k : Fin 6) (hk : k.val < 2) : 1008920 / 10000 ≤ G.J r k ∧ G.J r k ≤ 1015500 / 10000 := by
      have hp := hpred r hr k hk (xl := 378 / 1000) (xh := 45 / 100) (by norm_num)
        (fun l hl ↦ ⟨hfloor r ⟨by linarith [hr.1], hr.2⟩ l hl, hact r hr0' l hl⟩)
      have hD := hDu r hr0' k hk
      have hrk := (form_caps G hdata hstart hcell (hrH r hr0') k).2
      have hrk0 := hr0 r k
      rw [form_raw G hdata]
      constructor
      · apply le_max_of_le_left; linarith [hp.1, hD.1]
      · apply max_le _ (by norm_num); linarith [hp.2, hD.2]
    have j0 := hJb 0 (by decide); have j1 := hJb 1 (by decide)
    have s2 := hsideJ r hr0' 2 (by decide); have s3 := hsideJ r hr0' 3 (by decide)
    have s4 := hsideJ r hr0' 4 (by decide); have s5 := hsideJ r hr0' 5 (by decide)
    have n2 := hJ0 r 2; have n3 := hJ0 r 3; have n4 := hJ0 r 4; have n5 := hJ0 r 5
    rw [form_target G hdata]
    constructor
    · apply (A617PaperConsumers.full_target_ge (G.J r) (by norm_num) (hJ0 r) (by norm_num) i).mpr
      rw [A617PaperConsumers.pool_six]
      rcases fin_lt_two hi with rfl | rfl <;> linarith
    · apply (A617PaperConsumers.full_target_le (G.J r) (by norm_num) (hJ0 r) (by norm_num) i).mpr
      rw [A617PaperConsumers.pool_six]
      rcases fin_lt_two hi with rfl | rfl <;> linarith
  -- activity band from 2002
  have he10 := exp_neg_ten
  have hxb (r : ℝ) (hr : r ∈ Icc 2002 4000) (i : Fin 6) (hi : i.val < 2) :
      395 / 1000 ≤ G.x r i ∧ G.x r i ≤ 401 / 1000 := by
    have h := act_band_at G hdata hcell 200000 (t := r) (by norm_num; linarith [hr.1]) (by linarith [hr.2]) i
      (lo := 3957 / 10000) (hi := 3992 / 10000) (by norm_num) (by norm_num)
      (fun q hq ↦ htarg2 q ⟨by have := hq.1; norm_num at this; linarith, by linarith [hq.2, hr.2]⟩ i hi)
    have hx2000 := hact 2000 ⟨by norm_num, by norm_num⟩ i hi
    have hx2000' := hx0 2000 i
    norm_num at h
    have he : Real.exp (-(100 * (r - 2000))) ≤ Real.exp (-10) := Real.exp_le_exp.mpr (by linarith [hr.1])
    have hm1 : max (G.x 2000 i - 3992 / 10000) 0 ≤ 45 / 100 := max_le (by linarith) (by norm_num)
    have hm2 : max (3957 / 10000 - G.x 2000 i) 0 ≤ 3957 / 10000 := max_le (by linarith) (by norm_num)
    have hm0 : 0 ≤ max (G.x 2000 i - 3992 / 10000) 0 := le_max_right _ _
    have hm0' : 0 ≤ max (3957 / 10000 - G.x 2000 i) 0 := le_max_right _ _
    have hp := Real.exp_pos (-(100 * (r - 2000)))
    constructor
    · nlinarith [mul_le_mul hm2 he hp.le (by norm_num)]
    · nlinarith [mul_le_mul hm1 he hp.le (by norm_num)]
  -- trace band from 2003
  have hrb (r : ℝ) (hr : r ∈ Icc 2003 4000) (j : Fin 6) (hj : j.val < 2) :
      3949 / 10000 ≤ G.r r j () ∧ G.r r j () ≤ 4011 / 10000 := by
    have h := A695LogicPaper.TC7.native_trace_from_bounds G j () (a := 2002) (t := r - 2002) (by norm_num)
      (by linarith [hr.1]) (by rw [hrate]; norm_num)
      (fun q hq ↦ hxb q ⟨hq.1, by linarith [hq.2, hr.2]⟩ j hj)
    rw [hrate, show (2002 : ℝ) + (r - 2002) = r by ring] at h
    have he : Real.exp (-10 * (r - 2002)) ≤ Real.exp (-10) := Real.exp_le_exp.mpr (by linarith [hr.1])
    have hr2002 := strong_traces G hstart R (r := 2002) ⟨by norm_num, by norm_num⟩ j hj
    have hr2002' : 0 ≤ mindTrace (G.state 2002) j () := hr0 2002 j
    have hp := Real.exp_pos (-10 * (r - 2002))
    change 3949 / 10000 ≤ G.r r j () ∧ G.r r j () ≤ 4011 / 10000
    change _ ≤ G.r r j () ∧ G.r r j () ≤ _ at h
    change mindTrace (G.state 2002) j () ≤ 45 / 100 at hr2002
    constructor
    · nlinarith [mul_nonneg hr2002' hp.le, mul_le_mul_of_nonneg_left he (show (0 : ℝ) ≤ 395 / 1000 by norm_num)]
    · nlinarith [mul_le_mul (show mindTrace (G.state 2002) j () - 401 / 1000 ≤ 45 / 100 by linarith) he hp.le
        (by norm_num)]
  -- the second band and the end
  have hband2 (r : ℝ) (hr : r ∈ Icc 2003 4000) (i j : Fin 6) (hi : i.val < 2) (hj : j.val < 2) := by
    have hr0' : r ∈ Icc 0 4000 := ⟨by linarith [hr.1], hr.2⟩
    have hp := hpred r ⟨by linarith [hr.1], hr.2⟩ i hi (xl := 395 / 1000) (xh := 401 / 1000) (by norm_num)
      (fun l hl ↦ hxb r ⟨by linarith [hr.1], hr.2⟩ l hl)
    have hD := hDu r hr0' i hi
    have hE : 986285 / 10000 ≤ actualError G i r ∧ actualError G i r ≤ 990779 / 10000 := by
      rw [form_error G hdata]
      constructor <;> linarith [hp.1, hp.2, hD.1, hD.2]
    exact band_of_bounds G hdata (lo := 13759 / 10000) (hi := 14174 / 10000) (by norm_num) hE
      (hxb r ⟨by linarith [hr.1], hr.2⟩ i hi) (hrb r hr j hj) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hend (i j : Fin 6) (hi : i.val < 2) (hj : j.val < 2) :
      1374 / 1000 ≤ G.W 4000 i j ∧ G.W 4000 i j ≤ 142 / 100 := by
    have hb := A617PaperConsumers.receiving_band G i j (a := 2003) (t := 1997) (lo := 13759 / 10000)
      (hi := 14174 / 10000) (b := 1 / 10000) (by norm_num) (by norm_num) hβ (fun q _ ↦ hgain q)
      (fun q hq ↦ relation_increment G htube (by norm_num) hq.1 (by linarith [hq.2]) i j)
      (fun q hq ↦ (hband2 q ⟨hq.1, by linarith [hq.2]⟩ i j hi hj).1)
      (fun q hq ↦ (hband2 q ⟨hq.1, by linarith [hq.2]⟩ i j hi hj).2)
    simp only at hb
    rw [show (2003 : ℝ) + 1997 = 4000 by norm_num] at hb
    have hR := retention_bound (μ := fun q ↦ ProjectedHistory.loss G i (2003 + q)) (t := 1997)
      (c := (1 / 100) * ((99 / 100) * (395 / 1000))) (by norm_num)
      (loss_integrable_shift G i (by norm_num) (by norm_num))
      (fun q hq ↦ by
        rw [form_loss G hdata]
        have := (hxb (2003 + q) ⟨by linarith [hq.1], by linarith [hq.2]⟩ i hi).1
        nlinarith)
      (by norm_num)
    have hW := hblock 2003 ⟨by norm_num, by norm_num⟩ i j hi hj
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hR.2 (show (0 : ℝ) ≤ 13759 / 10000 - 118 / 100 by norm_num),
        mul_le_mul_of_nonneg_right (show G.W 2003 i j - 13759 / 10000 ≥ 118 / 100 - 13759 / 10000 by linarith) hR.1]
    · nlinarith [mul_le_mul_of_nonneg_left hR.2 (show (0 : ℝ) ≤ 171 / 100 - 14174 / 10000 by norm_num),
        mul_le_mul_of_nonneg_right (show G.W 2003 i j - 14174 / 10000 ≤ 171 / 100 - 14174 / 10000 by linarith) hR.1]
  exact ⟨hend, fun i hi ↦ hxb 4000 ⟨by norm_num, le_rfl⟩ i hi, fun i hi ↦ hrb 4000 ⟨by norm_num, le_rfl⟩ i hi⟩

end
end MindFormal.A705SupportPrograms.Shared
