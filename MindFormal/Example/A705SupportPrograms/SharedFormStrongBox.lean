import MindFormal.Example.A705SupportPrograms.SharedFormBand

set_option linter.style.header false
set_option linter.style.longLine false

/-! 06.14's strong pairing `A = B = 100` on `[0, 4000]`: the a-priori box (signed relations within
`4.01`, the side receiving rows small, the `C` row's `A`/`B` entries below `-1`, side activities below
`.001`, `A`/`B` activities below `.45`) and its consequences inside the box. -/
namespace MindFormal.A705SupportPrograms.Shared
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem sum_six (f : Fin 6 → ℝ) : ∑ k, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp [Fin.sum_univ_succ]; ring

def strongCap (i j : Fin 6) : ℝ :=
  if i.val < 2 ∧ j.val < 2 then 401 / 100 else if i = 2 ∧ j.val < 2 then -1 else 2 / 1000

def strongLow (i : Fin 6) : ℝ := if 3 ≤ i.val then -(2 / 1000) else -(401 / 100)

structure StrongBox (G : PhysicalGlobalData 6 2 Unit Unit) (t : ℝ) : Prop where
  lower : ∀ r ∈ Icc 0 t, ∀ i j, strongLow i ≤ G.W r i j
  upper : ∀ r ∈ Icc 0 t, ∀ i j, G.W r i j ≤ strongCap i j
  quiet : ∀ r ∈ Icc 0 t, ∀ i : Fin 6, 2 ≤ i.val → G.x r i ≤ 1 / 1000
  act : ∀ r ∈ Icc 0 t, ∀ i : Fin 6, i.val < 2 → G.x r i ≤ 45 / 100

theorem strongCap_le (i j : Fin 6) : strongCap i j ≤ 401 / 100 := by
  unfold strongCap; split_ifs <;> norm_num

theorem strongLow_ge (i : Fin 6) : -(401 / 100 : ℝ) ≤ strongLow i := by
  unfold strongLow; split_ifs <;> norm_num

namespace StrongBox
variable {G : PhysicalGlobalData 6 2 Unit Unit} {t : ℝ} (R : StrongBox G t)
include R

theorem restrict {s : ℝ} (hs : s ≤ t) : StrongBox G s :=
  ⟨fun r hr ↦ R.lower r ⟨hr.1, hr.2.trans hs⟩, fun r hr ↦ R.upper r ⟨hr.1, hr.2.trans hs⟩,
    fun r hr ↦ R.quiet r ⟨hr.1, hr.2.trans hs⟩, fun r hr ↦ R.act r ⟨hr.1, hr.2.trans hs⟩⟩

theorem absW (r : ℝ) (hr : r ∈ Icc 0 t) (i j : Fin 6) : |G.W r i j| ≤ 401 / 100 :=
  abs_le.mpr ⟨(strongLow_ge i).trans (R.lower r hr i j), (R.upper r hr i j).trans (strongCap_le i j)⟩

end StrongBox

variable (G : PhysicalGlobalData 6 2 Unit Unit)
  (hdata : G.data = canonicalPresenceData (mind amplitude).drift)
  (hreads : G.reads = (mind amplitude).reads)
  (hstart : G.state 0 = (A617PaperConsumers.Formation.start : PhysicalState 6 2 Unit Unit).val)
  (hcell : ∀ k < cellCount, ∀ r ∈ Icc ((k : ℝ) / 100) ((k + 1 : ℝ) / 100), ∀ i : Fin 6,
    |G.driver r.toNNReal (actRow i) - G.driver ((k : ℝ) / 100).toNNReal (actRow i)| ≤ 5 / 10 ^ 8)
  (htube : ∀ r ∈ Icc (0 : ℝ) (140183 / 10), ∀ d : RelVal, |G.driver r.toNNReal (relValRow d)| ≤ 1 / 20000)
  (hin : ∀ s ∈ Icc (0 : ℝ) 4000, G.input s 0 = 100 ∧ G.input s 1 = 100)
  (hside : ∀ s ∈ Icc (0 : ℝ) (140183 / 10), ∀ i : Fin 6, 2 ≤ i.val → G.input s i = 0)

/-- A side content below the awareness bar on a prefix receives no focus pulse. -/
theorem side_pulse_zero (hreads : G.reads = (mind amplitude).reads) {t : ℝ} (ht : 0 ≤ t)
    (hq : ∀ s ∈ Icc (0 : ℝ) t, ∀ i : Fin 6, 2 ≤ i.val → G.x s i < 1 / 20) {s : ℝ} (hs : s ∈ Icc 0 t)
    (i : Fin 6) (hi : 2 ≤ i.val) : G.pulse s i = 0 := by
  have hbar : G.reads.awarenessBar = 1 / 20 := by
    rw [hreads]; norm_num [mind, base, A617PaperConsumers.Formation.base, RationalMind.toInstance]
  exact A617PaperConsumers.actual_focus_excluded G (H := ⟨t, ht⟩) (fun i ↦ 2 ≤ i.val)
    (fun s hs i hi ↦ by rw [hbar]; exact hq s hs i hi) hs i hi

/-- A product of a bounded link and a bounded nonnegative activity. -/
theorem term_bounds {w x lo hi X : ℝ} (hlo : lo ≤ 0) (hhi : 0 ≤ hi) (hw : lo ≤ w ∧ w ≤ hi)
    (hx : 0 ≤ x ∧ x ≤ X) : lo * X ≤ w * x ∧ w * x ≤ hi * X := by
  constructor <;> nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hw.1), mul_nonneg hx.1 (sub_nonneg.mpr hw.2),
    mul_nonneg (sub_nonneg.mpr hx.2) (show 0 ≤ -lo by linarith), mul_nonneg (sub_nonneg.mpr hx.2) hhi]

theorem strongCap_side {i : Fin 6} (hi : 2 ≤ i.val) (j : Fin 6) : strongCap i j ≤ 2 / 1000 := by
  unfold strongCap; split_ifs <;> first | omega | norm_num

theorem strongCap_C {j : Fin 6} (hj : j.val < 2) : strongCap 2 j = -1 := by
  unfold strongCap
  rw [ite_eq_right (fun h ↦ absurd h.1 (by decide)), ite_eq_left ⟨rfl, hj⟩]

theorem strongCap_AB_side {i j : Fin 6} (hi : i.val < 2) (hj : 2 ≤ j.val) : strongCap i j = 2 / 1000 := by
  unfold strongCap
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

set_option maxHeartbeats 1000000 in
-- The six-content case expansions of the prediction bounds are long linear arithmetic.
include hdata hreads hstart hcell htube hside in
/-- Inside the strong box: the side contents are silent and below `z`, and `A`, `B` receive raw
input in `[96.39, 103.62]` with targets in `[.379, .416]`. -/
theorem strong_facts (hin : ∀ s ∈ Icc (0 : ℝ) 4000, G.input s 0 = 100 ∧ G.input s 1 = 100)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 4000) (R : StrongBox G t) :
    (∀ r ∈ Icc 0 t, ∀ i : Fin 6, 2 ≤ i.val → G.pulse r i = 0) ∧
    (∀ r ∈ Icc 0 t, ∀ i : Fin 6, 2 ≤ i.val → G.target i r = 0) ∧
    (∀ r ∈ Icc 0 t, ∀ i : Fin 6, 2 ≤ i.val → G.x r i ≤ zAct ∧ G.r r i () ≤ zAct) ∧
    (∀ r ∈ Icc 0 t, ∀ i : Fin 6, i.val < 2 → 9639 / 100 ≤ G.J r i ∧ G.J r i ≤ 10362 / 100) ∧
    (∀ r ∈ Icc 0 t, ∀ i : Fin 6, i.val < 2 → 379 / 1000 ≤ G.target i r ∧ G.target i r ≤ 416 / 1000) := by
  have hH : t ≤ 140183 / 10 := by linarith [ht.2]
  have hrH (r : ℝ) (hr : r ∈ Icc 0 t) : r ∈ Icc (0 : ℝ) (140183 / 10) := ⟨hr.1, hr.2.trans hH⟩
  have hz := zAct_pos
  have hz' : zAct ≤ 1 / 10 ^ 6 := by norm_num [zAct]
  have hpulse : ∀ r ∈ Icc 0 t, ∀ i : Fin 6, 2 ≤ i.val → G.pulse r i = 0 := fun r hr i hi ↦
    side_pulse_zero G hreads ht.1 (fun s hs k hk ↦ lt_of_le_of_lt (R.quiet s hs k hk) (by norm_num)) hr i hi
  have hcaps r (hr : r ∈ Icc 0 t) := form_caps G hdata hstart hcell (hrH r hr)
  have hports (b : Fin 2) : 2 ≤ (A617PaperConsumers.Formation.port b).val := by
    simp [A617PaperConsumers.Formation.port]; omega
  have hvals r (hr : r ∈ Icc 0 t) := form_values G hdata hstart hcell htube (hrH r hr)
    (fun s hs b ↦ hside s ⟨hs.1.le, hs.2.trans (hrH r hr).2⟩ _ (hports b))
  have hx0 r (k : Fin 6) : 0 ≤ G.x r k := (G.realPath r).property.1 k
  have hr0 r (k : Fin 6) : 0 ≤ G.r r k () := (G.realPath r).property.2 k ()
  have hxle r (hr : r ∈ Icc 0 t) (k : Fin 6) : G.x r k ≤ 1 := by have := (hcaps r hr k).1; linarith
  -- side raw inputs
  have hsideJ : ∀ r ∈ Icc 0 t, ∀ i : Fin 6, 2 ≤ i.val → G.J r i ≤ 1 / 50 := by
    intro r hr i hi
    rw [form_raw G hdata, hside r (hrH r hr) i hi, hpulse r hr i hi, drive_zero_zero, sum_six]
    have hterm (k : Fin 6) : G.W r i k * G.x r k ≤ 2 / 1000 :=
      ((term_bounds (lo := -(401 / 100)) (hi := 2 / 1000) (X := 1) (by norm_num) (by norm_num)
        ⟨(strongLow_ge i).trans (R.lower r hr i k), (R.upper r hr i k).trans (strongCap_side hi k)⟩
        ⟨hx0 r k, hxle r hr k⟩).2).trans_eq (by norm_num)
    have := (hcaps r hr i).2
    apply max_le _ (by norm_num)
    linarith [hterm 0, hterm 1, hterm 2, hterm 3, hterm 4, hterm 5]
  have hpool r : 1 ≤ pool 1 (G.J r) := by
    rw [A617PaperConsumers.pool_six]
    have h (k : Fin 6) : 0 ≤ G.J r k := G.data.transform.nonneg _
    linarith [h 0, h 1, h 2, h 3, h 4, h 5]
  have hJ0 r (k : Fin 6) : 0 ≤ G.J r k := G.data.transform.nonneg _
  have hsideT : ∀ r ∈ Icc 0 t, ∀ i : Fin 6, 2 ≤ i.val → G.target i r = 0 := by
    intro r hr i hi
    rw [form_target G hdata]
    apply le_antisymm _ (le_max_right _ _)
    apply (A617PaperConsumers.full_target_le (G.J r) (by norm_num) (hJ0 r) le_rfl i).mpr
    have := hsideJ r hr i hi
    have := hpool r
    nlinarith
  have hsidex : ∀ r ∈ Icc 0 t, ∀ i : Fin 6, 2 ≤ i.val → G.x r i ≤ zAct ∧ G.r r i () ≤ zAct := by
    intro r hr i hi
    have hxs : ∀ s ∈ Icc 0 r, G.x s i ≤ zAct := by
      intro s hs
      have h := (act_band_at G hdata hcell 0 (t := s) (by norm_num; exact hs.1) (hs.2.trans (hrH r hr).2) i
        (lo := 0) (hi := 0) le_rfl le_rfl (fun q hq ↦ by
          have hq0 : (0 : ℝ) ≤ q := by have := hq.1.le; simpa using this
          rw [hsideT q ⟨hq0, hq.2.trans hs.2 |>.trans hr.2⟩ i hi]; exact ⟨le_rfl, le_rfl⟩)).1
      simp only [Nat.cast_zero, zero_div] at h
      rw [start_activity G hstart i] at h
      simpa using h
    refine ⟨hxs r ⟨hr.1, le_rfl⟩, ?_⟩
    exact A617PaperConsumers.single_trace_cap G i () le_rfl hr.1
      (by rw [show mindTrace (G.state 0) i () = G.r 0 i () from rfl, start_trace G hstart i]; exact hz.le)
      (fun s hs ↦ hxs s hs)
  have hABJ : ∀ r ∈ Icc 0 t, ∀ i : Fin 6, i.val < 2 → 9639 / 100 ≤ G.J r i ∧ G.J r i ≤ 10362 / 100 := by
    intro r hr i hi
    have hu : G.input r i = 100 := by
      have h := hin r ⟨hr.1, hr.2.trans ht.2⟩
      have hi' : i = 0 ∨ i = 1 := by
        rcases (show i.val = 0 ∨ i.val = 1 by omega) with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      rcases hi' with rfl | rfl
      · exact h.1
      · exact h.2
    have hD := drive_close (u := 100) (q := G.pulse r i) (by norm_num) (G.pulse_mem r i) (G.v r i)
      (hvals r hr i)
    have hq : 0 ≤ G.pulse r i ∧ G.pulse r i ≤ 1 := by
      rcases G.pulse_mem r i with he | he <;> (rw [he]; norm_num)
    have hterm (k : Fin 6) : (if k.val < 2 then -(401 / 100) * (45 / 100) else -(401 / 100) * zAct) ≤
        G.W r i k * G.x r k ∧
        G.W r i k * G.x r k ≤ (if k.val < 2 then 401 / 100 * (45 / 100) else 2 / 1000 * zAct) := by
      have hlo : -(401 / 100 : ℝ) ≤ G.W r i k := by
        have := R.lower r hr i k
        unfold strongLow at this
        rw [ite_eq_right (by omega)] at this
        exact this
      by_cases hk : k.val < 2
      · rw [ite_eq_left hk, ite_eq_left hk]
        have hcap := R.upper r hr i k
        unfold strongCap at hcap
        rw [ite_eq_left ⟨hi, hk⟩] at hcap
        exact term_bounds (by norm_num) (by norm_num) ⟨hlo, hcap⟩ ⟨hx0 r k, R.act r hr k hk⟩
      · rw [ite_eq_right hk, ite_eq_right hk]
        have hcap := R.upper r hr i k
        rw [strongCap_AB_side hi (by omega)] at hcap
        exact term_bounds (by norm_num) (by norm_num) ⟨hlo, hcap⟩ ⟨hx0 r k, (hsidex r hr k (by omega)).1⟩
    have h0 := hterm 0; have h1 := hterm 1; have h2 := hterm 2
    have h3 := hterm 3; have h4 := hterm 4; have h5 := hterm 5
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.ofNat_pos, ite_true,
      show ¬ ((3 : Fin 6).val < 2) by decide, show ¬ ((4 : Fin 6).val < 2) by decide,
      show ¬ ((5 : Fin 6).val < 2) by decide, ite_false] at h0 h1 h2 h3 h4 h5
    norm_num only [lt_irrefl, ite_false, ite_true, Nat.one_lt_two] at h1 h2
    have hri := (hcaps r hr i).2
    have hr0' := hr0 r i
    rw [form_raw G hdata, hu, sum_six]
    constructor
    · apply le_max_of_le_left
      nlinarith [h0.1, h1.1, h2.1, h3.1, h4.1, h5.1, hD.1, hq.1]
    · apply max_le _ (by norm_num)
      nlinarith [h0.2, h1.2, h2.2, h3.2, h4.2, h5.2, hD.2, hq.2]
  refine ⟨hpulse, hsideT, hsidex, hABJ, fun r hr i hi ↦ ?_⟩
  have hi' : i = 0 ∨ i = 1 := by
    rcases (show i.val = 0 ∨ i.val = 1 by omega) with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  have j0 := hABJ r hr 0 (by decide)
  have j1 := hABJ r hr 1 (by decide)
  have j2 := hsideJ r hr 2 (by decide)
  have j3 := hsideJ r hr 3 (by decide)
  have j4 := hsideJ r hr 4 (by decide)
  have j5 := hsideJ r hr 5 (by decide)
  have n2 := hJ0 r 2; have n3 := hJ0 r 3; have n4 := hJ0 r 4; have n5 := hJ0 r 5
  rw [form_target G hdata]
  constructor
  · apply (A617PaperConsumers.full_target_ge (G.J r) (by norm_num) (hJ0 r) (by norm_num) i).mpr
    rw [A617PaperConsumers.pool_six]
    rcases hi' with rfl | rfl <;> linarith
  · apply (A617PaperConsumers.full_target_le (G.J r) (by norm_num) (hJ0 r) (by norm_num) i).mpr
    rw [A617PaperConsumers.pool_six]
    rcases hi' with rfl | rfl <;> linarith

end
end MindFormal.A705SupportPrograms.Shared
