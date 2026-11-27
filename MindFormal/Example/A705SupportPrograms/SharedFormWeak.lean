import MindFormal.Example.A705SupportPrograms.SharedFormCRow

set_option linter.style.header false
set_option linter.style.longLine false

/-! 06.14's weak pairing `A = B = .5` on `[5000, 14000]` after the quiet phase: the box (block in
`[-.0003, 1.45]`, the `C` row's `A`/`B` entries below `-.1`, side rows within `.005`, side
activities below `.001`, `A`/`B` activities below `.38`, their sum below `.601`) and its
consequences on the open window. -/
namespace MindFormal.A705SupportPrograms.Shared
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def weakCap (i j : Fin 6) : ℝ :=
  if i.val < 2 ∧ j.val < 2 then 145 / 100 else if i = 2 ∧ j.val < 2 then -(1 / 10) else 5 / 1000

def weakLow (i j : Fin 6) : ℝ :=
  if i.val < 2 ∧ j.val < 2 then -(3 / 10000) else if 3 ≤ i.val then -(5 / 1000) else -(403 / 100)

structure WeakBox (G : PhysicalGlobalData 6 2 Unit Unit) (t : ℝ) : Prop where
  lower : ∀ r ∈ Icc 5000 t, ∀ i j, weakLow i j ≤ G.W r i j
  upper : ∀ r ∈ Icc 5000 t, ∀ i j, G.W r i j ≤ weakCap i j
  quiet : ∀ r ∈ Icc 5000 t, ∀ i : Fin 6, 2 ≤ i.val → G.x r i ≤ 1 / 1000
  act : ∀ r ∈ Icc 5000 t, ∀ i : Fin 6, i.val < 2 → G.x r i ≤ 38 / 100
  sum : ∀ r ∈ Icc 5000 t, G.x r 0 + G.x r 1 ≤ 601 / 1000

theorem weakCap_side {i : Fin 6} (hi : 2 ≤ i.val) (k : Fin 6) : weakCap i k ≤ 5 / 1000 := by
  unfold weakCap; split_ifs <;> first | omega | norm_num

theorem weakLow_ge (i j : Fin 6) : -(403 / 100 : ℝ) ≤ weakLow i j := by
  unfold weakLow; split_ifs <;> norm_num

theorem weakCap_le (i j : Fin 6) : weakCap i j ≤ 145 / 100 := by
  unfold weakCap; split_ifs <;> norm_num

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

include hdata hreads hstart hcell htube hside hin hq0 in
theorem rehearsed_quiet : QuietBox G 5000 :=
  quiet_box G hdata hreads hstart hcell htube hside hin (e := 5000) (by norm_num) hq0 (by norm_num)

include hdata hreads hstart hcell htube hside hin hq0 in
/-- Silence of the side contents through the strong, quiet and weak boxes. -/
theorem weak_side {t : ℝ} (ht : t ∈ Icc (5000 : ℝ) 14000) (R : WeakBox G t) :
    (∀ r ∈ Icc 0 t, ∀ i : Fin 6, 2 ≤ i.val → G.pulse r i = 0) ∧
    (∀ r ∈ Icc 0 t, ∀ i : Fin 6, 2 ≤ i.val → G.target i r = 0) ∧
    (∀ r ∈ Icc 0 t, ∀ i : Fin 6, 2 ≤ i.val → G.x r i ≤ zAct ∧ G.r r i () ≤ zAct) := by
  have R0 := strong_box G hdata hreads hstart hcell htube hside hin
  have RQ := rehearsed_quiet G hdata hreads hstart hcell htube hside hin hq0
  apply side_silent G hdata hreads hstart hcell hside ⟨by linarith [ht.1], ht.2.trans (by norm_num)⟩
  · intro r hr i hi k
    by_cases h4 : r ≤ 4000
    · exact (R0.upper r ⟨hr.1, h4⟩ i k).trans ((strongCap_side hi k).trans (by norm_num))
    by_cases h5 : r ≤ 5000
    · exact (RQ.upper r ⟨by linarith, h5⟩ i k).trans ((quietCap_side hi k).trans (by norm_num))
    · exact (R.upper r ⟨by linarith, hr.2⟩ i k).trans ((weakCap_side hi k).trans (by norm_num))
  · intro r hr i hi
    by_cases h4 : r ≤ 4000
    · exact R0.quiet r ⟨hr.1, h4⟩ i hi
    by_cases h5 : r ≤ 5000
    · exact RQ.quiet r ⟨by linarith, h5⟩ i hi
    · exact R.quiet r ⟨by linarith, hr.2⟩ i hi

include hdata hreads hstart hcell htube hside hin hq0 in
/-- The `A`/`B` traces stay below `.4101` from time 4000 through the weak box. -/
theorem weak_traces {t : ℝ} (R : WeakBox G t) {r : ℝ} (hr : r ∈ Icc 4000 t)
    (k : Fin 6) (hk : k.val < 2) : G.r r k () ≤ 4101 / 10000 := by
  have RQ := rehearsed_quiet G hdata hreads hstart hcell htube hside hin hq0
  have hend := (strong_end G hdata hreads hstart hcell htube hside hin).2.2 k hk
  exact A617PaperConsumers.single_trace_cap G k () (by norm_num) hr.1 (by change G.r 4000 k () ≤ _; linarith [hend.2])
    (fun s hs ↦ by
      change G.x s k ≤ _
      by_cases h5 : s ≤ 5000
      · have := RQ.act s ⟨hs.1, h5⟩ k hk
        have := qpsi_le hs.1
        linarith
      · have := R.act s ⟨by linarith, hs.2.trans hr.2⟩ k hk
        linarith)

set_option maxHeartbeats 2000000 in
-- The six-content case expansions of the raw-input bounds are long linear arithmetic.
include hdata hreads hstart hcell htube hside hin hq0 hw in
/-- Inside the weak box, after its start: errors of the `A`/`B`, `C` and side rows, the
`A`/`B` targets in `[.072, .3797]` and their sum below `.535`. -/
theorem weak_facts {t : ℝ} (ht : t ∈ Icc (5000 : ℝ) 14000) (R : WeakBox G t) {r : ℝ} (hr : r ∈ Ioc 5000 t) :
    (∀ i : Fin 6, i.val < 2 → 1 / 2 - (145 / 100 * (G.x r 0 + G.x r 1) + 2 / 10 ^ 8) ≤ actualError G i r ∧
      actualError G i r ≤ 5102 / 10000) ∧
    (-(2 / 10 ^ 8) ≤ actualError G 2 r ∧ actualError G 2 r ≤ 403 / 100 * (G.x r 0 + G.x r 1) + 1 / 10 ^ 5) ∧
    (∀ i : Fin 6, 3 ≤ i.val → |actualError G i r| ≤ 5 / 1000 * (G.x r 0 + G.x r 1) + 2 / 10 ^ 8) ∧
    (∀ i : Fin 6, i.val < 2 → 72 / 1000 ≤ G.target i r ∧ G.target i r ≤ 3797 / 10000) ∧
    G.target 0 r + G.target 1 r ≤ 535 / 1000 := by
  have hrH : r ∈ Icc (0 : ℝ) (140183 / 10) := ⟨by linarith [hr.1], by linarith [hr.2, ht.2]⟩
  have hrI : r ∈ Icc 5000 t := ⟨hr.1.le, hr.2⟩
  have hr0t : r ∈ Icc 0 t := ⟨by linarith [hr.1], hr.2⟩
  obtain ⟨hpulse, -, hsidex⟩ := weak_side G hdata hreads hstart hcell htube hside hin hq0 ht R
  have hz := zAct_pos
  have hz' : zAct ≤ 52 / 10 ^ 8 := by norm_num [zAct]
  have hx0 (k : Fin 6) : 0 ≤ G.x r k := (G.realPath r).property.1 k
  have hr0 (k : Fin 6) : 0 ≤ G.r r k () := (G.realPath r).property.2 k ()
  have hrc (k : Fin 6) : G.r r k () ≤ 901 / 1000 := by
    have := (form_caps G hdata hstart hcell hrH k).2; norm_num [zAct] at this ⊢; linarith
  have hu (i : Fin 6) (hi : i.val < 2) : G.input r i = 1 / 2 := by
    rcases fin_lt_two hi with rfl | rfl
    · exact (hw r ⟨hr.1.le, hr.2.trans ht.2⟩).1
    · exact (hw r ⟨hr.1.le, hr.2.trans ht.2⟩).2
  have hD (i : Fin 6) (hi : i.val < 2) := ab_drive G hdata hstart hcell htube hside hrH i (hu i hi) (by norm_num)
  have hDs (i : Fin 6) (hi : 2 ≤ i.val) :
      A617PaperConsumers.Formation.drive (G.input r i) (G.pulse r i) (G.v r i) = 0 := by
    rw [hside r hrH i hi, hpulse r hr0t i hi, drive_zero_zero]
  have hS := R.sum r hrI
  have hsx (k : Fin 6) (hk : 2 ≤ k.val) := (hsidex r hr0t k hk).1
  have hsr (k : Fin 6) (hk : 2 ≤ k.val) := (hsidex r hr0t k hk).2
  have tAB (i k : Fin 6) (hi : i.val < 2) (hk : k.val < 2) :
      -(3 / 10000 * G.x r k) ≤ G.W r i k * G.x r k ∧ G.W r i k * G.x r k ≤ 145 / 100 * G.x r k := by
    have hl := R.lower r hrI i k; have hu' := R.upper r hrI i k
    unfold weakLow at hl; unfold weakCap at hu'
    rw [ite_eq_left ⟨hi, hk⟩] at hl hu'
    exact ⟨by nlinarith [hx0 k], mul_le_mul_of_nonneg_right hu' (hx0 k)⟩
  have tS (i k : Fin 6) (hk : 2 ≤ k.val) :
      -(403 / 100 * zAct) ≤ G.W r i k * G.x r k ∧ G.W r i k * G.x r k ≤ 5 / 1000 * zAct := by
    have hl := (weakLow_ge i k).trans (R.lower r hrI i k)
    have hu' : G.W r i k ≤ 5 / 1000 := by
      have := R.upper r hrI i k; unfold weakCap at this
      rw [ite_eq_right (by omega), ite_eq_right (by omega)] at this; exact this
    have := term_bounds (by norm_num) (by norm_num) ⟨hl, hu'⟩ ⟨hx0 k, hsx k hk⟩
    constructor <;> linarith [this.1, this.2]
  have tC (k : Fin 6) (hk : k.val < 2) :
      -(403 / 100 * G.x r k) ≤ G.W r 2 k * G.x r k ∧ G.W r 2 k * G.x r k ≤ 0 := by
    have hl := (weakLow_ge 2 k).trans (R.lower r hrI 2 k)
    have hu' : G.W r 2 k ≤ -(1 / 10) := by
      have := R.upper r hrI 2 k; unfold weakCap at this
      rw [ite_eq_right (by omega), ite_eq_left ⟨rfl, hk⟩] at this; exact this
    exact ⟨by nlinarith [hx0 k], by nlinarith [hx0 k]⟩
  have tP (i k : Fin 6) (hi : 3 ≤ i.val) (hk : k.val < 2) :
      -(5 / 1000 * G.x r k) ≤ G.W r i k * G.x r k ∧ G.W r i k * G.x r k ≤ 5 / 1000 * G.x r k := by
    have hl := R.lower r hrI i k; have hu' := R.upper r hrI i k
    unfold weakLow at hl; unfold weakCap at hu'
    rw [ite_eq_right (by omega), ite_eq_left hi] at hl
    rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hu'
    exact ⟨by nlinarith [hx0 k], by nlinarith [hx0 k]⟩
  have tPs (i k : Fin 6) (hi : 3 ≤ i.val) (hk : 2 ≤ k.val) :
      -(5 / 1000 * zAct) ≤ G.W r i k * G.x r k ∧ G.W r i k * G.x r k ≤ 5 / 1000 * zAct := by
    have hl := R.lower r hrI i k; have hu' := R.upper r hrI i k
    unfold weakLow at hl; unfold weakCap at hu'
    rw [ite_eq_right (by omega), ite_eq_left hi] at hl
    rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hu'
    have := term_bounds (by norm_num) (by norm_num) ⟨hl, hu'⟩ ⟨hx0 k, hsx k hk⟩
    constructor <;> linarith [this.1, this.2]
  -- errors
  have hEab (i : Fin 6) (hi : i.val < 2) : 1 / 2 - (145 / 100 * (G.x r 0 + G.x r 1) + 2 / 10 ^ 8) ≤ actualError G i r ∧
      actualError G i r ≤ 5102 / 10000 := by
    rw [form_error G hdata, sum_six]
    have a0 := tAB i 0 hi (by decide); have a1 := tAB i 1 hi (by decide)
    have a2 := tS i 2 (by decide); have a3 := tS i 3 (by decide)
    have a4 := tS i 4 (by decide); have a5 := tS i 5 (by decide)
    have d := hD i hi
    constructor <;> nlinarith [hx0 0, hx0 1]
  have hEc : -(2 / 10 ^ 8) ≤ actualError G 2 r ∧ actualError G 2 r ≤ 403 / 100 * (G.x r 0 + G.x r 1) + 1 / 10 ^ 5 := by
    rw [form_error G hdata, sum_six, hDs 2 (by decide)]
    have a0 := tC 0 (by decide); have a1 := tC 1 (by decide)
    have a2 := tS 2 2 (by decide); have a3 := tS 2 3 (by decide)
    have a4 := tS 2 4 (by decide); have a5 := tS 2 5 (by decide)
    constructor <;> nlinarith
  have hEs (i : Fin 6) (hi : 3 ≤ i.val) : |actualError G i r| ≤ 5 / 1000 * (G.x r 0 + G.x r 1) + 2 / 10 ^ 8 := by
    rw [form_error G hdata, sum_six, hDs i (by omega)]
    have a0 := tP i 0 hi (by decide); have a1 := tP i 1 hi (by decide)
    have a2 := tPs i 2 hi (by decide); have a3 := tPs i 3 hi (by decide)
    have a4 := tPs i 4 hi (by decide); have a5 := tPs i 5 hi (by decide)
    rw [abs_le]; constructor <;> nlinarith
  -- raw inputs
  have hJ0 (k : Fin 6) : 0 ≤ G.J r k := G.data.transform.nonneg _
  have hJab (i : Fin 6) (hi : i.val < 2) : 4998 / 10000 ≤ G.J r i ∧ G.J r i ≤ 51091 / 100000 + 145 / 100 * (G.x r 0 + G.x r 1) := by
    rw [form_raw G hdata, sum_six]
    have a0 := tAB i 0 hi (by decide); have a1 := tAB i 1 hi (by decide)
    have a2 := tS i 2 (by decide); have a3 := tS i 3 (by decide)
    have a4 := tS i 4 (by decide); have a5 := tS i 5 (by decide)
    have d := hD i hi
    have hri := hrc i; have hri0 := hr0 i
    constructor
    · apply le_max_of_le_left; nlinarith [hx0 0, hx0 1]
    · apply max_le _ (by linarith [hx0 0, hx0 1]); nlinarith
  have hJs (i : Fin 6) (hi : 2 ≤ i.val) : G.J r i ≤ 5 / 1000 * (G.x r 0 + G.x r 1) + 2 / 10 ^ 8 := by
    rw [form_raw G hdata, sum_six, hDs i hi]
    have hri := hsr i hi
    apply max_le _ (by linarith [hx0 0, hx0 1])
    by_cases h3 : 3 ≤ i.val
    · have a0 := tP i 0 h3 (by decide); have a1 := tP i 1 h3 (by decide)
      have a2 := tPs i 2 h3 (by decide); have a3 := tPs i 3 h3 (by decide)
      have a4 := tPs i 4 h3 (by decide); have a5 := tPs i 5 h3 (by decide)
      nlinarith
    · have hi2 : i = 2 := Fin.ext (by omega)
      subst hi2
      have a0 := tC 0 (by decide); have a1 := tC 1 (by decide)
      have a2 := tS 2 2 (by decide); have a3 := tS 2 3 (by decide)
      have a4 := tS 2 4 (by decide); have a5 := tS 2 5 (by decide)
      nlinarith [hx0 0, hx0 1]
  have j0 := hJab 0 (by decide); have j1 := hJab 1 (by decide)
  have s2 := hJs 2 (by decide); have s3 := hJs 3 (by decide)
  have s4 := hJs 4 (by decide); have s5 := hJs 5 (by decide)
  have n2 := hJ0 2; have n3 := hJ0 3; have n4 := hJ0 4; have n5 := hJ0 5
  have hS0 : 0 ≤ G.x r 0 + G.x r 1 := by linarith [hx0 0, hx0 1]
  refine ⟨hEab, hEc, hEs, fun i hi ↦ ?_, ?_⟩
  · rw [form_target G hdata]
    constructor
    · apply (A617PaperConsumers.full_target_ge (G.J r) (by norm_num) (fun k ↦ hJ0 k) (by norm_num) i).mpr
      rw [A617PaperConsumers.pool_six]
      rcases fin_lt_two hi with rfl | rfl <;> nlinarith
    · apply (A617PaperConsumers.full_target_le (G.J r) (by norm_num) (fun k ↦ hJ0 k) (by norm_num) i).mpr
      rw [A617PaperConsumers.pool_six]
      rcases fin_lt_two hi with rfl | rfl <;> nlinarith
  · -- the summed targets
    rw [form_target G hdata, form_target G hdata]
    have hP := A617PaperConsumers.pool_six 1 (G.J r)
    have hPpos : 0 < pool 1 (G.J r) := by rw [hP]; linarith
    have hsum : (G.J r 0 + G.J r 1) / pool 1 (G.J r) ≤ 735 / 1000 := by
      rw [div_le_iff₀ hPpos, hP]; nlinarith
    have h0 : G.J r 0 / pool 1 (G.J r) ≤ 635 / 1000 := by
      rw [div_le_iff₀ hPpos, hP]; nlinarith
    have h1 : G.J r 1 / pool 1 (G.J r) ≤ 635 / 1000 := by
      rw [div_le_iff₀ hPpos, hP]; nlinarith
    have hn0 : 0 ≤ G.J r 0 / pool 1 (G.J r) := div_nonneg (hJ0 0) hPpos.le
    have hn1 : 0 ≤ G.J r 1 / pool 1 (G.J r) := div_nonneg (hJ0 1) hPpos.le
    rw [add_div] at hsum
    unfold normalizedTarget
    rcases le_total (G.J r 0 / pool 1 (G.J r) - 1 / 10) 0 with ha | ha <;>
      rcases le_total (G.J r 1 / pool 1 (G.J r) - 1 / 10) 0 with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]; norm_num
    · rw [max_eq_right ha, max_eq_left hb]; linarith
    · rw [max_eq_left ha, max_eq_right hb]; linarith
    · rw [max_eq_left ha, max_eq_left hb]; linarith

end
end MindFormal.A705SupportPrograms.Shared
