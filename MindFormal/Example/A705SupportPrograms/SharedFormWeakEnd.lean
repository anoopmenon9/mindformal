import MindFormal.Example.A705SupportPrograms.SharedFormWeakClosure

set_option linter.style.header false
set_option linter.style.longLine false

/-! The weak pairing's contraction and signed writers: the `A`/`B` block falls below `.4897` by
time 10500 and below `.285` by 14000; the error writer's integral over the last 3498 seconds
exceeds `.0034`, and the binding writer's integral over the weak pairing is below `-.911`. -/
namespace MindFormal.A705SupportPrograms.Shared
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem WeakBox.restrict {G : PhysicalGlobalData 6 2 Unit Unit} {t s : ℝ} (R : WeakBox G t) (hs : s ≤ t) :
    WeakBox G s :=
  ⟨fun r hr ↦ R.lower r ⟨hr.1, hr.2.trans hs⟩, fun r hr ↦ R.upper r ⟨hr.1, hr.2.trans hs⟩,
    fun r hr ↦ R.quiet r ⟨hr.1, hr.2.trans hs⟩, fun r hr ↦ R.act r ⟨hr.1, hr.2.trans hs⟩,
    fun r hr ↦ R.sum r ⟨hr.1, hr.2.trans hs⟩⟩

/-- Equation II's error writer on a receiving relation: gain times the error term. -/
def errorWriter (P : PhysicalGlobalData 6 2 Unit Unit) (i j : Fin 6) (s : ℝ) : ℝ :=
  P.gain s * ((1 / 100) * P.r s j () * actualError P i s)

/-- Equation II's binding writer on a receiving relation: gain times the binding term. -/
def bindingWriter (P : PhysicalGlobalData 6 2 Unit Unit) (i j : Fin 6) (s : ℝ) : ℝ :=
  P.gain s * ((99 / 100) * P.x s i * (P.r s j () - P.W s i j))

theorem exp_neg_three : Real.exp (-3) ≤ 498 / 10000 := by
  have h := pow_le_pow_left₀ (Real.exp_pos (-1)).le exp_neg_one_le 3
  have he : Real.exp (-3) = Real.exp (-1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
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
  (hq0 : ∀ s ∈ Ioo 4000 5000, G.input s 0 = 0 ∧ G.input s 1 = 0)
  (hw : ∀ s ∈ Icc (5000 : ℝ) 14000, G.input s 0 = 1 / 2 ∧ G.input s 1 = 1 / 2)

include hdata in
theorem gain_const (s : ℝ) : G.gain s = 1 / 100 := by
  change actualGain G s = _; exact form_gain G hdata s

include hdata in
/-- Equation II's relation drift is the error writer plus the binding writer. -/
theorem writer_split (i j : Fin 6) (s : ℝ) :
    assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i, j)) =
      errorWriter G i j s + bindingWriter G i j s := by
  rw [form_drift G hdata]
  unfold errorWriter bindingWriter
  rw [gain_const G hdata]; ring

include hdata in
theorem writers_integrable (i j : Fin 6) {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) :
    IntervalIntegrable (errorWriter G i j) volume a t ∧
      IntervalIntegrable (bindingWriter G i j) volume a t := by
  have hb : IntervalIntegrable (bindingWriter G i j) volume a t := by
    have he : bindingWriter G i j =
        fun s ↦ (1 / 100) * ((99 / 100) * G.x s i * (G.r s j () - G.W s i j)) := by
      funext s; unfold bindingWriter; rw [gain_const G hdata]
    rw [he]
    have hc : Continuous fun s ↦ (1 / 100 : ℝ) * ((99 / 100) * G.x s i * (G.r s j () - G.W s i j)) := by
      unfold PhysicalGlobalData.x PhysicalGlobalData.r PhysicalGlobalData.W mindActivity mindTrace mindRelation
      fun_prop
    exact hc.intervalIntegrable a t
  refine ⟨?_, hb⟩
  apply ((physicalGlobal_drift_coordinate_integrable G (.inl (i, j)) ha hat).sub hb).congr
  intro s _
  change assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i, j)) -
    bindingWriter G i j s = errorWriter G i j s
  rw [writer_split G hdata]; ring

set_option maxHeartbeats 2000000 in
-- The six-content case expansions of the raw-input bounds are long linear arithmetic.
include hdata hreads hstart hcell htube hside hin hq0 hw in
/-- Late in the weak pairing, once the block is below `.4897`: the `A`/`B` errors exceed `.2056`
and their targets lie in `[.11, .26]`. -/
theorem weak_late_facts (R : WeakBox G 14000) {r : ℝ} (hr : r ∈ Ioc 5000 14000)
    (hWr : ∀ i k : Fin 6, i.val < 2 → k.val < 2 → G.W r i k ≤ 4897 / 10000) :
    (∀ i : Fin 6, i.val < 2 → 2056 / 10000 ≤ actualError G i r) ∧
    (∀ i : Fin 6, i.val < 2 → 11 / 100 ≤ G.target i r ∧ G.target i r ≤ 26 / 100) := by
  have ht : (14000 : ℝ) ∈ Icc (5000 : ℝ) 14000 := ⟨by norm_num, le_rfl⟩
  have hrH : r ∈ Icc (0 : ℝ) (140183 / 10) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hrI : r ∈ Icc 5000 14000 := ⟨hr.1.le, hr.2⟩
  have hr0t : r ∈ Icc 0 14000 := ⟨by linarith [hr.1], hr.2⟩
  obtain ⟨hpulse, -, hsidex⟩ := weak_side G hdata hreads hstart hcell htube hside hin hq0 ht R
  have hz := zAct_pos
  have hz' : zAct ≤ 52 / 10 ^ 8 := by norm_num [zAct]
  have hx0 (k : Fin 6) : 0 ≤ G.x r k := (G.realPath r).property.1 k
  have hr0 (k : Fin 6) : 0 ≤ G.r r k () := (G.realPath r).property.2 k ()
  have hrc (k : Fin 6) : G.r r k () ≤ 901 / 1000 := by
    have := (form_caps G hdata hstart hcell hrH k).2; norm_num [zAct] at this ⊢; linarith
  have hu (i : Fin 6) (hi : i.val < 2) : G.input r i = 1 / 2 := by
    rcases fin_lt_two hi with rfl | rfl
    · exact (hw r hrI).1
    · exact (hw r hrI).2
  have hD (i : Fin 6) (hi : i.val < 2) := ab_drive G hdata hstart hcell htube hside hrH i (hu i hi) (by norm_num)
  have hDs (i : Fin 6) (hi : 2 ≤ i.val) :
      A617PaperConsumers.Formation.drive (G.input r i) (G.pulse r i) (G.v r i) = 0 := by
    rw [hside r hrH i hi, hpulse r hr0t i hi, drive_zero_zero]
  have hS := R.sum r hrI
  have hsx (k : Fin 6) (hk : 2 ≤ k.val) := (hsidex r hr0t k hk).1
  have hsr (k : Fin 6) (hk : 2 ≤ k.val) := (hsidex r hr0t k hk).2
  have tAB (i k : Fin 6) (hi : i.val < 2) (hk : k.val < 2) :
      -(3 / 10000 * G.x r k) ≤ G.W r i k * G.x r k ∧ G.W r i k * G.x r k ≤ 4897 / 10000 * G.x r k := by
    have hl := R.lower r hrI i k
    unfold weakLow at hl
    rw [ite_eq_left ⟨hi, hk⟩] at hl
    exact ⟨by nlinarith [hx0 k], mul_le_mul_of_nonneg_right (hWr i k hi hk) (hx0 k)⟩
  have tS (i k : Fin 6) (hk : 2 ≤ k.val) :
      -(403 / 100 * zAct) ≤ G.W r i k * G.x r k ∧ G.W r i k * G.x r k ≤ 5 / 1000 * zAct := by
    have hl := (weakLow_ge i k).trans (R.lower r hrI i k)
    have hu' : G.W r i k ≤ 5 / 1000 := by
      have := R.upper r hrI i k; unfold weakCap at this
      rw [ite_eq_right (by omega), ite_eq_right (by omega)] at this; exact this
    have := term_bounds (by norm_num) (by norm_num) ⟨hl, hu'⟩ ⟨hx0 k, hsx k hk⟩
    constructor <;> linarith [this.1, this.2]
  have tC (k : Fin 6) (hk : k.val < 2) : G.W r 2 k * G.x r k ≤ 0 := by
    have hu' : G.W r 2 k ≤ -(1 / 10) := by
      have := R.upper r hrI 2 k; unfold weakCap at this
      rw [ite_eq_right (by omega), ite_eq_left ⟨rfl, hk⟩] at this; exact this
    nlinarith [hx0 k]
  have tP (i k : Fin 6) (hi : 3 ≤ i.val) (hk : k.val < 2) : G.W r i k * G.x r k ≤ 5 / 1000 * G.x r k := by
    have hu' := R.upper r hrI i k; unfold weakCap at hu'
    rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hu'
    nlinarith [hx0 k]
  have tPs (i k : Fin 6) (hi : 3 ≤ i.val) (hk : 2 ≤ k.val) : G.W r i k * G.x r k ≤ 5 / 1000 * zAct := by
    have hl := R.lower r hrI i k; have hu' := R.upper r hrI i k
    unfold weakLow at hl; unfold weakCap at hu'
    rw [ite_eq_right (by omega), ite_eq_left hi] at hl
    rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hu'
    exact (term_bounds (by norm_num) (by norm_num) ⟨hl, hu'⟩ ⟨hx0 k, hsx k hk⟩).2
  have hJ0 (k : Fin 6) : 0 ≤ G.J r k := G.data.transform.nonneg _
  have hJab (i : Fin 6) (hi : i.val < 2) : 4998 / 10000 ≤ G.J r i ∧ G.J r i ≤ 51091 / 100000 + 4897 / 10000 * (G.x r 0 + G.x r 1) := by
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
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [form_error G hdata, sum_six]
    have a0 := tAB i 0 hi (by decide); have a1 := tAB i 1 hi (by decide)
    have a2 := tS i 2 (by decide); have a3 := tS i 3 (by decide)
    have a4 := tS i 4 (by decide); have a5 := tS i 5 (by decide)
    have d := hD i hi
    nlinarith
  · rw [form_target G hdata]
    constructor
    · apply (A617PaperConsumers.full_target_ge (G.J r) (by norm_num) (fun k ↦ hJ0 k) (by norm_num) i).mpr
      rw [A617PaperConsumers.pool_six]
      rcases fin_lt_two hi with rfl | rfl <;> nlinarith
    · apply (A617PaperConsumers.full_target_le (G.J r) (by norm_num) (fun k ↦ hJ0 k) (by norm_num) i).mpr
      rw [A617PaperConsumers.pool_six]
      rcases fin_lt_two hi with rfl | rfl <;> nlinarith

end
end MindFormal.A705SupportPrograms.Shared
