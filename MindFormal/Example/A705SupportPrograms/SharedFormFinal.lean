import MindFormal.Example.A705SupportPrograms.SharedFormNaive

set_option linter.style.header false
set_option linter.style.longLine false

/-! 06.14's rehearsed preparation from the end of the weak pairing to `T₀ = 14010`: quiet inputs,
the block in `[-.0004, .291]`, the `C` row's `A`/`B` entries below `-.4`, side rows within `.006`,
`A`/`B` activities below `.381` and below `5·10⁻⁴` from 14000.2. -/
namespace MindFormal.A705SupportPrograms.Shared
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def finalCap (i j : Fin 6) : ℝ :=
  if i.val < 2 ∧ j.val < 2 then 291 / 1000 else if i = 2 ∧ j.val < 2 then -(4 / 10) else 6 / 1000

def finalLow (i j : Fin 6) : ℝ :=
  if i.val < 2 ∧ j.val < 2 then -(4 / 10000) else if 3 ≤ i.val then -(6 / 1000) else -(404 / 100)

structure FinalBox (G : PhysicalGlobalData 6 2 Unit Unit) (t : ℝ) : Prop where
  lower : ∀ r ∈ Icc 14000 t, ∀ i j, finalLow i j ≤ G.W r i j
  upper : ∀ r ∈ Icc 14000 t, ∀ i j, G.W r i j ≤ finalCap i j
  quiet : ∀ r ∈ Icc 14000 t, ∀ i : Fin 6, 2 ≤ i.val → G.x r i ≤ 1 / 1000
  act : ∀ r ∈ Icc 14000 t, ∀ i : Fin 6, i.val < 2 → G.x r i ≤ 381 / 1000

theorem finalCap_side {i : Fin 6} (hi : 2 ≤ i.val) (k : Fin 6) : finalCap i k ≤ 6 / 1000 := by
  unfold finalCap; split_ifs <;> first | omega | norm_num

theorem finalLow_ge (i j : Fin 6) : -(404 / 100 : ℝ) ≤ finalLow i j := by
  unfold finalLow; split_ifs <;> norm_num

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
  (hf0 : ∀ s ∈ Ioo 14000 14010, G.input s 0 = 0 ∧ G.input s 1 = 0)

include hdata hreads hstart hcell htube hside hin hq0 hw in
/-- Silence of the side contents and the `A`/`B` trace cap through the final box. -/
theorem final_side {t : ℝ} (ht : t ∈ Icc (14000 : ℝ) 14010) (R : FinalBox G t) :
    (∀ r ∈ Icc 0 t, ∀ i : Fin 6, 2 ≤ i.val → G.pulse r i = 0) ∧
    (∀ r ∈ Icc 0 t, ∀ i : Fin 6, 2 ≤ i.val → G.target i r = 0) ∧
    (∀ r ∈ Icc 0 t, ∀ i : Fin 6, 2 ≤ i.val → G.x r i ≤ zAct ∧ G.r r i () ≤ zAct) ∧
    (∀ r ∈ Icc 4000 t, ∀ k : Fin 6, k.val < 2 → G.r r k () ≤ 4101 / 10000) := by
  have R0 := strong_box G hdata hreads hstart hcell htube hside hin
  have RQ := rehearsed_quiet G hdata hreads hstart hcell htube hside hin hq0
  have RW := weak_box G hdata hreads hstart hcell htube hside hin hq0 hw
  refine ⟨?_, ?_, ?_, fun r hr k hk ↦ ?_⟩
  rotate_right
  · have hend := (strong_end G hdata hreads hstart hcell htube hside hin).2.2 k hk
    exact A617PaperConsumers.single_trace_cap G k () (by norm_num) hr.1 (by change G.r 4000 k () ≤ _; linarith [hend.2])
      (fun s hs ↦ by
        change G.x s k ≤ _
        by_cases h5 : s ≤ 5000
        · have := RQ.act s ⟨hs.1, h5⟩ k hk
          have := qpsi_le hs.1
          linarith
        by_cases h14 : s ≤ 14000
        · have := RW.act s ⟨by linarith, h14⟩ k hk; linarith
        · have := R.act s ⟨by linarith, hs.2.trans hr.2⟩ k hk; linarith)
  all_goals
    obtain ⟨h1, h2, h3⟩ := side_silent G hdata hreads hstart hcell hside (t := t) ⟨by linarith [ht.1], ht.2.trans (by norm_num)⟩
      (fun r hr i hi k ↦ by
        by_cases h4 : r ≤ 4000
        · exact (R0.upper r ⟨hr.1, h4⟩ i k).trans ((strongCap_side hi k).trans (by norm_num))
        by_cases h5 : r ≤ 5000
        · exact (RQ.upper r ⟨by linarith, h5⟩ i k).trans ((quietCap_side hi k).trans (by norm_num))
        by_cases h14 : r ≤ 14000
        · exact (RW.upper r ⟨by linarith, h14⟩ i k).trans ((weakCap_side hi k).trans (by norm_num))
        · exact (R.upper r ⟨by linarith, hr.2⟩ i k).trans ((finalCap_side hi k).trans (by norm_num)))
      (fun r hr i hi ↦ by
        by_cases h4 : r ≤ 4000
        · exact R0.quiet r ⟨hr.1, h4⟩ i hi
        by_cases h5 : r ≤ 5000
        · exact RQ.quiet r ⟨by linarith, h5⟩ i hi
        by_cases h14 : r ≤ 14000
        · exact RW.quiet r ⟨by linarith, h14⟩ i hi
        · exact R.quiet r ⟨by linarith, hr.2⟩ i hi)
  · exact h1
  · exact h2
  · exact h3

set_option maxHeartbeats 2000000 in
-- The six-content case expansions of the raw-input bounds are long linear arithmetic.
include hdata hreads hstart hcell htube hside hin hq0 hw hf0 in
/-- Inside the final box, on the open window: errors and the `A`/`B` targets below `.09`, zero
once the activity sum is below `.3`. -/
theorem final_facts {t : ℝ} (ht : t ∈ Icc (14000 : ℝ) 14010) (R : FinalBox G t) {r : ℝ} (hr : r ∈ Ioo 14000 t) :
    (∀ i : Fin 6, i.val < 2 → -(291 / 1000 * (G.x r 0 + G.x r 1) + 1 / 10 ^ 7) ≤ actualError G i r ∧
      actualError G i r ≤ 104 / 10000) ∧
    (-(1 / 10 ^ 7) ≤ actualError G 2 r ∧ actualError G 2 r ≤ 404 / 100 * (G.x r 0 + G.x r 1) + 1 / 10 ^ 5) ∧
    (∀ i : Fin 6, 3 ≤ i.val → |actualError G i r| ≤ 6 / 1000 * (G.x r 0 + G.x r 1) + 1 / 10 ^ 7) ∧
    (∀ i : Fin 6, i.val < 2 → G.target i r ≤ 9 / 100 ∧ (G.x r 0 + G.x r 1 ≤ 3 / 10 → G.target i r = 0)) := by
  have hrH : r ∈ Icc (0 : ℝ) (140183 / 10) := ⟨by linarith [hr.1], by linarith [hr.2, ht.2]⟩
  have hrI : r ∈ Icc 14000 t := ⟨hr.1.le, hr.2.le⟩
  have hr0t : r ∈ Icc 0 t := ⟨by linarith [hr.1], hr.2.le⟩
  obtain ⟨hpulse, -, hsidex, -⟩ := final_side G hdata hreads hstart hcell htube hside hin hq0 hw ht R
  have hz := zAct_pos
  have hz' : zAct ≤ 52 / 10 ^ 8 := by norm_num [zAct]
  have hx0 (k : Fin 6) : 0 ≤ G.x r k := (G.realPath r).property.1 k
  have hr0 (k : Fin 6) : 0 ≤ G.r r k () := (G.realPath r).property.2 k ()
  have hrc (k : Fin 6) : G.r r k () ≤ 901 / 1000 := by
    have := (form_caps G hdata hstart hcell hrH k).2; norm_num [zAct] at this ⊢; linarith
  have hu (i : Fin 6) (hi : i.val < 2) : G.input r i = 0 := by
    rcases fin_lt_two hi with rfl | rfl
    · exact (hf0 r ⟨hr.1, hr.2.trans_le ht.2⟩).1
    · exact (hf0 r ⟨hr.1, hr.2.trans_le ht.2⟩).2
  have hD (i : Fin 6) (hi : i.val < 2) := ab_drive G hdata hstart hcell htube hside hrH i (hu i hi) le_rfl
  have hDs (i : Fin 6) (hi : 2 ≤ i.val) :
      A617PaperConsumers.Formation.drive (G.input r i) (G.pulse r i) (G.v r i) = 0 := by
    rw [hside r hrH i hi, hpulse r hr0t i hi, drive_zero_zero]
  have hS : G.x r 0 + G.x r 1 ≤ 762 / 1000 := by
    linarith [R.act r hrI 0 (by decide), R.act r hrI 1 (by decide)]
  have hsx (k : Fin 6) (hk : 2 ≤ k.val) := (hsidex r hr0t k hk).1
  have tAB (i k : Fin 6) (hi : i.val < 2) (hk : k.val < 2) :
      -(4 / 10000 * G.x r k) ≤ G.W r i k * G.x r k ∧ G.W r i k * G.x r k ≤ 291 / 1000 * G.x r k := by
    have hl := R.lower r hrI i k; have hu' := R.upper r hrI i k
    unfold finalLow at hl; unfold finalCap at hu'
    rw [ite_eq_left ⟨hi, hk⟩] at hl hu'
    exact ⟨by nlinarith [hx0 k], mul_le_mul_of_nonneg_right hu' (hx0 k)⟩
  have tS (i k : Fin 6) (hk : 2 ≤ k.val) :
      -(404 / 100 * zAct) ≤ G.W r i k * G.x r k ∧ G.W r i k * G.x r k ≤ 6 / 1000 * zAct := by
    have hl := (finalLow_ge i k).trans (R.lower r hrI i k)
    have hu' : G.W r i k ≤ 6 / 1000 := by
      have := R.upper r hrI i k; unfold finalCap at this
      rw [ite_eq_right (by omega), ite_eq_right (by omega)] at this; exact this
    have := term_bounds (by norm_num) (by norm_num) ⟨hl, hu'⟩ ⟨hx0 k, hsx k hk⟩
    constructor <;> linarith [this.1, this.2]
  have tC (k : Fin 6) (hk : k.val < 2) :
      -(404 / 100 * G.x r k) ≤ G.W r 2 k * G.x r k ∧ G.W r 2 k * G.x r k ≤ 0 := by
    have hl := (finalLow_ge 2 k).trans (R.lower r hrI 2 k)
    have hu' : G.W r 2 k ≤ -(4 / 10) := by
      have := R.upper r hrI 2 k; unfold finalCap at this
      rw [ite_eq_right (by omega), ite_eq_left ⟨rfl, hk⟩] at this; exact this
    exact ⟨by nlinarith [hx0 k], by nlinarith [hx0 k]⟩
  have tP (i k : Fin 6) (hi : 3 ≤ i.val) (hk : k.val < 2) :
      -(6 / 1000 * G.x r k) ≤ G.W r i k * G.x r k ∧ G.W r i k * G.x r k ≤ 6 / 1000 * G.x r k := by
    have hl := R.lower r hrI i k; have hu' := R.upper r hrI i k
    unfold finalLow at hl; unfold finalCap at hu'
    rw [ite_eq_right (by omega), ite_eq_left hi] at hl
    rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hu'
    exact ⟨by nlinarith [hx0 k], by nlinarith [hx0 k]⟩
  have tPs (i k : Fin 6) (hi : 3 ≤ i.val) (hk : 2 ≤ k.val) :
      -(6 / 1000 * zAct) ≤ G.W r i k * G.x r k ∧ G.W r i k * G.x r k ≤ 6 / 1000 * zAct := by
    have hl := R.lower r hrI i k; have hu' := R.upper r hrI i k
    unfold finalLow at hl; unfold finalCap at hu'
    rw [ite_eq_right (by omega), ite_eq_left hi] at hl
    rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hu'
    have := term_bounds (by norm_num) (by norm_num) ⟨hl, hu'⟩ ⟨hx0 k, hsx k hk⟩
    constructor <;> linarith [this.1, this.2]
  have hEab (i : Fin 6) (hi : i.val < 2) : -(291 / 1000 * (G.x r 0 + G.x r 1) + 1 / 10 ^ 7) ≤ actualError G i r ∧
      actualError G i r ≤ 104 / 10000 := by
    rw [form_error G hdata, sum_six]
    have a0 := tAB i 0 hi (by decide); have a1 := tAB i 1 hi (by decide)
    have a2 := tS i 2 (by decide); have a3 := tS i 3 (by decide)
    have a4 := tS i 4 (by decide); have a5 := tS i 5 (by decide)
    have d := hD i hi
    constructor <;> nlinarith [hx0 0, hx0 1]
  have hEc : -(1 / 10 ^ 7) ≤ actualError G 2 r ∧ actualError G 2 r ≤ 404 / 100 * (G.x r 0 + G.x r 1) + 1 / 10 ^ 5 := by
    rw [form_error G hdata, sum_six, hDs 2 (by decide)]
    have a0 := tC 0 (by decide); have a1 := tC 1 (by decide)
    have a2 := tS 2 2 (by decide); have a3 := tS 2 3 (by decide)
    have a4 := tS 2 4 (by decide); have a5 := tS 2 5 (by decide)
    constructor <;> nlinarith
  have hEs (i : Fin 6) (hi : 3 ≤ i.val) : |actualError G i r| ≤ 6 / 1000 * (G.x r 0 + G.x r 1) + 1 / 10 ^ 7 := by
    rw [form_error G hdata, sum_six, hDs i (by omega)]
    have a0 := tP i 0 hi (by decide); have a1 := tP i 1 hi (by decide)
    have a2 := tPs i 2 hi (by decide); have a3 := tPs i 3 hi (by decide)
    have a4 := tPs i 4 hi (by decide); have a5 := tPs i 5 hi (by decide)
    rw [abs_le]; constructor <;> nlinarith
  have hJ0 (k : Fin 6) : 0 ≤ G.J r k := G.data.transform.nonneg _
  have hJab (i : Fin 6) (hi : i.val < 2) : G.J r i ≤ 1091 / 100000 + 291 / 1000 * (G.x r 0 + G.x r 1) := by
    rw [form_raw G hdata, sum_six]
    have a0 := tAB i 0 hi (by decide); have a1 := tAB i 1 hi (by decide)
    have a2 := tS i 2 (by decide); have a3 := tS i 3 (by decide)
    have a4 := tS i 4 (by decide); have a5 := tS i 5 (by decide)
    have d := hD i hi
    have hri := hrc i
    apply max_le _ (by linarith [hx0 0, hx0 1]); nlinarith
  refine ⟨hEab, hEc, hEs, fun i hi ↦ ⟨?_, fun hsmall ↦ ?_⟩⟩
  · rw [form_target G hdata]
    apply (A617PaperConsumers.full_target_le (G.J r) (by norm_num) (fun k ↦ hJ0 k) (by norm_num) i).mpr
    rw [A617PaperConsumers.pool_six]
    have := hJab i hi
    rcases fin_lt_two hi with rfl | rfl <;> nlinarith [hJ0 0, hJ0 1, hJ0 2, hJ0 3, hJ0 4, hJ0 5]
  · rw [form_target G hdata]
    apply le_antisymm _ (le_max_right _ _)
    apply (A617PaperConsumers.full_target_le (G.J r) (by norm_num) (fun k ↦ hJ0 k) le_rfl i).mpr
    rw [A617PaperConsumers.pool_six]
    have := hJab i hi
    rcases fin_lt_two hi with rfl | rfl <;> nlinarith [hJ0 0, hJ0 1, hJ0 2, hJ0 3, hJ0 4, hJ0 5]

end
end MindFormal.A705SupportPrograms.Shared
