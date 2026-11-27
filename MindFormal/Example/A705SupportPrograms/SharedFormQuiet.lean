import MindFormal.Example.A705SupportPrograms.SharedFormSide

set_option linter.style.header false
set_option linter.style.longLine false

/-! 06.14's quiet phase after the strong pairing: with both primary inputs zero after time 4000,
the box (block in `[1.35, 1.45]`, the `C` row's `A`/`B` entries below `-1/2`, side rows within
`.003`, side activities below `.001`, `A`/`B` activities under `ψ(s) = .41 e^{-1.3(s-4000)} + 10⁻⁶`)
holds through any quiet end up to 14010, and the block stays in `[1.364, 1.432]`. -/
namespace MindFormal.A705SupportPrograms.Shared
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def quietCap (i j : Fin 6) : ℝ :=
  if i.val < 2 ∧ j.val < 2 then 145 / 100 else if i = 2 ∧ j.val < 2 then -(1 / 2) else 3 / 1000

def quietLow (i j : Fin 6) : ℝ :=
  if i.val < 2 ∧ j.val < 2 then 135 / 100 else if 3 ≤ i.val then -(3 / 1000) else -(402 / 100)

def qpsi : ℝ → ℝ := psi 4000 (41 / 100)

structure QuietBox (G : PhysicalGlobalData 6 2 Unit Unit) (t : ℝ) : Prop where
  lower : ∀ r ∈ Icc 4000 t, ∀ i j, quietLow i j ≤ G.W r i j
  upper : ∀ r ∈ Icc 4000 t, ∀ i j, G.W r i j ≤ quietCap i j
  quiet : ∀ r ∈ Icc 4000 t, ∀ i : Fin 6, 2 ≤ i.val → G.x r i ≤ 1 / 1000
  act : ∀ r ∈ Icc 4000 t, ∀ i : Fin 6, i.val < 2 → G.x r i ≤ qpsi r

theorem quietCap_side {i : Fin 6} (hi : 2 ≤ i.val) (k : Fin 6) : quietCap i k ≤ 3 / 1000 := by
  unfold quietCap; split_ifs <;> first | omega | norm_num

theorem quietLow_ge (i j : Fin 6) : -(402 / 100 : ℝ) ≤ quietLow i j := by
  unfold quietLow; split_ifs <;> norm_num

theorem quietCap_le (i j : Fin 6) : quietCap i j ≤ 145 / 100 := by
  unfold quietCap; split_ifs <;> norm_num

theorem qpsi_le {r : ℝ} (hr : 4000 ≤ r) : qpsi r ≤ 41 / 100 + 1 / 10 ^ 6 := by
  have h := psi_anti (a := 4000) (ψ₀ := 41 / 100) (by norm_num) hr
  unfold qpsi; unfold psi at h ⊢; simpa using h

variable (G : PhysicalGlobalData 6 2 Unit Unit)
  (hdata : G.data = canonicalPresenceData (mind amplitude).drift)
  (hreads : G.reads = (mind amplitude).reads)
  (hstart : G.state 0 = (A617PaperConsumers.Formation.start : PhysicalState 6 2 Unit Unit).val)
  (hcell : ∀ k < cellCount, ∀ r ∈ Icc ((k : ℝ) / 100) ((k + 1 : ℝ) / 100), ∀ i : Fin 6,
    |G.driver r.toNNReal (actRow i) - G.driver ((k : ℝ) / 100).toNNReal (actRow i)| ≤ 5 / 10 ^ 8)
  (htube : ∀ r ∈ Icc (0 : ℝ) (140183 / 10), ∀ d : RelVal, |G.driver r.toNNReal (relValRow d)| ≤ 1 / 20000)
  (hside : ∀ s ∈ Icc (0 : ℝ) (140183 / 10), ∀ i : Fin 6, 2 ≤ i.val → G.input s i = 0)
  (hin : ∀ s ∈ Icc (0 : ℝ) 4000, G.input s 0 = 100 ∧ G.input s 1 = 100)
  {e : ℝ} (he : e ≤ 14010) (hq0 : ∀ s ∈ Ioo 4000 e, G.input s 0 = 0 ∧ G.input s 1 = 0)

include hdata hreads hstart hcell htube hside hin in
/-- Silence of the side contents through the strong and quiet boxes. -/
theorem quiet_side {t : ℝ} (ht : t ∈ Icc (4000 : ℝ) 14010) (R : QuietBox G t) :
    (∀ r ∈ Icc 0 t, ∀ i : Fin 6, 2 ≤ i.val → G.pulse r i = 0) ∧
    (∀ r ∈ Icc 0 t, ∀ i : Fin 6, 2 ≤ i.val → G.target i r = 0) ∧
    (∀ r ∈ Icc 0 t, ∀ i : Fin 6, 2 ≤ i.val → G.x r i ≤ zAct ∧ G.r r i () ≤ zAct) := by
  have R0 := strong_box G hdata hreads hstart hcell htube hside hin
  apply side_silent G hdata hreads hstart hcell hside ⟨by linarith [ht.1], ht.2.trans (by norm_num)⟩
  · intro r hr i hi k
    by_cases h4 : r ≤ 4000
    · exact (R0.upper r ⟨hr.1, h4⟩ i k).trans ((strongCap_side hi k).trans (by norm_num))
    · exact (R.upper r ⟨by linarith, hr.2⟩ i k).trans ((quietCap_side hi k).trans (by norm_num))
  · intro r hr i hi
    by_cases h4 : r ≤ 4000
    · exact R0.quiet r ⟨hr.1, h4⟩ i hi
    · exact R.quiet r ⟨by linarith, hr.2⟩ i hi

set_option maxHeartbeats 1000000 in
-- The six-content case expansions of the raw-input bounds are long linear arithmetic.
include hdata hreads hstart hcell htube hside hin he hq0 in
/-- Inside the quiet box, on the open window: errors of the `A`/`B`, `C` and side rows, and the
`A`/`B` targets under `.475 S`, vanishing once `S ≤ .077`. -/
theorem quiet_facts {t : ℝ} (ht : t ∈ Icc (4000 : ℝ) e) (R : QuietBox G t) {r : ℝ} (hr : r ∈ Ioo 4000 t) :
    (∀ i : Fin 6, i.val < 2 → -(145 / 100 * (G.x r 0 + G.x r 1) + 1 / 10 ^ 8) ≤ actualError G i r ∧
      actualError G i r ≤ 101 / 10000) ∧
    (-(1 / 10 ^ 8) ≤ actualError G 2 r ∧ actualError G 2 r ≤ 402 / 100 * (G.x r 0 + G.x r 1) + 1 / 10 ^ 5) ∧
    (∀ i : Fin 6, 3 ≤ i.val → |actualError G i r| ≤ 3 / 1000 * (G.x r 0 + G.x r 1) + 1 / 10 ^ 8) ∧
    (∀ i : Fin 6, i.val < 2 → G.target i r ≤ 475 / 1000 * (G.x r 0 + G.x r 1) ∧
      (G.x r 0 + G.x r 1 ≤ 77 / 1000 → G.target i r = 0)) := by
  have ht' : t ∈ Icc (4000 : ℝ) 14010 := ⟨ht.1, ht.2.trans he⟩
  have hrH : r ∈ Icc (0 : ℝ) (140183 / 10) := ⟨by linarith [hr.1], by linarith [hr.2, ht'.2]⟩
  have hrI : r ∈ Icc 4000 t := ⟨hr.1.le, hr.2.le⟩
  have hr0t : r ∈ Icc 0 t := ⟨by linarith [hr.1], hr.2.le⟩
  obtain ⟨hpulse, hsideT, hsidex⟩ := quiet_side G hdata hreads hstart hcell htube hside hin ht' R
  have hz := zAct_pos
  have hz' : zAct ≤ 52 / 10 ^ 8 := by norm_num [zAct]
  have hx0 (k : Fin 6) : 0 ≤ G.x r k := (G.realPath r).property.1 k
  have hr0 (k : Fin 6) : 0 ≤ G.r r k () := (G.realPath r).property.2 k ()
  have hrc (k : Fin 6) : G.r r k () ≤ 901 / 1000 := by
    have := (form_caps G hdata hstart hcell hrH k).2; norm_num [zAct] at this ⊢; linarith
  have hu (i : Fin 6) (hi : i.val < 2) : G.input r i = 0 := by
    rcases fin_lt_two hi with rfl | rfl
    · exact (hq0 r ⟨hr.1, hr.2.trans_le ht.2⟩).1
    · exact (hq0 r ⟨hr.1, hr.2.trans_le ht.2⟩).2
  have hD (i : Fin 6) (hi : i.val < 2) := ab_drive G hdata hstart hcell htube hside hrH i (hu i hi) le_rfl
  have hDs (i : Fin 6) (hi : 2 ≤ i.val) :
      A617PaperConsumers.Formation.drive (G.input r i) (G.pulse r i) (G.v r i) = 0 := by
    rw [hside r hrH i hi, hpulse r hr0t i hi, drive_zero_zero]
  have hψ := qpsi_le hr.1.le
  have hS : G.x r 0 + G.x r 1 ≤ 83 / 100 := by
    linarith [R.act r hrI 0 (by decide), R.act r hrI 1 (by decide)]
  -- the products of links and activities
  have hsx (k : Fin 6) (hk : 2 ≤ k.val) := (hsidex r hr0t k hk).1
  have tAB (i k : Fin 6) (hi : i.val < 2) (hk : k.val < 2) :
      135 / 100 * G.x r k ≤ G.W r i k * G.x r k ∧ G.W r i k * G.x r k ≤ 145 / 100 * G.x r k := by
    have hl := R.lower r hrI i k; have hu' := R.upper r hrI i k
    unfold quietLow at hl; unfold quietCap at hu'
    rw [ite_eq_left ⟨hi, hk⟩] at hl hu'
    exact ⟨mul_le_mul_of_nonneg_right hl (hx0 k), mul_le_mul_of_nonneg_right hu' (hx0 k)⟩
  have tS (i k : Fin 6) (hk : 2 ≤ k.val) :
      -(402 / 100 * zAct) ≤ G.W r i k * G.x r k ∧ G.W r i k * G.x r k ≤ 3 / 1000 * zAct := by
    have hl := (quietLow_ge i k).trans (R.lower r hrI i k)
    have hu' : G.W r i k ≤ 3 / 1000 := by
      have := R.upper r hrI i k; unfold quietCap at this
      rw [ite_eq_right (by omega), ite_eq_right (by omega)] at this; exact this
    have := term_bounds (by norm_num) (by norm_num) ⟨hl, hu'⟩ ⟨hx0 k, hsx k hk⟩
    constructor <;> linarith [this.1, this.2]
  have tC (k : Fin 6) (hk : k.val < 2) :
      -(402 / 100 * G.x r k) ≤ G.W r 2 k * G.x r k ∧ G.W r 2 k * G.x r k ≤ 0 := by
    have hl := (quietLow_ge 2 k).trans (R.lower r hrI 2 k)
    have hu' : G.W r 2 k ≤ -(1 / 2) := by
      have := R.upper r hrI 2 k; unfold quietCap at this
      rw [ite_eq_right (by omega), ite_eq_left ⟨rfl, hk⟩] at this; exact this
    exact ⟨by nlinarith [hx0 k], by nlinarith [hx0 k]⟩
  have tP (i k : Fin 6) (hi : 3 ≤ i.val) (hk : k.val < 2) :
      -(3 / 1000 * G.x r k) ≤ G.W r i k * G.x r k ∧ G.W r i k * G.x r k ≤ 3 / 1000 * G.x r k := by
    have hl := R.lower r hrI i k; have hu' := R.upper r hrI i k
    unfold quietLow at hl; unfold quietCap at hu'
    rw [ite_eq_right (by omega), ite_eq_left hi] at hl
    rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hu'
    exact ⟨by nlinarith [hx0 k], by nlinarith [hx0 k]⟩
  have tPs (i k : Fin 6) (hi : 3 ≤ i.val) (hk : 2 ≤ k.val) :
      -(3 / 1000 * zAct) ≤ G.W r i k * G.x r k ∧ G.W r i k * G.x r k ≤ 3 / 1000 * zAct := by
    have hl := R.lower r hrI i k; have hu' := R.upper r hrI i k
    unfold quietLow at hl; unfold quietCap at hu'
    rw [ite_eq_right (by omega), ite_eq_left hi] at hl
    rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hu'
    have := term_bounds (by norm_num) (by norm_num) ⟨hl, hu'⟩ ⟨hx0 k, hsx k hk⟩
    constructor <;> linarith [this.1, this.2]
  have hdecide : (2 : ℕ) ≤ (2 : Fin 6).val ∧ (2 : ℕ) ≤ (3 : Fin 6).val ∧ (2 : ℕ) ≤ (4 : Fin 6).val ∧
      (2 : ℕ) ≤ (5 : Fin 6).val := by decide
  -- A/B errors
  have hEab (i : Fin 6) (hi : i.val < 2) : -(145 / 100 * (G.x r 0 + G.x r 1) + 1 / 10 ^ 8) ≤ actualError G i r ∧
      actualError G i r ≤ 101 / 10000 := by
    rw [form_error G hdata, sum_six]
    have a0 := tAB i 0 hi (by decide); have a1 := tAB i 1 hi (by decide)
    have a2 := tS i 2 (by decide); have a3 := tS i 3 (by decide)
    have a4 := tS i 4 (by decide); have a5 := tS i 5 (by decide)
    have d := hD i hi
    constructor <;> nlinarith [hx0 0, hx0 1]
  have hEc : -(1 / 10 ^ 8) ≤ actualError G 2 r ∧ actualError G 2 r ≤ 402 / 100 * (G.x r 0 + G.x r 1) + 1 / 10 ^ 5 := by
    rw [form_error G hdata, sum_six, hDs 2 (by decide)]
    have a0 := tC 0 (by decide); have a1 := tC 1 (by decide)
    have a2 := tS 2 2 (by decide); have a3 := tS 2 3 (by decide)
    have a4 := tS 2 4 (by decide); have a5 := tS 2 5 (by decide)
    constructor <;> nlinarith
  have hEs (i : Fin 6) (hi : 3 ≤ i.val) : |actualError G i r| ≤ 3 / 1000 * (G.x r 0 + G.x r 1) + 1 / 10 ^ 8 := by
    rw [form_error G hdata, sum_six, hDs i (by omega)]
    have a0 := tP i 0 hi (by decide); have a1 := tP i 1 hi (by decide)
    have a2 := tPs i 2 hi (by decide); have a3 := tPs i 3 hi (by decide)
    have a4 := tPs i 4 hi (by decide); have a5 := tPs i 5 hi (by decide)
    rw [abs_le]; constructor <;> nlinarith
  -- A/B raw inputs and targets
  have hJ0 (k : Fin 6) : 0 ≤ G.J r k := G.data.transform.nonneg _
  have hJab (i : Fin 6) (hi : i.val < 2) : 135 / 100 * (G.x r 0 + G.x r 1) - 1 / 10 ^ 5 ≤ G.J r i ∧
      G.J r i ≤ 145 / 100 * (G.x r 0 + G.x r 1) + 1091 / 100000 := by
    rw [form_raw G hdata, sum_six]
    have a0 := tAB i 0 hi (by decide); have a1 := tAB i 1 hi (by decide)
    have a2 := tS i 2 (by decide); have a3 := tS i 3 (by decide)
    have a4 := tS i 4 (by decide); have a5 := tS i 5 (by decide)
    have d := hD i hi
    have hri := hrc i; have hri0 := hr0 i
    constructor
    · apply le_max_of_le_left; nlinarith
    · apply max_le _ (by linarith [hx0 0, hx0 1]); nlinarith
  refine ⟨hEab, hEc, hEs, fun i hi ↦ ?_⟩
  set S := G.x r 0 + G.x r 1 with hSdef
  have hS0 : 0 ≤ S := by linarith [hx0 0, hx0 1]
  have j0 := hJab 0 (by decide); have j1 := hJab 1 (by decide)
  have n2 := hJ0 2; have n3 := hJ0 3; have n4 := hJ0 4; have n5 := hJ0 5
  rw [form_target G hdata]
  constructor
  · apply (A617PaperConsumers.full_target_le (G.J r) (by norm_num) (fun k ↦ hJ0 k) (by positivity) i).mpr
    rw [A617PaperConsumers.pool_six]
    have hq := sq_nonneg (S - 25934 / 100000)
    have hk : 0 ≤ 9 / 10 - 475 / 1000 * S := by linarith
    have hk' : 0 ≤ 1 / 10 + 475 / 1000 * S := by linarith
    have hside0 : 0 ≤ (1 / 10 + 475 / 1000 * S) * (G.J r 2 + G.J r 3 + G.J r 4 + G.J r 5) :=
      mul_nonneg hk' (by linarith)
    rcases fin_lt_two hi with rfl | rfl
    · have p1 := mul_le_mul_of_nonneg_right j0.2 hk
      have p2 := mul_le_mul_of_nonneg_left j1.1 hk'
      nlinarith
    · have p1 := mul_le_mul_of_nonneg_right j1.2 hk
      have p2 := mul_le_mul_of_nonneg_left j0.1 hk'
      nlinarith
  · intro hsmall
    apply le_antisymm _ (le_max_right _ _)
    apply (A617PaperConsumers.full_target_le (G.J r) (by norm_num) (fun k ↦ hJ0 k) le_rfl i).mpr
    rw [A617PaperConsumers.pool_six]
    rcases fin_lt_two hi with rfl | rfl <;> nlinarith

end
end MindFormal.A705SupportPrograms.Shared
