import MindFormal.Example.A705SupportPrograms.SharedFormStrongBox

set_option linter.style.header false
set_option linter.style.longLine false

/-! Inside the strong box: every prediction error's band, the traces, and the `A`/`B` activity floor
`.378` from the first second. -/
namespace MindFormal.A705SupportPrograms.Shared
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable (G : PhysicalGlobalData 6 2 Unit Unit)
  (hdata : G.data = canonicalPresenceData (mind amplitude).drift)
  (hreads : G.reads = (mind amplitude).reads)
  (hstart : G.state 0 = (A617PaperConsumers.Formation.start : PhysicalState 6 2 Unit Unit).val)
  (hcell : ∀ k < cellCount, ∀ r ∈ Icc ((k : ℝ) / 100) ((k + 1 : ℝ) / 100), ∀ i : Fin 6,
    |G.driver r.toNNReal (actRow i) - G.driver ((k : ℝ) / 100).toNNReal (actRow i)| ≤ 5 / 10 ^ 8)
  (htube : ∀ r ∈ Icc (0 : ℝ) (140183 / 10), ∀ d : RelVal, |G.driver r.toNNReal (relValRow d)| ≤ 1 / 20000)
  (hside : ∀ s ∈ Icc (0 : ℝ) (140183 / 10), ∀ i : Fin 6, 2 ≤ i.val → G.input s i = 0)
  (hin : ∀ s ∈ Icc (0 : ℝ) 4000, G.input s 0 = 100 ∧ G.input s 1 = 100)

theorem fin_lt_two {i : Fin 6} (hi : i.val < 2) : i = 0 ∨ i = 1 := by
  rcases (show i.val = 0 ∨ i.val = 1 by omega) with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

set_option maxHeartbeats 1000000 in
-- The six-content case expansions of the prediction bounds are long linear arithmetic.
include hdata hreads hstart hcell htube hside hin in
/-- The prediction errors inside the strong box. -/
theorem strong_errors {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 4000) (R : StrongBox G t) {r : ℝ} (hr : r ∈ Icc 0 t)
    (i : Fin 6) :
    (i.val < 2 → 9639 / 100 ≤ actualError G i r ∧ actualError G i r ≤ 10362 / 100) ∧
    (i = 2 → -(1 / 10 ^ 7 : ℝ) ≤ actualError G i r ∧ actualError G i r ≤ 361 / 100) ∧
    (3 ≤ i.val → |actualError G i r| ≤ 2 / 1000) := by
  obtain ⟨hpulse, -, hsidex, -, -⟩ := strong_facts G hdata hreads hstart hcell htube hside hin ht R
  have hrH : r ∈ Icc (0 : ℝ) (140183 / 10) := ⟨hr.1, hr.2.trans (ht.2.trans (by norm_num))⟩
  have hz := zAct_pos
  have hz' : zAct ≤ 1 / 10 ^ 6 := by norm_num [zAct]
  have hports (b : Fin 2) : 2 ≤ (A617PaperConsumers.Formation.port b).val := by
    simp [A617PaperConsumers.Formation.port]; omega
  have hvals := form_values G hdata hstart hcell htube hrH
    (fun s hs b ↦ hside s ⟨hs.1.le, hs.2.trans hrH.2⟩ _ (hports b))
  have hx0 (k : Fin 6) : 0 ≤ G.x r k := (G.realPath r).property.1 k
  -- the six prediction terms
  have hlowA (k : Fin 6) (hi : i.val ≤ 2) : -(401 / 100 : ℝ) ≤ G.W r i k := by
    have := R.lower r hr i k; unfold strongLow at this; rwa [ite_eq_right (by omega)] at this
  have hxA (k : Fin 6) (hk : k.val < 2) : 0 ≤ G.x r k ∧ G.x r k ≤ 45 / 100 := ⟨hx0 k, R.act r hr k hk⟩
  have hxS (k : Fin 6) (hk : 2 ≤ k.val) : 0 ≤ G.x r k ∧ G.x r k ≤ zAct := ⟨hx0 k, (hsidex r hr k hk).1⟩
  rw [form_error G hdata, sum_six]
  refine ⟨fun hi ↦ ?_, fun hi ↦ ?_, fun hi ↦ ?_⟩
  · have hu : G.input r i = 100 := by
      rcases fin_lt_two hi with rfl | rfl
      · exact (hin r ⟨hr.1, hr.2.trans ht.2⟩).1
      · exact (hin r ⟨hr.1, hr.2.trans ht.2⟩).2
    have hD := drive_close (u := 100) (q := G.pulse r i) (by norm_num) (G.pulse_mem r i) (G.v r i) (hvals i)
    have hq : 0 ≤ G.pulse r i ∧ G.pulse r i ≤ 1 := by
      rcases G.pulse_mem r i with he | he <;> (rw [he]; norm_num)
    have hcapAB (k : Fin 6) (hk : k.val < 2) : G.W r i k ≤ 401 / 100 := by
      have := R.upper r hr i k; unfold strongCap at this; rwa [ite_eq_left ⟨hi, hk⟩] at this
    have hcapS (k : Fin 6) (hk : 2 ≤ k.val) : G.W r i k ≤ 2 / 1000 := by
      have := R.upper r hr i k; rwa [strongCap_AB_side hi hk] at this
    have t0 := term_bounds (by norm_num) (by norm_num) ⟨hlowA 0 (by omega), hcapAB 0 (by decide)⟩ (hxA 0 (by decide))
    have t1 := term_bounds (by norm_num) (by norm_num) ⟨hlowA 1 (by omega), hcapAB 1 (by decide)⟩ (hxA 1 (by decide))
    have t2 := term_bounds (by norm_num) (by norm_num) ⟨hlowA 2 (by omega), hcapS 2 (by decide)⟩ (hxS 2 (by decide))
    have t3 := term_bounds (by norm_num) (by norm_num) ⟨hlowA 3 (by omega), hcapS 3 (by decide)⟩ (hxS 3 (by decide))
    have t4 := term_bounds (by norm_num) (by norm_num) ⟨hlowA 4 (by omega), hcapS 4 (by decide)⟩ (hxS 4 (by decide))
    have t5 := term_bounds (by norm_num) (by norm_num) ⟨hlowA 5 (by omega), hcapS 5 (by decide)⟩ (hxS 5 (by decide))
    rw [hu]
    constructor <;> nlinarith [t0.1, t0.2, t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2,
      hD.1, hD.2, hq.1, hq.2]
  · subst hi
    rw [hside r hrH 2 (by decide), hpulse r hr 2 (by decide), drive_zero_zero]
    have hcapC (k : Fin 6) (hk : k.val < 2) : G.W r 2 k ≤ -1 := by
      have := R.upper r hr 2 k; rwa [strongCap_C hk] at this
    have hcapS (k : Fin 6) (hk : 2 ≤ k.val) : G.W r 2 k ≤ 2 / 1000 :=
      (R.upper r hr 2 k).trans (strongCap_side (by decide) k)
    have t0 := term_bounds (lo := -(401 / 100)) (hi := 0) (by norm_num) le_rfl
      ⟨hlowA 0 (by decide), (hcapC 0 (by decide)).trans (by norm_num)⟩ (hxA 0 (by decide))
    have t1 := term_bounds (lo := -(401 / 100)) (hi := 0) (by norm_num) le_rfl
      ⟨hlowA 1 (by decide), (hcapC 1 (by decide)).trans (by norm_num)⟩ (hxA 1 (by decide))
    have t2 := term_bounds (by norm_num) (by norm_num) ⟨hlowA 2 (by decide), hcapS 2 (by decide)⟩ (hxS 2 (by decide))
    have t3 := term_bounds (by norm_num) (by norm_num) ⟨hlowA 3 (by decide), hcapS 3 (by decide)⟩ (hxS 3 (by decide))
    have t4 := term_bounds (by norm_num) (by norm_num) ⟨hlowA 4 (by decide), hcapS 4 (by decide)⟩ (hxS 4 (by decide))
    have t5 := term_bounds (by norm_num) (by norm_num) ⟨hlowA 5 (by decide), hcapS 5 (by decide)⟩ (hxS 5 (by decide))
    constructor <;> nlinarith [t0.1, t0.2, t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2]
  · rw [hside r hrH i (by omega), hpulse r hr i (by omega), drive_zero_zero]
    have hW (k : Fin 6) : -(2 / 1000 : ℝ) ≤ G.W r i k ∧ G.W r i k ≤ 2 / 1000 := by
      constructor
      · have := R.lower r hr i k; unfold strongLow at this; rwa [ite_eq_left hi] at this
      · exact (R.upper r hr i k).trans (strongCap_side (by omega) k)
    have ta (k : Fin 6) (hk : k.val < 2) := term_bounds (by norm_num) (by norm_num) (hW k) (hxA k hk)
    have ts (k : Fin 6) (hk : 2 ≤ k.val) := term_bounds (by norm_num) (by norm_num) (hW k) (hxS k hk)
    have t0 := ta 0 (by decide); have t1 := ta 1 (by decide)
    have t2 := ts 2 (by decide); have t3 := ts 3 (by decide)
    have t4 := ts 4 (by decide); have t5 := ts 5 (by decide)
    rw [abs_le]
    constructor <;> nlinarith [t0.1, t0.2, t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2]

include hstart in
/-- Traces inside the strong box: `A`, `B` below `.45`. -/
theorem strong_traces {t : ℝ} (R : StrongBox G t) {r : ℝ} (hr : r ∈ Icc 0 t)
    (j : Fin 6) (hj : j.val < 2) : G.r r j () ≤ 45 / 100 :=
  A617PaperConsumers.single_trace_cap G j () le_rfl hr.1
    (by rw [show mindTrace (G.state 0) j () = G.r 0 j () from rfl, start_trace G hstart j]; norm_num)
    (fun s hs ↦ R.act s ⟨hs.1, hs.2.trans hr.2⟩ j hj)

set_option maxHeartbeats 1000000 in
-- The six-content case expansions of the prediction bounds are long linear arithmetic.
include hdata hreads hstart hcell htube hside hin in
/-- From the first second, `A` and `B` stay above `.378`. -/
theorem strong_floor {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 4000) (R : StrongBox G t) {r : ℝ} (hr : r ∈ Icc 1 t)
    (i : Fin 6) (hi : i.val < 2) : 378 / 1000 ≤ G.x r i := by
  obtain ⟨-, -, -, -, htarg⟩ := strong_facts G hdata hreads hstart hcell htube hside hin ht R
  have h := (act_band_at G hdata hcell 0 (t := r) (by norm_num; linarith [hr.1])
    (hr.2.trans (ht.2.trans (by norm_num))) i (lo := 379 / 1000) (hi := 416 / 1000) (by norm_num) (by norm_num)
    (fun q hq ↦ htarg q ⟨by have := hq.1; simp only [Nat.cast_zero, zero_div] at this; linarith,
      hq.2.trans hr.2⟩ i hi)).2
  simp only [Nat.cast_zero, zero_div, sub_zero] at h
  rw [start_activity G hstart i] at h
  have he : Real.exp (-100 * r) ≤ Real.exp (-100) := Real.exp_le_exp.mpr (by linarith [hr.1])
  have he100 : Real.exp (-100) ≤ 1 / 10 ^ 6 := by
    have h1 := Real.add_one_le_exp (100 : ℝ)
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have : (10 ^ 6 : ℝ) ≤ Real.exp 100 := by
      have h2 := Real.pow_div_factorial_le_exp (100 : ℝ) (by norm_num) 4
      norm_num [Nat.factorial] at h2
      linarith
    simpa using this
  have hz' : zAct ≤ 1 / 10 ^ 6 := by norm_num [zAct]
  have hm : max (379 / 1000 - 0 : ℝ) 0 = 379 / 1000 := by norm_num
  rw [hm] at h
  nlinarith

end
end MindFormal.A705SupportPrograms.Shared
