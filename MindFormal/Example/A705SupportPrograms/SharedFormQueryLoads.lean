import MindFormal.Example.A705SupportPrograms.SharedFormQueryClosure

set_option linter.style.header false
set_option linter.style.longLine false

/-! The query phase's raw inputs inside the query box (each `A`/`B` input within `.0175` of its
external input plus its block terms, each side input below `.016`) and activity windows after
time 14000 (upper and lower comparisons with error `4·10⁻⁴`). -/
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
  {Bb : ℝ} (Q : QueryEntry G Bb)

include hdata hreads hstart hcell htube hside Q in
/-- Raw inputs in the query box. -/
theorem query_loads {τ X t : ℝ} (hX : X ≤ 45 / 100) (ht : t ∈ Icc (14010 : ℝ) (140183 / 10)) (R : QueryBox G τ X t)
    {r : ℝ} (hr : r ∈ Icc (14010 : ℝ) t) :
    (∀ i : Fin 6, i.val < 2 → G.input r i + G.W r i 0 * G.x r 0 + G.W r i 1 * G.x r 1 - 7 / 1000 ≤ G.J r i ∧
      G.J r i ≤ max (G.input r i + 175 / 10000 + G.W r i 0 * G.x r 0 + G.W r i 1 * G.x r 1) 0) ∧
    (∀ i : Fin 6, 2 ≤ i.val → G.J r i ≤ 16 / 1000) := by
  obtain ⟨hpulse, -, hsidex, htr, hWb⟩ := query_facts G hdata hreads hstart hcell hside Q hX ht R
  have hz := zq_le
  have hzq0 : 0 ≤ zq := by unfold zq; have := zAct_pos; positivity
  have hrH : r ∈ Icc (0 : ℝ) (140183 / 10) := ⟨by linarith [hr.1], hr.2.trans ht.2⟩
  have hx (k : Fin 6) : 0 ≤ G.x r k := (G.realPath r).property.1 k
  have hside_term (i k : Fin 6) (hk : 2 ≤ k.val) : |G.W r i k * G.x r k| ≤ 43 / 10 * zq := by
    rw [abs_mul, abs_of_nonneg (hx k)]
    have h := hWb r hr i k
    rw [ite_eq_right (by omega)] at h
    exact mul_le_mul h (hsidex r hr k hk).1 (hx k) (by norm_num)
  have hs2 (i : Fin 6) := abs_le.mp (hside_term i 2 (by decide))
  have hs3 (i : Fin 6) := abs_le.mp (hside_term i 3 (by decide))
  have hs4 (i : Fin 6) := abs_le.mp (hside_term i 4 (by decide))
  have hs5 (i : Fin 6) := abs_le.mp (hside_term i 5 (by decide))
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have hu := Q.input r ⟨hr.1, hr.2.trans ht.2⟩ i hi
    have hD : G.input r i ≤ A617PaperConsumers.Formation.drive (G.input r i) (G.pulse r i) (G.v r i) ∧
        A617PaperConsumers.Formation.drive (G.input r i) (G.pulse r i) (G.v r i) ≤ G.input r i + 1 / 100 + 5 / 10 ^ 6 := by
      rcases hu with hu | hu
      · have := ab_drive G hdata hstart hcell htube hside hrH i hu le_rfl
        rw [hu]; rw [hu] at this; exact this
      · have := ab_drive G hdata hstart hcell htube hside hrH i hu (by norm_num)
        rw [hu]; rw [hu] at this; exact this
    have hri := htr r hr i
    have hri0 : 0 ≤ G.r r i () := (G.realPath r).property.2 i ()
    rw [form_raw G hdata, sum_six]
    have a2 := hs2 i; have a3 := hs3 i; have a4 := hs4 i; have a5 := hs5 i
    constructor
    · apply le_max_of_le_left; linarith [a2.1, a3.1, a4.1, a5.1]
    · apply max_le_max_right; linarith [a2.2, a3.2, a4.2, a5.2]
  · have hterm (k : Fin 6) : G.W r i k * G.x r k ≤ 17 / 1000 * G.x r k := by
      have h1 := R.rel r hr i k
      unfold qtol at h1
      rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h1
      by_cases hC : i = 2 ∧ k.val < 2
      · obtain ⟨rfl, hk⟩ := hC
        have := Q.rowC k hk
        have hW : G.W r 2 k ≤ 0 := by linarith [(abs_le.mp h1).2]
        nlinarith [hx k]
      · have := Q.rowS i k hi hC
        have hW : G.W r i k ≤ 17 / 1000 := by linarith [(abs_le.mp h1).2]
        exact mul_le_mul_of_nonneg_right hW (hx k)
    have hri := (hsidex r hr i hi).2
    rw [form_raw G hdata, hside r hrH i hi, hpulse r ⟨by linarith [hr.1], hr.2⟩ i hi, drive_zero_zero, sum_six]
    apply max_le _ (by norm_num)
    have := hterm 0; have := hterm 1; have := hterm 2; have := hterm 3; have := hterm 4; have := hterm 5
    have := R.act r hr 0 (by decide); have := R.act r hr 1 (by decide)
    have := (hsidex r hr 2 (by decide)).1; have := (hsidex r hr 3 (by decide)).1
    have := (hsidex r hr 4 (by decide)).1; have := (hsidex r hr 5 (by decide)).1
    linarith

include hdata hcell in
/-- An activity's upper comparison on a window after time 14000. -/
theorem late_upper (i : Fin 6) {c t h : ℝ} (hc : 14000 ≤ c) (hct : c ≤ t) (htH : t ≤ 140183 / 10)
    (hT : ∀ r ∈ Ioo c t, G.target i r ≤ h) :
    G.x t i ≤ Real.exp (-100 * (t - c)) * G.x c i + (1 - Real.exp (-100 * (t - c))) * h + 4 / 10 ^ 4 := by
  have hν : G.data.activity.ν = 100 := (physical_constants G hdata).1
  have hb := restarted_level G i (h := h) (c := c) (t := t) (δ := 2 / 10 ^ 4) (by linarith) hct
    (fun q hq ↦ late_noise G hcell hc ⟨hq.1, by linarith [hq.2]⟩ i) hT
  rw [hν, show mindActivity (G.state t) i = G.x t i from rfl,
    show mindActivity (G.state c) i = G.x c i from rfl] at hb
  linarith

include hdata hcell in
/-- An activity's lower comparison on a window after time 14000: `.9932 z - 4·10⁻⁴` after `.05`. -/
theorem late_lower (i : Fin 6) {c t z : ℝ} (hc : 14000 ≤ c) (hct : c + 5 / 100 ≤ t) (htH : t ≤ 140183 / 10)
    (hz : 0 ≤ z) (hz' : z ≤ 45 / 100)
    (hT : ∀ r ∈ Ioc c t, z ≤ G.target i r ∧ G.target i r ≤ 45 / 100) :
    9932 / 10000 * z - 4 / 10 ^ 4 ≤ G.x t i := by
  have hν : G.data.activity.ν = 100 := (physical_constants G hdata).1
  have hb := (G.activity_from_bounds i (a := c) (t := t) (lo := z) (hi := 45 / 100) (b := 2 / 10 ^ 4)
    (by linarith) (by linarith) hz (by norm_num) hz' (by norm_num) hT
    (fun q hq ↦ late_noise G hcell hc ⟨hq.1, by linarith [hq.2]⟩ i)).1
  rw [hν] at hb
  change z + (G.x c i - z) * Real.exp (-100 * (t - c)) - 2 * (2 / 10 ^ 4) ≤ G.x t i at hb
  have he : Real.exp (-100 * (t - c)) ≤ Real.exp (-5) := Real.exp_le_exp.mpr (by linarith)
  have he5 : Real.exp (-5) ≤ 68 / 10000 := by
    have h := pow_le_pow_left₀ (Real.exp_pos (-1)).le exp_neg_one_le 5
    have he' : Real.exp (-5) = Real.exp (-1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    rw [he']; exact h.trans (by norm_num)
  have hxc : 0 ≤ G.x c i := (G.realPath c).property.1 i
  have hp := Real.exp_pos (-100 * (t - c))
  nlinarith [mul_le_mul_of_nonneg_left (he.trans he5) hz, mul_nonneg hxc hp.le]

end
end MindFormal.A705SupportPrograms.Shared
