import MindFormal.Example.A705SupportPrograms.SharedFormFinalClosure
import MindFormal.Example.A617PaperConsumers.FormationInput

set_option linter.style.header false
set_option linter.style.longLine false

/-! 06.14's query phase from `T₀ = 14010`, for any preparation's entry state: relations stay
within a tolerance of their values at `T₀` (`τ` on the `A`/`B` block, `1/4` on the rest of the
`A`/`B` rows, `1/100` elsewhere), side activities below `.001`, `A`/`B` activities below `X`,
given a target cap the preparation supplies. -/
namespace MindFormal.A705SupportPrograms.Shared
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
open A617PaperConsumers.Formation (Word ready horizon wordInput readTime aperture letter presented)
attribute [local instance] Classical.decEq Classical.propDecidable

def qtol (τ : ℝ) (i j : Fin 6) : ℝ := if i.val < 2 ∧ j.val < 2 then τ else if i.val < 2 then 1 / 4 else 1 / 100

structure QueryBox (G : PhysicalGlobalData 6 2 Unit Unit) (τ X t : ℝ) : Prop where
  rel : ∀ r ∈ Icc 14010 t, ∀ i j, |G.W r i j - G.W 14010 i j| ≤ qtol τ i j
  quiet : ∀ r ∈ Icc 14010 t, ∀ i : Fin 6, 2 ≤ i.val → G.x r i ≤ 1 / 1000
  act : ∀ r ∈ Icc 14010 t, ∀ i : Fin 6, i.val < 2 → G.x r i ≤ X

theorem QueryBox.restrict {G : PhysicalGlobalData 6 2 Unit Unit} {τ X t s : ℝ} (R : QueryBox G τ X t) (hs : s ≤ t) :
    QueryBox G τ X s :=
  ⟨fun r hr ↦ R.rel r ⟨hr.1, hr.2.trans hs⟩, fun r hr ↦ R.quiet r ⟨hr.1, hr.2.trans hs⟩,
    fun r hr ↦ R.act r ⟨hr.1, hr.2.trans hs⟩⟩

/-- The query entry: the state at `T₀` and the inputs after it. -/
structure QueryEntry (G : PhysicalGlobalData 6 2 Unit Unit) (Bb : ℝ) : Prop where
  pre : ∀ r ∈ Icc 0 14010, ∀ i : Fin 6, 2 ≤ i.val → G.x r i ≤ 1 / 1000
  bound : ∀ i j : Fin 6, |G.W 14010 i j| ≤ 405 / 100
  block : ∀ i j : Fin 6, i.val < 2 → j.val < 2 → |G.W 14010 i j| ≤ Bb
  rowS : ∀ i j : Fin 6, 2 ≤ i.val → ¬(i = 2 ∧ j.val < 2) → G.W 14010 i j ≤ 6 / 1000
  rowC : ∀ j : Fin 6, j.val < 2 → G.W 14010 2 j ≤ -(4 / 10)
  act0 : ∀ i : Fin 6, i.val < 2 → G.x 14010 i ≤ 5 / 10 ^ 4
  side0 : ∀ i : Fin 6, 2 ≤ i.val → G.x 14010 i ≤ zAct ∧ G.r 14010 i () ≤ zAct
  trace0 : ∀ i : Fin 6, i.val < 2 → G.r 14010 i () ≤ 4101 / 10000
  input : ∀ s ∈ Icc (14010 : ℝ) (140183 / 10), ∀ i : Fin 6, i.val < 2 → G.input s i = 0 ∨ G.input s i = 1 / 2

def zq : ℝ := zAct + 4 / 10 ^ 4

theorem zq_le : zq ≤ 4006 / 10 ^ 7 := by norm_num [zq, zAct]

variable (G : PhysicalGlobalData 6 2 Unit Unit)
  (hdata : G.data = canonicalPresenceData (mind amplitude).drift)
  (hreads : G.reads = (mind amplitude).reads)
  (hstart : G.state 0 = (A617PaperConsumers.Formation.start : PhysicalState 6 2 Unit Unit).val)
  (hcell : ∀ k < cellCount, ∀ r ∈ Icc ((k : ℝ) / 100) ((k + 1 : ℝ) / 100), ∀ i : Fin 6,
    |G.driver r.toNNReal (actRow i) - G.driver ((k : ℝ) / 100).toNNReal (actRow i)| ≤ 5 / 10 ^ 8)
  (htube : ∀ r ∈ Icc (0 : ℝ) (140183 / 10), ∀ d : RelVal, |G.driver r.toNNReal (relValRow d)| ≤ 1 / 20000)
  (hside : ∀ s ∈ Icc (0 : ℝ) (140183 / 10), ∀ i : Fin 6, 2 ≤ i.val → G.input s i = 0)
  {Bb : ℝ} (Q : QueryEntry G Bb)

include hdata hreads hstart hcell hside Q in
/-- Inside the query box: the side contents silent, traces capped, the `A`/`B` and side errors
bounded, the `A`/`B` drive within `.0101` above the input. -/
theorem query_facts {τ X t : ℝ} (hX : X ≤ 45 / 100) (ht : t ∈ Icc (14010 : ℝ) (140183 / 10))
    (R : QueryBox G τ X t) :
    (∀ r ∈ Icc 0 t, ∀ i : Fin 6, 2 ≤ i.val → G.pulse r i = 0) ∧
    (∀ r ∈ Ioc 14010 t, ∀ i : Fin 6, 2 ≤ i.val → G.target i r = 0) ∧
    (∀ r ∈ Icc 14010 t, ∀ i : Fin 6, 2 ≤ i.val → G.x r i ≤ zq ∧ G.r r i () ≤ zq) ∧
    (∀ r ∈ Icc 14010 t, ∀ i : Fin 6, G.r r i () ≤ 45 / 100) ∧
    (∀ r ∈ Icc 14010 t, ∀ i k : Fin 6, |G.W r i k| ≤ (if i.val < 2 ∧ k.val < 2 then Bb + τ else 43 / 10)) := by
  have hbar : G.reads.awarenessBar = 1 / 20 := by
    rw [hreads]; norm_num [mind, base, A617PaperConsumers.Formation.base, RationalMind.toInstance]
  have hz := zAct_pos
  have hz' : zAct ≤ 52 / 10 ^ 8 := by norm_num [zAct]
  have hpulse : ∀ r ∈ Icc 0 t, ∀ i : Fin 6, 2 ≤ i.val → G.pulse r i = 0 := fun r hr i hi ↦
    side_pulse_zero G hreads (by linarith [ht.1]) (fun s hs k hk ↦ by
      by_cases h : s ≤ 14010
      · exact lt_of_le_of_lt (Q.pre s ⟨hs.1, h⟩ k hk) (by norm_num)
      · exact lt_of_le_of_lt (R.quiet s ⟨by linarith, hs.2⟩ k hk) (by norm_num)) hr i hi
  have hx0 r (k : Fin 6) : 0 ≤ G.x r k := (G.realPath r).property.1 k
  have hWb (r : ℝ) (hr : r ∈ Icc 14010 t) (i k : Fin 6) :
      |G.W r i k| ≤ (if i.val < 2 ∧ k.val < 2 then Bb + τ else 43 / 10) := by
    have h1 := R.rel r hr i k
    have h2 := Q.bound i k
    have habs := abs_sub_abs_le_abs_sub (G.W r i k) (G.W 14010 i k)
    unfold qtol at h1
    split_ifs at h1 ⊢ with hAB hA
    · have := Q.block i k hAB.1 hAB.2; linarith
    · linarith
    · linarith
  -- side raw inputs are small, so side targets vanish
  have hsideT : ∀ r ∈ Ioc 14010 t, ∀ i : Fin 6, 2 ≤ i.val → G.target i r = 0 := by
    intro r hr i hi
    have hrI : r ∈ Icc 14010 t := ⟨hr.1.le, hr.2⟩
    have hrH : r ∈ Icc (0 : ℝ) (140183 / 10) := ⟨by linarith [hr.1], hr.2.trans ht.2⟩
    have hJ0 (k : Fin 6) : 0 ≤ G.J r k := G.data.transform.nonneg _
    have hterm (k : Fin 6) : G.W r i k * G.x r k ≤ 17 / 1000 * G.x r k := by
      have h1 := R.rel r hrI i k
      unfold qtol at h1
      rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h1
      by_cases hC : i = 2 ∧ k.val < 2
      · obtain ⟨rfl, hk⟩ := hC
        have := Q.rowC k hk
        have hW : G.W r 2 k ≤ 0 := by linarith [(abs_le.mp h1).2]
        nlinarith [hx0 r k]
      · have := Q.rowS i k hi hC
        have hW : G.W r i k ≤ 17 / 1000 := by linarith [(abs_le.mp h1).2]
        exact mul_le_mul_of_nonneg_right hW (hx0 r k)
    have hrcap := (form_caps G hdata hstart hcell hrH i).2
    have hJ : G.J r i ≤ 1 / 10 := by
      rw [form_raw G hdata, hside r hrH i hi, hpulse r ⟨by linarith [hr.1], hr.2⟩ i hi, drive_zero_zero, sum_six]
      apply max_le _ (by norm_num)
      have := hterm 0; have := hterm 1; have := hterm 2; have := hterm 3; have := hterm 4; have := hterm 5
      have := R.act r hrI 0 (by decide); have := R.act r hrI 1 (by decide)
      have := R.quiet r hrI 2 (by decide); have := R.quiet r hrI 3 (by decide)
      have := R.quiet r hrI 4 (by decide); have := R.quiet r hrI 5 (by decide)
      norm_num [zAct] at hrcap
      linarith
    rw [form_target G hdata]
    apply le_antisymm _ (le_max_right _ _)
    apply (A617PaperConsumers.full_target_le (G.J r) (by norm_num) (fun k ↦ hJ0 k) le_rfl i).mpr
    rw [A617PaperConsumers.pool_six]
    linarith [hJ0 0, hJ0 1, hJ0 2, hJ0 3, hJ0 4, hJ0 5]
  have hν : G.data.activity.ν = 100 := (physical_constants G hdata).1
  have hsidex : ∀ r ∈ Icc 14010 t, ∀ i : Fin 6, 2 ≤ i.val → G.x r i ≤ zq := by
    intro r hr i hi
    have hb := restarted_level G i (h := 0) (c := 14010) (t := r) (δ := 2 / 10 ^ 4) (by norm_num) hr.1
      (fun q hq ↦ late_noise G hcell (by norm_num) ⟨hq.1, by linarith [hq.2, hr.2, ht.2]⟩ i)
      (fun q hq ↦ (hsideT q ⟨hq.1, hq.2.le.trans hr.2⟩ i hi).le)
    rw [hν, show mindActivity (G.state r) i = G.x r i from rfl, show mindActivity (G.state 14010) i = G.x 14010 i from rfl] at hb
    have hE1 : Real.exp (-100 * (r - 14010)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hr.1])
    have := (Q.side0 i hi).1
    unfold zq
    nlinarith [mul_le_mul_of_nonneg_left this (Real.exp_pos (-100 * (r - 14010))).le, hx0 14010 i]
  have htr (r : ℝ) (hr : r ∈ Icc 14010 t) (i : Fin 6) : G.r r i () ≤ (if i.val < 2 then 45 / 100 else zq) := by
    split_ifs with hi
    · exact A617PaperConsumers.single_trace_cap G i () (by norm_num) hr.1
        (by change G.r 14010 i () ≤ _; linarith [Q.trace0 i hi])
        (fun s hs ↦ R.act s ⟨hs.1, hs.2.trans hr.2⟩ i hi |>.trans hX)
    · exact A617PaperConsumers.single_trace_cap G i () (by norm_num) hr.1
        (by change G.r 14010 i () ≤ _; unfold zq; linarith [(Q.side0 i (by omega)).2])
        (fun s hs ↦ hsidex s ⟨hs.1, hs.2.trans hr.2⟩ i (by omega))
  refine ⟨hpulse, hsideT, fun r hr i hi ↦ ⟨hsidex r hr i hi, ?_⟩, fun r hr i ↦ ?_, hWb⟩
  · have := htr r hr i; rwa [ite_eq_right (by omega)] at this
  · have := htr r hr i
    split_ifs at this
    · exact this
    · have := zq_le; linarith

end
end MindFormal.A705SupportPrograms.Shared
