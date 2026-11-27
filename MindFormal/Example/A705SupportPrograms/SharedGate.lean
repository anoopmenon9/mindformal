import MindFormal.Example.A705SupportPrograms.SharedRun

set_option linter.style.header false
set_option linter.style.longLine false

/-! 06.16's native NOR gate on the shared completion: on a quarter-second block presenting
`(10A b₁, 10A b₂, A)` with `A = 100(1 + R)` and entering bounds `x ≤ .91`, `r ≤ 1`, `|W| ≤ R`
(`R ≥ 5`), with every activity and relation innovation within `.001` of its block-start value and
every value within `.001`, the relations stay below `1.04R`, every correct target exceeds `.365`,
every wrong target is zero, and from age `.04` every correct action score clears the bar `.3` while
every other is below `.021`. -/
namespace MindFormal.A705SupportPrograms.Shared
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- The gate presentation on the six contents. -/
def gateInput6 (A : ℝ) (b₁ b₂ : Bool) (i : Fin 6) : ℝ :=
  if i = 0 then (if b₁ then 10 * A else 0) else if i = 1 then (if b₂ then 10 * A else 0)
  else if i = 2 then A else 0

/-- The labels whose acts decode to the gate's NOR: `C` when both operands are zero, otherwise
an address whose operand is one. -/
def correct6 (b₁ b₂ : Bool) (i : Fin 6) : Prop :=
  (b₁ = false ∧ b₂ = false ∧ i = 2) ∨ (b₁ = true ∧ i = 0) ∨ (b₂ = true ∧ i = 1)

theorem correct6_decode {b₁ b₂ : Bool} {i : Fin 6} (h : correct6 b₁ b₂ i) :
    (i == 2) = !(b₁ || b₂) := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · rfl
  · cases b₁ <;> rfl

theorem correct6_acting {b₁ b₂ : Bool} {i : Fin 6} (h : correct6 b₁ b₂ i) : i.val < 3 := by
  rcases h with ⟨-, -, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide

theorem correct6_exists (b₁ b₂ : Bool) : ∃ i, correct6 b₁ b₂ i := by
  cases b₁ <;> cases b₂
  · exact ⟨2, Or.inl ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨1, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  · exact ⟨0, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  · exact ⟨0, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩

theorem exp_neg_one_lt : Real.exp (-1) < (3679 / 10000 : ℝ) := by
  rw [Real.exp_neg, inv_eq_one_div, div_lt_iff₀ (Real.exp_pos 1)]
  nlinarith [Real.exp_one_gt_d9]

theorem exp_neg_four : Real.exp (-4) < 1833 / 100000 := by
  have h := pow_le_pow_left₀ (Real.exp_pos (-1)).le exp_neg_one_lt.le 4
  have he : Real.exp (-4) = Real.exp (-1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  rw [he]
  exact h.trans_lt (by norm_num)

/-- The six-content targets of a perturbed gate presentation. -/
theorem gate_targets {A : ℝ} (hA : 600 ≤ A) (b₁ b₂ : Bool) (J : Fin 6 → ℝ) (hJ : 0 ≤ J)
    (hp : ∀ i, |J i - gateInput6 A b₁ b₂ i| ≤ (571 / 10000) * A) (i : Fin 6) :
    (correct6 b₁ b₂ i → 365 / 1000 < normalizedTarget 1 (1 / 10) J i) ∧
    (¬ correct6 b₁ b₂ i → normalizedTarget 1 (1 / 10) J i = 0) := by
  have hb k := abs_le.mp (hp k)
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  have h3 := hb 3
  have h4 := hb 4
  have h5 := hb 5
  have hpool := A617PaperConsumers.pool_six 1 J
  have hJ0 : 0 ≤ J 0 := hJ 0
  have hJ1 : 0 ≤ J 1 := hJ 1
  have hJ2 : 0 ≤ J 2 := hJ 2
  have hJ3 : 0 ≤ J 3 := hJ 3
  have hJ4 : 0 ≤ J 4 := hJ 4
  have hJ5 : 0 ≤ J 5 := hJ 5
  constructor
  · intro hi
    have hz : (366 / 1000 : ℝ) ≤ normalizedTarget 1 (1 / 10) J i := by
      apply (A617PaperConsumers.full_target_ge J (by norm_num) hJ (by norm_num) i).mpr
      rw [hpool]
      rcases hi with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [gateInput6, Fin.isValue,
          Fin.reduceEq, ite_false, ite_true, Bool.false_eq_true] at h0 h1 h2 h3 h4 h5
        linarith [h0.2, h1.2, h2.1, h2.2, h3.2, h4.2, h5.2]
      · cases b₂ <;> simp only [gateInput6, Fin.isValue, Fin.reduceEq,
          ite_false, ite_true, Bool.false_eq_true] at h0 h1 h2 h3 h4 h5 <;>
          linarith [h0.1, h0.2, h1.2, h2.2, h3.2, h4.2, h5.2]
      · cases b₁ <;> simp only [gateInput6, Fin.isValue, Fin.reduceEq,
          ite_false, ite_true, Bool.false_eq_true] at h0 h1 h2 h3 h4 h5 <;>
          linarith [h0.2, h1.1, h1.2, h2.2, h3.2, h4.2, h5.2]
    linarith
  · intro hi
    have hle : normalizedTarget 1 (1 / 10) J i ≤ 0 := by
      apply (A617PaperConsumers.full_target_le J (by norm_num) hJ le_rfl i).mpr
      rw [hpool]
      simp only [correct6, not_or, not_and] at hi
      have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
        fin_cases i <;> simp
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> cases b₁ <;> cases b₂ <;>
        simp only [gateInput6, Fin.isValue, reduceCtorEq, Fin.reduceEq,
          ite_false, ite_true, Bool.false_eq_true] at h0 h1 h2 h3 h4 h5 hi ⊢ <;>
        first
          | (exfalso; revert hi; decide)
          | linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.2, h4.2, h5.2]
    exact le_antisymm hle (le_max_right _ _)

/-- PG's quarter-block envelope: `(R + .001)e^{.0105/4} + F(e^{.0105/4} - 1)/.0105 < 1.04R`. -/
theorem gate_envelope {R : ℝ} (hR : 5 ≤ R) :
    (R + 1 / 1000) * Real.exp ((105 / 10000) * (1 / 4)) +
      ((1 / 100) * ((1 / 100) * (10 * (100 * (1 + (104 / 100) * R)) + 201 / 10000) + 99 / 100)) *
        (Real.exp ((105 / 10000) * (1 / 4)) - 1) / (105 / 10000) < (104 / 100) * R := by
  have he := Real.exp_bound_div_one_sub_of_interval
    (by norm_num : (0 : ℝ) ≤ (105 / 10000) * (1 / 4)) (by norm_num : (105 / 10000 : ℝ) * (1 / 4) < 1)
  have he1 : 1 ≤ Real.exp ((105 / 10000) * (1 / 4)) := Real.one_le_exp (by norm_num)
  norm_num at he ⊢
  nlinarith

variable (G : PhysicalGlobalData 6 2 Unit Unit)
  (hdata : G.data = canonicalPresenceData (mind amplitude).drift)
  (hreads : G.reads = (mind amplitude).reads)

variable {a R : ℝ} (ha : 0 ≤ a) (hR : 5 ≤ R) (b₁ b₂ : Bool)
  (hx : ∀ i, G.x a i ≤ 91 / 100) (hr : ∀ i, G.r a i () ≤ 1) (hW : ∀ i j, |G.W a i j| ≤ R)
  (hv : ∀ t ∈ Icc a (a + 1 / 4), ∀ i b, |G.v t i b ()| ≤ 1 / 1000)
  (hu : ∀ t ∈ Ico a (a + 1 / 4), G.input t = gateInput6 (100 * (1 + R)) b₁ b₂)
  (hU : ∀ t ∈ Ioc a (a + 1 / 4), ∀ i, G.input t i ≤ 10 * (100 * (1 + (104 / 100) * R)))
  (hξx : ∀ t ∈ Icc a (a + 1 / 4), ∀ i,
    |G.driver t.toNNReal (.inr (.inl i)) - G.driver a.toNNReal (.inr (.inl i))| ≤ 1 / 1000)
  (hξW : ∀ t ∈ Icc a (a + 1 / 4), ∀ i j,
    |G.driver t.toNNReal (.inl (i, j)) - G.driver a.toNNReal (.inl (i, j))| ≤ 1 / 1000)

include hdata in
theorem target_cap (i : Fin 6) (t : ℝ) : 0 ≤ G.target i t ∧ G.target i t < 9 / 10 := by
  have h := G.target_bounds i t
  rw [(physical_constants G hdata).2.2.1] at h
  exact ⟨h.1, by linarith [h.2]⟩

include hdata ha hx hξx in
theorem block_activity {t : ℝ} (ht : t ∈ Icc a (a + 1 / 4)) (i : Fin 6) : G.x t i ≤ 912 / 1000 := by
  have hb := (G.activity_from_bounds i ha ht.1 (lo := 0) (hi := 9 / 10) (b := 1 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun r _ ↦ ⟨(target_cap G hdata i r).1, (target_cap G hdata i r).2.le⟩)
    (fun r hr ↦ hξx r ⟨hr.1, hr.2.trans ht.2⟩ i)).2
  have he : Real.exp (-G.data.activity.ν * (t - a)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by rw [(physical_constants G hdata).1]; nlinarith [ht.1])
  have hp := Real.exp_pos (-G.data.activity.ν * (t - a))
  change _ ≤ (9 / 10 : ℝ) + (G.x a i - 9 / 10) * Real.exp (-G.data.activity.ν * (t - a)) +
    2 * (1 / 1000) at hb
  change mindActivity (G.state t) i ≤ _
  nlinarith [hx i, mul_le_mul_of_nonneg_right (hx i) hp.le]

include hdata ha hx hr hξx in
theorem block_trace {t : ℝ} (ht : t ∈ Icc a (a + 1 / 4)) (i : Fin 6) : G.r t i () ≤ 1 := by
  apply G.trace_le_from ha ht.1 (X := 912 / 1000) (by norm_num) (fun j _ ↦ hr j)
  intro s hs j
  exact block_activity G hdata ha hx hξx ⟨hs.1, hs.2.trans ht.2⟩ j

include hdata ha hR hx hr hW hU hξx hξW in
theorem block_relations {t : ℝ} (ht : t ∈ Icc a (a + 1 / 4)) (i j : Fin 6) :
    |G.W t i j| < (104 / 100) * R := by
  let F : ℝ := (1 / 100) * ((1 / 100) * (10 * (100 * (1 + (104 / 100) * R)) + 201 / 10000) +
    99 / 100)
  have hF : 0 ≤ F := by dsimp [F]; nlinarith
  have hh := G.nonfloor_linear_from (fun ij : Fin 6 × Fin 6 ↦ Sum.inl ij) (fun _ ↦ rfl) ha ht.1
    (W := R) (b := 1 / 1000) (c := 105 / 10000) (F := F)
    (by linarith) (by norm_num) hF (by norm_num) (fun ij ↦ hW ij.1 ij.2)
    (fun r hr' ij ↦ hξW r ⟨hr'.1, hr'.2.trans ht.2⟩ ij.1 ij.2) (by
      intro r hr' ij
      have hrr : r ∈ Icc a (a + 1 / 4) := ⟨hr'.1.le, hr'.2.trans ht.2⟩
      have hb := relation_drift_bound (G.state r) (G.input r) (G.pulse r)
        (U := 10 * (100 * (1 + (104 / 100) * R)))
        (G.realPath r).property
        (fun k ↦ (block_activity G hdata ha hx hξx hrr k).trans (by norm_num))
        (fun k ↦ block_trace G hdata ha hx hr hξx hrr k)
        (fun k l ↦ norm_le_pi_norm (fun kl : Fin 6 × Fin 6 ↦ G.state r (.inl kl)) (k, l))
        (fun k ↦ ⟨G.input_nonneg r k, hU r ⟨hr'.1, hr'.2.trans ht.2⟩ k⟩)
        (G.pulse_mem r) ij.1 ij.2
      rw [hdata]
      convert hb using 1
      simp only [F]; ring) (i, j)
  have hdt : t - a ≤ 1 / 4 := by linarith [ht.2]
  have he : Real.exp ((105 / 10000) * (t - a)) ≤ Real.exp ((105 / 10000) * (1 / 4)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have he1 : 1 ≤ Real.exp ((105 / 10000) * (t - a)) := Real.one_le_exp (by nlinarith [ht.1])
  have hcap := gate_envelope hR
  have hm1 := mul_le_mul_of_nonneg_left he (show 0 ≤ R + 1 / 1000 by linarith)
  have hm2 := mul_le_mul_of_nonneg_left (sub_le_sub_right he 1) hF
  change |G.state t (.inl (i, j))| < _
  refine hh.trans_lt (lt_of_le_of_lt ?_ hcap)
  have h3 := (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 105 / 10000)).mpr hm2
  simp only [F] at h3 hm1 ⊢
  nlinarith

include hdata ha hR hx hr hW hu hU hξx hξW in
/-- The block's actual targets: correct above `.365`, wrong exactly zero. -/
theorem block_targets {t : ℝ} (ht : t ∈ Ico a (a + 1 / 4)) (i : Fin 6) :
    (correct6 b₁ b₂ i → 365 / 1000 < G.target i t) ∧ (¬ correct6 b₁ b₂ i → G.target i t = 0) := by
  have htc : t ∈ Icc a (a + 1 / 4) := ⟨ht.1, ht.2.le⟩
  have hc := physical_constants G hdata
  change (correct6 b₁ b₂ i → 365 / 1000 < normalizedTarget G.data.activity.σ G.data.activity.g (G.J t) i) ∧
    (¬ correct6 b₁ b₂ i → normalizedTarget G.data.activity.σ G.data.activity.g (G.J t) i = 0)
  rw [hc.2.1, hc.2.2.1]
  have hA : 600 ≤ 100 * (1 + R) := by linarith
  have hp k : |G.J t k - gateInput6 (100 * (1 + R)) b₁ b₂ k| ≤ (571 / 10000) * (100 * (1 + R)) := by
    have h := input_perturbation (G.state t) (G.input t) (G.pulse t) (W := (104 / 100) * R)
      (X := 912 / 1000) (G.realPath t).property (block_activity G hdata ha hx hξx htc)
      (block_trace G hdata ha hx hr hξx htc)
      (fun k l ↦ (block_relations G hdata ha hR hx hr hW hU hξx hξW htc k l).le)
      (G.input_nonneg t) (G.pulse_mem t) k
    rw [← hu t ht]
    change |assembledInputs G.data (G.input t) (G.pulse t) (G.state t) k - G.input t k| ≤ _
    rw [hdata]
    refine h.trans ?_
    nlinarith
  exact gate_targets hA b₁ b₂ (G.J t) (fun k ↦ G.data.transform.nonneg _) hp i

include hdata hreads ha hR hx hr hW hv hu hU hξx hξW in
/-- From age `.04` every correct label clears the action bar and every other acting label is below
`.021`; non-acting contents never qualify. -/
theorem block_guards {t : ℝ} (ht : t ∈ Ico (a + 1 / 25) (a + 1 / 4)) (i : Fin 6) :
    (correct6 b₁ b₂ i → 5 / 100 < G.reads.guards false (G.realPath t) i) ∧
    (¬ correct6 b₁ b₂ i → G.reads.guards false (G.realPath t) i < -279 / 1000) := by
  have hta : t ∈ Ico a (a + 1 / 4) := ⟨by linarith [ht.1], ht.2⟩
  have htc : t ∈ Icc a (a + 1 / 4) := ⟨hta.1, hta.2.le⟩
  have htarg (r : ℝ) (hr' : r ∈ Ioc a t) := block_targets G hdata ha hR b₁ b₂ hx hr hW hu hU hξx hξW
    ⟨hr'.1.le, hr'.2.trans_lt ht.2⟩
  have hν := (physical_constants G hdata).1
  have hexp : Real.exp (-G.data.activity.ν * (t - a)) ≤ Real.exp (-4) :=
    Real.exp_le_exp.mpr (by rw [hν]; nlinarith [ht.1])
  have he4 := exp_neg_four
  have hv0 := abs_le.mp (hv t htc i 0)
  have hv1 := abs_le.mp (hv t htc i 1)
  rw [action_guard G hreads]
  constructor
  · intro hi
    rw [ite_eq_left (correct6_acting hi)]
    have hb := (G.activity_from_bounds i ha hta.1 (lo := 365 / 1000) (hi := 9 / 10)
      (b := 1 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun r hr' ↦ ⟨((htarg r hr' i).1 hi).le, (target_cap G hdata i r).2.le⟩)
      (fun r hr' ↦ hξx r ⟨hr'.1, hr'.2.trans htc.2⟩ i)).1
    change (365 / 1000 : ℝ) + (G.x a i - 365 / 1000) * Real.exp (-G.data.activity.ν * (t - a)) -
      2 * (1 / 1000) ≤ G.x t i at hb
    have hn : 0 ≤ G.x a i := (G.realPath a).property.1 i
    have hp := Real.exp_pos (-G.data.activity.ν * (t - a))
    nlinarith [mul_nonneg hn hp.le]
  · intro hi
    by_cases hact : i.val < 3
    · rw [ite_eq_left hact]
      have hb := (G.activity_from_bounds i ha hta.1 (lo := 0) (hi := 0) (b := 1 / 1000)
        (by norm_num) (by norm_num) le_rfl (by norm_num)
        (fun r hr' ↦ by rw [(htarg r hr' i).2 hi]; exact ⟨le_rfl, le_rfl⟩)
        (fun r hr' ↦ hξx r ⟨hr'.1, hr'.2.trans htc.2⟩ i)).2
      change G.x t i ≤ 0 + (G.x a i - 0) * Real.exp (-G.data.activity.ν * (t - a)) + 2 * (1 / 1000) at hb
      have hex := mul_le_mul (hx i) hexp (Real.exp_pos _).le (by norm_num)
      have hn : 0 ≤ G.x a i := (G.realPath a).property.1 i
      nlinarith
    · rw [ite_eq_right hact]; norm_num

end
end MindFormal.A705SupportPrograms.Shared
