import Mathlib
set_option linter.style.header false

/-! Finite experiments: conditional chains, shared failure bills and identification.
No independence is imposed. These tools apply to events read from a complete run. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped BigOperators

/-- The event that the first `n` stages all succeeded, including initialization
when initialization is stage zero. Later correction does not repair this event. -/
def prefixEvent {Ω : Type*} (E : ℕ → Set Ω) : ℕ → Set Ω
  | 0 => univ
  | n + 1 => prefixEvent E n ∩ E n

/-- Actual conditional success, with zero assigned after a zero-probability prefix.
This is a ratio of joint probabilities, never a marginal stage accuracy. -/
def conditionalSuccess {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : ℕ → Set Ω) (n : ℕ) : ℝ :=
  μ.real (prefixEvent E (n + 1)) / μ.real (prefixEvent E n)

/-- PG1.15, RD9.1: a prefix probability is the product of its actual conditional
successes. A zero-probability prefix forces every longer prefix to have zero
probability, so no positive-conditioning assumption is hidden. -/
theorem prefix_probability {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (E : ℕ → Set Ω) (n : ℕ) :
    μ.real (prefixEvent E n) = ∏ k ∈ Finset.range n, conditionalSuccess μ E k := by
  induction n with
  | zero => simp [prefixEvent]
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih]
    unfold conditionalSuccess
    by_cases hz : μ.real (prefixEvent E n) = 0
    · have hle : μ.real (prefixEvent E (n+1)) ≤ μ.real (prefixEvent E n) :=
        measureReal_mono inter_subset_left
      have hz' : μ.real (prefixEvent E (n+1)) = 0 :=
        le_antisymm (hle.trans_eq hz) (measureReal_nonneg)
      simp [hz, hz']
    · field_simp

/-- PG1.15: the probability of any error in a finite prefix, when its stages
are measurable, is one minus the conditional product. -/
theorem prefix_error {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (E : ℕ → Set Ω) (hE : ∀ k, MeasurableSet (E k)) (n : ℕ) :
    μ.real (prefixEvent E n)ᶜ = 1 - ∏ k ∈ Finset.range n, conditionalSuccess μ E k := by
  have hm : ∀ k, MeasurableSet (prefixEvent E k) := by
    intro k
    induction k with
    | zero => exact MeasurableSet.univ
    | succ k ih => exact ih.inter (hE k)
  rw [measureReal_compl (hm n), prefix_probability]
  simp

/-- A finite simultaneous certificate pays one common failure and each member's
failure once. No factorization of the joint distribution is used. -/
theorem common_failure_bound {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) (common : Set Ω) (bad : I → Set Ω)
    (q : ℝ) (ε : I → ℝ) (hc : μ.real common ≤ q)
    (hb : ∀ i, μ.real (bad i) ≤ ε i) :
    μ.real (common ∪ ⋃ i, bad i) ≤ q + ∑ i, ε i := by
  calc
    _ ≤ μ.real common + μ.real (⋃ i, bad i) := measureReal_union_le _ _
    _ ≤ q + ∑ i, μ.real (bad i) := add_le_add hc (measureReal_iUnion_fintype_le _)
    _ ≤ _ := add_le_add_right (Finset.sum_le_sum fun i _ ↦ hb i) q

/-- One measurable certificate removes a common enclosure failure, each
finite failure once, and a null exceptional set. The failure events themselves
may be outer-measured; no independence or measurable-selection premise is needed. -/
theorem finite_certificate_event {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (enclosure : Set Ω)
    (hm : MeasurableSet enclosure) {ε : ℝ} (he : 1 - ε ≤ μ.real enclosure)
    (bad : I → Set Ω) (price : I → ℝ) (hb : ∀ i, μ.real (bad i) ≤ price i)
    {Q : Ω → Prop} (hQ : ∀ᵐ ω ∂μ, Q ω) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ enclosure ∧
      (∀ ω ∈ good, Q ω ∧ ∀ i, ω ∉ bad i) ∧
      1 - min 1 (ε + ∑ i, price i) ≤ μ.real good := by
  classical
  let A := (enclosureᶜ ∪ ⋃ i, bad i) ∪ {ω | ¬ Q ω}
  let closed := toMeasurable μ A
  have hm' : MeasurableSet closed := measurableSet_toMeasurable _ _
  have hcommon : μ.real enclosureᶜ ≤ ε := by
    have ht := probReal_add_probReal_compl (μ := μ) hm
    linarith
  have hnull : μ.real {ω | ¬ Q ω} = 0 := by
    rw [measureReal_def, ae_iff.mp hQ, ENNReal.toReal_zero]
  have hprice : μ.real closed ≤ ε + ∑ i, price i := by
    rw [measureReal_def, measure_toMeasurable, ← measureReal_def]
    exact (measureReal_union_le _ _).trans (by
      rw [hnull, add_zero]
      exact common_failure_bound μ enclosureᶜ bad ε price hcommon hb)
  refine ⟨closedᶜ, hm'.compl, ?_, ?_, ?_⟩
  · intro ω hω
    by_contra hn
    exact hω (subset_toMeasurable μ A (Or.inl (Or.inl hn)))
  · intro ω hω
    constructor
    · by_contra hn
      exact hω (subset_toMeasurable μ A (Or.inr hn))
    · intro i hi
      exact hω (subset_toMeasurable μ A (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i,hi⟩))))
  · have hc := probReal_add_probReal_compl (μ := μ) hm'
    by_cases h : 1 ≤ ε + ∑ i, price i
    · rw [min_eq_left h, sub_self]
      exact measureReal_nonneg
    · rw [min_eq_right (le_of_not_ge h)]
      linarith

/-- RP1.3, RD21.2: an observation determines a requested quantity exactly when
that quantity is constant on every observation fiber. This is identification,
not an estimator or a claim that a hidden preparation has been recovered. -/
theorem identifies_iff_fibers {X Y Z : Type*} [Nonempty Z] (observe : X → Y) (read : X → Z) :
    (∃ f : Y → Z, ∀ x, f (observe x) = read x) ↔
      ∀ x x', observe x = observe x' → read x = read x' := by
  classical
  constructor
  · rintro ⟨f, hf⟩ x x' h
    rw [← hf x, ← hf x', h]
  · intro h
    let f : Y → Z := fun y ↦ if hy : ∃ x, observe x = y then
      read hy.choose else Classical.choice inferInstance
    refine ⟨f, fun x ↦ ?_⟩
    dsimp [f]
    rw [dite_eq_left ⟨x, rfl⟩]
    exact h _ x (Exists.choose_spec (show ∃ x', observe x' = observe x from ⟨x,rfl⟩))

/-- RD1.4: all selective reach comparisons are exactly the pointwise success
and false-alarm order. Including confidence zero is essential to the reverse
direction when success itself is zero. -/
theorem selective_reach_iff {Q : Type*} (r f r' f' : Q → ℝ)
    (hr : ∀ q, r q ∈ Icc 0 1) (hf : ∀ q, f q ∈ Icc 0 1) :
    (∀ p ∈ Icc (0:ℝ) 1, ∀ η ∈ Icc (0:ℝ) 1,
      {q | p ≤ r q ∧ f q ≤ η} ⊆ {q | p ≤ r' q ∧ f' q ≤ η}) ↔
    (∀ q, r q ≤ r' q ∧ f' q ≤ f q) := by
  constructor
  · intro h q
    exact h (r q) (hr q) (f q) (hf q) ⟨le_rfl, le_rfl⟩
  · intro h p _ η _ q hq
    exact ⟨hq.1.trans (h q).1, (h q).2.trans hq.2⟩

/-- RD1.4/6.1: every response profile selectively dominates itself. -/
theorem selective_reflexive {Q : Type*} (r f : Q → ℝ) :
    ∀ q, r q ≤ r q ∧ f q ≤ f q := fun _ ↦ ⟨le_rfl,le_rfl⟩

/-- RD1.4/6.1: pointwise selective dominance is transitive. -/
theorem selective_transitive {Q : Type*} {r f r' f' r'' f'' : Q → ℝ}
    (h : ∀ q, r q ≤ r' q ∧ f' q ≤ f q)
    (h' : ∀ q, r' q ≤ r'' q ∧ f'' q ≤ f' q) :
    ∀ q, r q ≤ r'' q ∧ f'' q ≤ f q :=
  fun q ↦ ⟨(h q).1.trans (h' q).1,(h' q).2.trans (h q).2⟩

/-- RD1.4: mutual pointwise selective dominance identifies exactly equal
profiles; antisymmetry belongs to the profiles, not to their physical owners. -/
theorem selective_antisymmetry {Q : Type*} {r f r' f' : Q → ℝ}
    (h : ∀ q, r q ≤ r' q ∧ f' q ≤ f q)
    (h' : ∀ q, r' q ≤ r q ∧ f q ≤ f' q) : r = r' ∧ f = f' := by
  exact ⟨funext fun q ↦ le_antisymm (h q).1 (h' q).1,
    funext fun q ↦ le_antisymm (h' q).2 (h q).2⟩

/-- CA14: the selective relation on any family of profiles is a preorder;
its equivalence classes are exactly the pairs of equal profiles. Thus
identifying equal profiles makes the relation a partial order. -/
theorem selective_profile_preorder {X Q : Type*} (r f : X → Q → ℝ) :
    let rel := fun x y ↦ ∀ q, r x q ≤ r y q ∧ f y q ≤ f x q
    (∀ x, rel x x) ∧ (∀ x y z, rel x y → rel y z → rel x z) ∧
      ∀ x y, (rel x y ∧ rel y x ↔ r x = r y ∧ f x = f y) := by
  refine ⟨fun x ↦ selective_reflexive (r x) (f x),
    fun _ _ _ h h' ↦ selective_transitive h h',?_⟩
  intro x y
  constructor
  · rintro ⟨h,h'⟩
    exact selective_antisymmetry h h'
  · rintro ⟨hr,hf⟩
    simp only [hr,hf,le_refl,and_self,implies_true]

/-- CA14: an incomparable pair prevents a real score from representing
the selective order in both directions. This does not assert that any
particular family of native experiments contains such a pair. -/
theorem no_real_selective_representation {X Q : Type*} (r f : X → Q → ℝ)
    (x y : X) (hxy : ¬ ∀ q, r x q ≤ r y q ∧ f y q ≤ f x q)
    (hyx : ¬ ∀ q, r y q ≤ r x q ∧ f x q ≤ f y q) :
    ¬ ∃ score : X → ℝ, ∀ a b,
      (∀ q, r a q ≤ r b q ∧ f b q ≤ f a q) ↔ score a ≤ score b := by
  rintro ⟨score,hscore⟩
  rcases le_total (score x) (score y) with h | h
  · exact hxy ((hscore x y).mpr h)
  · exact hyx ((hscore y x).mpr h)

/-- CA14's finite weighted trade-off: with all other paid coordinates
fixed, a compensating first gain raises the score while the second
coordinate falls. No native preparation realizing these changes is assumed
to exist, and no numerical example is manufactured. -/
theorem finite_weighted_tradeoff {Q : Type*} (S : Finset Q) (w r r' : Q → ℝ)
    {i j : Q} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j)
    (_hw : ∀ a ∈ S, 0 < w a)
    (hfixed : ∀ a ∈ S, a ≠ i → a ≠ j → r' a = r a)
    (hfall : r' j - r j < 0)
    (hgain : -w j * (r' j - r j) < w i * (r' i - r i)) :
    (∑ a ∈ S, w a * r a) < ∑ a ∈ S, w a * r' a ∧
      r' j < r j ∧ ¬ ∀ a ∈ S, r a ≤ r' a := by
  classical
  have hsum : (∑ a ∈ S, w a * (r' a - r a)) =
      w i * (r' i - r i) + w j * (r' j - r j) := by
    calc
      _ = ∑ a ∈ S, ((if a = i then w i * (r' i-r i) else 0) +
          (if a = j then w j * (r' j-r j) else 0)) := by
        apply Finset.sum_congr rfl
        intro a ha
        by_cases hai : a = i
        · subst a
          simp [hij]
        by_cases haj : a = j
        · subst a
          simp [Ne.symm hij]
        simp [hai,haj,hfixed a ha hai haj]
      _ = _ := by rw [Finset.sum_add_distrib]; simp [hi,hj]
  simp_rw [mul_sub] at hsum
  rw [Finset.sum_sub_distrib] at hsum
  refine ⟨by nlinarith,by linarith,?_⟩
  intro h
  linarith [h j hj]

/-- CA14: equal laws of a battery's measurable record read give equal
laws for every measurable statistic of that read, even for experiments
on different probability spaces. -/
theorem battery_statistic_law {Ω Ω' B Z : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace B] [MeasurableSpace Z]
    (μ : Measure Ω) (ν : Measure Ω') (read : Ω → B) (read' : Ω' → B)
    (hr : Measurable read) (hr' : Measurable read') (hlaw : μ.map read = ν.map read')
    (statistic : B → Z) (hs : Measurable statistic) :
    μ.map (statistic ∘ read) = ν.map (statistic ∘ read') := by
  rw [← Measure.map_map hs hr,hlaw,Measure.map_map hs hr']

end
end MindFormal
