import MindFormal.Tools.A640Standards.Approximation
import Mathlib.Topology.Order.Compact

set_option linter.style.header false

namespace MindFormal.A640Standards.MenuGames.Law
noncomputable section
open Set FiniteDecision
open scoped BigOperators ENNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {A : Type*} [Fintype A] [Nonempty A] {C : A → Type*}
  [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]

/-- The independent comparison law is constructed from the full family
of menu marginals. No product-play premise is used in this construction. -/
def independentLaw (p : (i : A) → C i → ℝ) (hp : ∀ i, Probability (p i)) : Law A C where
  joint s := ∏ i, p i (s i)
  probability := ⟨fun s ↦ Finset.prod_nonneg (fun i _ ↦ (hp i).1 (s i)), by
    rw [← Fintype.prod_sum]
    simp only [(hp _).2, Finset.prod_const_one]⟩

omit [Nonempty A] [∀ i, Nonempty (C i)] in
theorem independent_marginal (p : (i : A) → C i → ℝ) (hp : ∀ i, Probability (p i))
    (i : A) (a : C i) : (independentLaw p hp).marginal i a = p i a := by
  let f (j : A) (c : C j) : ℝ :=
    if h : j = i then (if h ▸ c = a then p j c else 0) else p j c
  have he (s : (j : A) → C j) :
      (if s i = a then ∏ j, p j (s j) else 0) = ∏ j, f j (s j) := by
    by_cases hs : s i = a
    · rw [ite_eq_left hs]
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : j = i
      · subst j
        simp [f, hs]
      · simp [f, hj]
    · rw [ite_eq_right hs]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f, hs])
  change (∑ s : (j : A) → C j, if s i = a then ∏ j, p j (s j) else 0) = _
  simp_rw [he]
  rw [← Fintype.prod_sum]
  rw [Finset.prod_eq_single i]
  · simp [f]
  · intro j _ hj
    simpa only [f, dite_eq_right hj] using (hp j).2
  · simp

omit [Nonempty A] in
theorem regret_nonneg (S : Law A C) (u : A → ((i : A) → C i) → ℝ) (i : A) :
    0 ≤ Finset.univ.sup' Finset.univ_nonempty (S.payoff u i) -
      mean (S.marginal i) (S.payoff u i) := by
  have he : mean (S.marginal i) (S.payoff u i) ≤
      ∑ a, S.marginal i a * Finset.univ.sup' Finset.univ_nonempty (S.payoff u i) := by
    apply Finset.sum_le_sum
    intro a _
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' _ (Finset.mem_univ a)) ((S.marginal_probability i).1 a)
  rw [← Finset.sum_mul, (S.marginal_probability i).2, one_mul] at he
  exact sub_nonneg.mpr he

theorem maxRegret_nonneg (S : Law A C) (u : A → ((i : A) → C i) → ℝ) :
    0 ≤ S.maxRegret u := by
  unfold maxRegret
  exact (S.regret_nonneg u (Classical.arbitrary A)).trans
    (Finset.le_sup' (fun i : A ↦
      Finset.univ.sup' Finset.univ_nonempty (S.payoff u i) -
        mean (S.marginal i) (S.payoff u i))
      (Finset.mem_univ (Classical.arbitrary A)))

/-- Vanishing regret makes the product of the actual marginals Nash.
It does not assert that a correlated original joint law is a product. -/
theorem nearNash_of_maxRegret_nonpos (S : Law A C)
    (u : A → ((i : A) → C i) → ℝ) {h : ℝ} (hh : 0 < h)
    (zero : S.maxRegret u ≤ 0) : S.nearNash u h := by
  let Q := independentLaw S.marginal S.marginal_probability
  have hm (i : A) : Q.marginal i = S.marginal i :=
    funext (independent_marginal S.marginal S.marginal_probability i)
  have hp (i : A) : Q.payoff u i = S.payoff u i := by
    funext a
    simp only [payoff, hm]
  have hQ : Q.Nash u := by
    rw [Q.nash_iff]
    constructor
    · intro s
      change (∏ i, S.marginal i (s i)) = ∏ i, Q.marginal i (s i)
      simp only [hm]
    · intro i
      rw [hm, hp]
      apply le_antisymm
      · exact (Finset.le_sup' _ (Finset.mem_univ i)).trans zero
      · exact S.regret_nonneg u i
  refine ⟨Q, hQ, ?_⟩
  simpa only [MarkError.tv, productJoint, Q, independentLaw, sub_self, abs_zero,
    Finset.sum_const_zero, zero_div] using hh

abbrev ProbabilityVector := {p : ((i : A) → C i) → ℝ // Probability p}

def vectorLaw (p : ProbabilityVector (A := A) (C := C)) : Law A C :=
  ⟨p.val, p.property⟩

omit [Nonempty A] [∀ i, Nonempty (C i)] in
theorem compact_probability_vectors :
    IsCompact {p : ((i : A) → C i) → ℝ | Probability p} := by
  have hs : Continuous (fun p : ((i : A) → C i) → ℝ ↦ ∑ s, p s) := by fun_prop
  apply IsCompact.of_isClosed_subset (s := Icc 0 1) isCompact_Icc
  · change IsClosed ({p : ((i : A) → C i) → ℝ | ∀ s, 0 ≤ p s} ∩
      {p | ∑ s, p s = 1})
    apply IsClosed.inter
    · have he : {p : ((i : A) → C i) → ℝ | ∀ s, 0 ≤ p s} =
          ⋂ s, {p | (0 : ℝ) ≤ p s} := by ext p; simp only [mem_ofPred_eq, mem_iInter]
      rw [he]
      exact isClosed_iInter (fun s ↦ isClosed_le continuous_const (continuous_apply s))
    · exact isClosed_eq hs continuous_const
  · intro p hp
    refine ⟨hp.1, fun s ↦ ?_⟩
    change p s ≤ (1 : ℝ)
    rw [← hp.2]
    exact Finset.single_le_sum (fun t _ ↦ hp.1 t) (Finset.mem_univ s)

omit [Nonempty A] [∀ i, Nonempty (C i)] in
theorem vector_marginal_continuous (i : A) (a : C i) :
    Continuous (fun p : ProbabilityVector (A := A) (C := C) ↦
      (vectorLaw p).marginal i a) := by
  unfold marginal MarkError.push vectorLaw
  apply continuous_finsetSum
  intro s _
  by_cases hs : s i = a
  · simp only [hs, ite_true]
    change Continuous (fun p : ProbabilityVector (A := A) (C := C) ↦ p.val s)
    exact (continuous_apply s : Continuous (fun p : ((i : A) → C i) → ℝ ↦ p s)).comp
      (continuous_subtype_val : Continuous
        (fun p : ProbabilityVector (A := A) (C := C) ↦ p.val))
  · simp only [hs, ite_false]
    exact continuous_const

omit [Nonempty A] [∀ i, Nonempty (C i)] in
theorem vector_payoff_continuous (u : A → ((i : A) → C i) → ℝ) (i : A) (a : C i) :
    Continuous (fun p : ProbabilityVector (A := A) (C := C) ↦
      (vectorLaw p).payoff u i a) := by
  unfold payoff
  apply continuous_finsetSum
  intro s _
  apply Continuous.mul_const
  apply continuous_finsetProd
  intro j _
  exact vector_marginal_continuous j.val (s j)

theorem vector_regret_continuous (u : A → ((i : A) → C i) → ℝ) :
    Continuous (fun p : ProbabilityVector (A := A) (C := C) ↦
      (vectorLaw p).maxRegret u) := by
  apply Continuous.finset_sup'_apply
  intro i _
  apply Continuous.sub
  · exact Continuous.finset_sup'_apply _ (fun a _ ↦ vector_payoff_continuous u i a)
  · unfold mean
    apply continuous_finsetSum
    intro a _
    exact (vector_marginal_continuous i a).mul (vector_payoff_continuous u i a)

omit [Nonempty A] [∀ i, Nonempty (C i)] in
theorem vector_distance_continuous (Q : Law A C) :
    Continuous (fun p : ProbabilityVector (A := A) (C := C) ↦
      MarkError.tv (vectorLaw p).productJoint Q.joint) := by
  unfold MarkError.tv productJoint
  apply Continuous.div_const
  apply continuous_finsetSum
  intro s _
  apply Continuous.abs
  apply Continuous.sub
  · apply continuous_finsetProd
    intro i _
    exact vector_marginal_continuous i (s i)
  · exact continuous_const

/-- Compactness supplies a strictly positive game-specific modulus at
every positive distance. Its outside set may be empty, giving infinity.
No native mind is assumed to compute an equilibrium or a modulus. -/
theorem regretModulus_positive (u : A → ((i : A) → C i) → ℝ) {h : ℝ} (hh : 0 < h) :
    0 < regretModulus u h := by
  let : CompactSpace (ProbabilityVector (A := A) (C := C)) :=
    isCompact_iff_compactSpace.mp compact_probability_vectors
  have hc : IsClosed {p : ProbabilityVector (A := A) (C := C) |
      ¬ (vectorLaw p).nearNash u h} := by
    have he : {p : ProbabilityVector (A := A) (C := C) |
        ¬ (vectorLaw p).nearNash u h} =
        ⋂ Q : Law A C, ⋂ (_ : Q.Nash u),
          {p | h ≤ MarkError.tv (vectorLaw p).productJoint Q.joint} := by
      ext p
      simp only [nearNash, mem_ofPred_eq, not_exists, not_and, not_lt,
        mem_iInter]
    rw [he]
    exact isClosed_iInter fun Q ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const (vector_distance_continuous Q)
  obtain ⟨δ, hδ, lower⟩ := hc.isCompact.exists_forall_le'
    (vector_regret_continuous u).continuousOn (a := (0 : ℝ)) (by
      intro p hp
      exact lt_of_not_ge fun hn ↦ hp ((vectorLaw p).nearNash_of_maxRegret_nonpos u hh hn))
  apply (ENNReal.ofReal_pos.mpr hδ).trans_le
  apply le_iInf
  intro S
  apply le_iInf
  intro hn
  exact ENNReal.ofReal_le_ofReal (lower ⟨S.joint, S.probability⟩ hn)

end
end MindFormal.A640Standards.MenuGames.Law
