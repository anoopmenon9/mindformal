import MindFormal.Tools.A732TreeCoefficients.Orbits
import MindFormal.Tools.A732TreeCoefficients.Expansion

set_option linter.style.header false
set_option linter.style.longLine false

/-!
RC9.9a, the rooted-tree form of RC9.9's coefficients. The evaluated elementary differentials are
F_• = 𝔟⁺(s⁰, 0) and F_[t₁,…,t_j] = D^j 𝔟⁺(s⁰, 0)[F_{t₁}, …, F_{t_j}]; for every m ≥ 1,
s_{ℓ,m} = Σ_{|t|=m} (F_t)_ℓ / (Γ_sym(t) Γ_tree(t)). Joining the children's terms to a root gives the
derivative tensor, identical children contribute their multiplicity factorials, and the root's
vertex count is the integration of the time monomial. Pure analysis, no mind.
-/

namespace MindFormal.A732TreeCoefficients
noncomputable section
open Finset MindFormal.A726AnalyticReference
open scoped Nat

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- RC9.9a: the evaluated elementary differential of a tree, F_• = 𝔟⁺(s⁰, 0) and
F_[t₁,…,t_j] = D^j 𝔟⁺(s⁰, 0)[F_{t₁}, …, F_{t_j}], D^j Mathlib's iterated Fréchet derivative. -/
def elemDiff (b : ℕ → (ι → ℕ) → ι → ℝ) (s₀ : ι → ℝ) (t : ℕ) : Aug ι → ℝ :=
  iteratedFDeriv ℝ (children t).length (augField b s₀) (augStart s₀)
    fun i ↦ elemDiff b s₀ ((children t).get i)
termination_by t
decreasing_by exact children_lt (List.get_mem _ _)

omit [DecidableEq ι] in
theorem elemDiff_eq (b : ℕ → (ι → ℕ) → ι → ℝ) (s₀ : ι → ℝ) (t : ℕ) :
    elemDiff b s₀ t = iteratedFDeriv ℝ (children t).length (augField b s₀) (augStart s₀)
      fun i ↦ elemDiff b s₀ (tuple (children t).length (children t) i) := by
  rw [elemDiff]
  congr 1
  funext i
  simp [tuple]

omit [DecidableEq ι] in
theorem elemDiff_leaf (b : ℕ → (ι → ℕ) → ι → ℝ) (s₀ : ι → ℝ) :
    elemDiff b s₀ 1 = augField b s₀ (augStart s₀) := by
  have h0 : ∀ {n : ℕ}, n = 0 → ∀ g : Fin n → Aug ι → ℝ,
      iteratedFDeriv ℝ n (augField b s₀) (augStart s₀) g = augField b s₀ (augStart s₀) := by
    intro n hn g; subst hn; exact iteratedFDeriv_zero_apply _
  rw [elemDiff_eq]
  exact h0 (by simp [children, Nat.primeFactorsList_one]) _

/-- A tree's term, F_t / (Γ_sym(t) Γ_tree(t)). -/
def treeTerm (b : ℕ → (ι → ℕ) → ι → ℝ) (s₀ : ι → ℝ) (t : ℕ) : Aug ι → ℝ :=
  ((symmetryFactor t * treeFactorial t : ℕ) : ℝ)⁻¹ • elemDiff b s₀ t

/-- The local multiplicity factorial Π_u n_u! of a tree's children. -/
def childFactor (t : ℕ) : ℕ := ∏ u ∈ (children t).toFinset, ((children t).count u)!

/-- A tree's term is its size's reciprocal times the sum, over the rearrangements w of its
children, of the series' degree-k term at the children's terms. -/
theorem treeTerm_eq {b : ℕ → (ι → ℕ) → ι → ℝ} {s₀ : ι → ℝ} {R Rs K L : ℝ}
    (hc : ConvergenceCertificate b s₀ R Rs K L) {t k : ℕ} (hk : (children t).length = k) :
    treeTerm b s₀ t = ((size t : ℕ) : ℝ)⁻¹ •
      ∑ w ∈ univ.image (fun σ : Equiv.Perm (Fin k) ↦ tuple k (children t) ∘ σ),
        augSeries b k fun i ↦ treeTerm b s₀ (w i) := by
  subst hk
  set k := (children t).length
  set v := tuple k (children t)
  have hv : List.ofFn v = children t := ofFn_tuple rfl
  -- the children's factors pulled out of the derivative tensor
  have hscale : (fun i ↦ treeTerm b s₀ (v i)) =
      fun i ↦ ((symmetryFactor (v i) * treeFactorial (v i) : ℕ) : ℝ)⁻¹ • elemDiff b s₀ (v i) :=
    rfl
  have hD : iteratedFDeriv ℝ k (augField b s₀) (augStart s₀) (fun i ↦ treeTerm b s₀ (v i)) =
      (∏ i, ((symmetryFactor (v i) * treeFactorial (v i) : ℕ) : ℝ)⁻¹) • elemDiff b s₀ t := by
    rw [hscale, ContinuousMultilinearMap.map_smul_univ, elemDiff_eq]
  have hprod : ((symmetryFactor t * treeFactorial t : ℕ) : ℝ) = (childFactor t : ℝ) * (size t : ℝ) *
      ∏ i, ((symmetryFactor (v i) * treeFactorial (v i) : ℕ) : ℝ) := by
    rw [symmetryFactor_eq, treeFactorial_eq]
    have h1 : ((children t).map symmetryFactor).prod = ∏ i, symmetryFactor (v i) := by
      rw [← hv, List.map_ofFn, List.prod_ofFn]; rfl
    have h2 : ((children t).map treeFactorial).prod = ∏ i, treeFactorial (v i) := by
      rw [← hv, List.map_ofFn, List.prod_ofFn]; rfl
    rw [h1, h2, childFactor]
    push_cast
    rw [prod_mul_distrib]
    ring
  have hpos : ∀ i, ((symmetryFactor (v i) * treeFactorial (v i) : ℕ) : ℝ) ≠ 0 := fun i ↦ by
    exact_mod_cast (Nat.mul_pos (symmetryFactor_pos _) (treeFactorial_pos _)).ne'
  have hcf : (childFactor t : ℝ) ≠ 0 := by
    exact_mod_cast (prod_pos fun u _ ↦ Nat.factorial_pos _).ne'
  have hsz : (size t : ℝ) ≠ 0 := by exact_mod_cast (size_pos t).ne'
  -- the orbit count
  have horb := orbit_sum v fun w ↦ augSeries b k fun i ↦ treeTerm b s₀ (w i)
  rw [hv] at horb
  have hderiv := iteratedFDeriv_augField hc k fun i ↦ treeTerm b s₀ (v i)
  simp only [Function.comp_apply] at horb
  have key : (∏ i, ((symmetryFactor (v i) * treeFactorial (v i) : ℕ) : ℝ)⁻¹) • elemDiff b s₀ t =
      (childFactor t : ℝ) • ∑ w ∈ univ.image (fun σ : Equiv.Perm (Fin k) ↦ v ∘ σ),
        augSeries b k fun i ↦ treeTerm b s₀ (w i) := by
    rw [← hD, hderiv, horb, childFactor, Nat.cast_smul_eq_nsmul]
  rw [treeTerm, hprod]
  have hinv : ((childFactor t : ℝ) * (size t : ℝ) *
      ∏ i, ((symmetryFactor (v i) * treeFactorial (v i) : ℕ) : ℝ))⁻¹ • elemDiff b s₀ t =
      ((size t : ℝ))⁻¹ • ((childFactor t : ℝ))⁻¹ •
        ((∏ i, ((symmetryFactor (v i) * treeFactorial (v i) : ℕ) : ℝ)⁻¹) • elemDiff b s₀ t) := by
    rw [smul_smul, smul_smul, prod_inv_distrib]
    congr 1
    rw [mul_inv, mul_inv]
    ring
  rw [hinv, key, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hcf, mul_one]

/-- The trees with between 1 and m vertices. -/
def smallTrees (m : ℕ) : Finset ℕ := (Finset.Icc 1 m).biUnion treesOfSize

theorem mem_smallTrees {m t : ℕ} : t ∈ smallTrees m ↔ 0 < t ∧ size t ≤ m := by
  simp only [smallTrees, mem_biUnion, Finset.mem_Icc, mem_treesOfSize]
  constructor
  · rintro ⟨p, ⟨_, hp⟩, ht, rfl⟩; exact ⟨ht, hp⟩
  · rintro ⟨ht, hs⟩; exact ⟨size t, ⟨size_pos t, hs⟩, ht, rfl⟩

/-- The ordered k-tuples of trees with m vertices in all. -/
def tuplesOfSize (k m : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ ↦ smallTrees m).filter fun w ↦ ∑ i, size (w i) = m

theorem size_graft {k : ℕ} {w : Fin k → ℕ} (hw : ∀ i, 0 < w i) :
    size (graft (List.ofFn w)) = 1 + ∑ i, size (w i) ∧
      (children (graft (List.ofFn w))).length = k := by
  have hp := children_graft (l := List.ofFn w) fun c hc ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
    exact hw i
  refine ⟨?_, by rw [hp.length_eq, List.length_ofFn]⟩
  rw [size_eq, (hp.map size).sum_eq, List.map_ofFn, List.sum_ofFn]
  rfl

theorem fiber_tuples {t k m : ℕ} (ht : t ∈ treesOfSize (m + 1)) (hk : (children t).length = k) :
    (tuplesOfSize k m).filter (fun w ↦ graft (List.ofFn w) = t) =
      univ.image fun σ : Equiv.Perm (Fin k) ↦ tuple k (children t) ∘ σ := by
  obtain ⟨htp, hts⟩ := mem_treesOfSize.mp ht
  ext w
  simp only [mem_filter, tuplesOfSize, Fintype.mem_piFinset, mem_smallTrees]
  constructor
  · rintro ⟨⟨hw, _⟩, hg⟩
    exact (graft_fiber htp hk w).mp ⟨fun i ↦ (hw i).1, hg⟩
  · intro hw
    obtain ⟨hpos, hg⟩ := (graft_fiber htp hk w).mpr hw
    refine ⟨⟨fun i ↦ ⟨hpos i, ?_⟩, ?_⟩, hg⟩
    · obtain ⟨σ, _, rfl⟩ := mem_image.mp hw
      have hmem : tuple k (children t) (σ i) ∈ children t := by
        have : tuple k (children t) (σ i) ∈ List.ofFn (tuple k (children t)) :=
          List.mem_ofFn.mpr ⟨σ i, rfl⟩
        rwa [ofFn_tuple hk] at this
      have := size_child_lt hmem
      simp only [Function.comp_apply]
      omega
    · have h := (size_graft hpos).1
      rw [hg, hts] at h
      omega

/-- Regrouping: the trees with m + 1 vertices, through their children, are the ordered tuples of
trees with m vertices in all. -/
theorem sum_treeTerm_succ {b : ℕ → (ι → ℕ) → ι → ℝ} {s₀ : ι → ℝ} {R Rs K L : ℝ}
    (hc : ConvergenceCertificate b s₀ R Rs K L) (m : ℕ) :
    ∑ t ∈ treesOfSize (m + 1), treeTerm b s₀ t = ((m + 1 : ℕ) : ℝ)⁻¹ •
      ∑ k ∈ range (m + 1), ∑ w ∈ tuplesOfSize k m, augSeries b k fun i ↦ treeTerm b s₀ (w i) := by
  rw [← sum_fiberwise_of_maps_to (g := fun t ↦ (children t).length) (t := range (m + 1))
    fun t ht ↦ by
      have h1 := length_children_le t
      rw [(mem_treesOfSize.mp ht).2] at h1
      exact mem_range.mpr (by omega), smul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← sum_fiberwise_of_maps_to (s := tuplesOfSize k m)
    (g := fun w ↦ graft (List.ofFn w)) (t := (treesOfSize (m + 1)).filter
      fun t ↦ (children t).length = k) fun w hw ↦ by
      simp only [tuplesOfSize, mem_filter, Fintype.mem_piFinset, mem_smallTrees] at hw
      obtain ⟨hs, hl⟩ := size_graft fun i ↦ (hw.1 i).1
      exact mem_filter.mpr ⟨mem_treesOfSize.mpr ⟨graft_pos _, by rw [hs, hw.2]; ring⟩, hl⟩,
    smul_sum]
  refine sum_congr rfl fun t ht ↦ ?_
  obtain ⟨ht1, hk⟩ := mem_filter.mp ht
  rw [fiber_tuples ht1 hk, treeTerm_eq hc hk, (mem_treesOfSize.mp ht1).2]

/-- The polynomial Σ_{1≤|t|≤m} G_t,c z^{|t|} of a coordinate c. -/
def treePoly (G : ℕ → Aug ι → ℝ) (m : ℕ) (c : Aug ι) : Polynomial ℝ :=
  ∑ t ∈ smallTrees m, Polynomial.C (G t c) * Polynomial.X ^ size t

omit [Fintype ι] [DecidableEq ι] in
theorem coeff_prod_treePoly (G : ℕ → Aug ι → ℝ) (k m : ℕ) (L : Fin k → Aug ι) :
    (∏ i, treePoly G m (L i)).coeff m = ∑ w ∈ tuplesOfSize k m, ∏ i, G (w i) (L i) := by
  simp only [treePoly]
  rw [prod_univ_sum, Polynomial.finsetSum_coeff, tuplesOfSize, sum_filter]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [prod_mul_distrib, ← map_prod Polynomial.C, prod_pow_eq_pow_sum,
    Polynomial.coeff_C_mul_X_pow]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

/-- The tuples' degree-k terms: the coefficient of z^m in Π_c Y_c^{α_c}, Y_c the coordinate's
polynomial. -/
theorem sum_tuples_augSeries (b : ℕ → (ι → ℕ) → ι → ℝ) (G : ℕ → Aug ι → ℝ) (k m : ℕ) :
    ∑ w ∈ tuplesOfSize k m, augSeries b k (fun i ↦ G (w i)) =
      ∑ α ∈ augIndices k, (∏ c, treePoly G m c ^ α c).coeff m • augCoeff b α := by
  simp only [augSeries_apply]
  rw [sum_comm]
  refine sum_congr rfl fun α hα ↦ ?_
  rw [← sum_smul]
  congr 1
  simp only [augTerm_apply]
  rw [← coeff_prod_treePoly, prod_getD _ _ ((length_augList α).trans (mem_augIndices.mp hα)),
    prod_augList]

/-- The augmented coefficients: s_m on the state coordinates, and on local time 1 at m = 1. -/
def augCoeffs (b : ℕ → (ι → ℕ) → ι → ℝ) (s₀ : ι → ℝ) (m : ℕ) : Aug ι → ℝ :=
  Sum.elim (seriesCoeff b s₀ m) fun _ ↦ if m = 1 then 1 else 0

omit [Fintype ι] [DecidableEq ι] in
theorem treePoly_eq (G : ℕ → Aug ι → ℝ) (m : ℕ) (c : Aug ι) (a : ℕ → ℝ)
    (hG : ∀ p, 1 ≤ p → p ≤ m → ∑ t ∈ treesOfSize p, G t c = a p) :
    treePoly G m c = truncPoly a m := by
  have hdisj : (↑(Finset.Icc 1 m) : Set ℕ).PairwiseDisjoint treesOfSize := by
    intro p _ q _ hpq
    refine Finset.disjoint_left.mpr fun t hp hq ↦ hpq ?_
    rw [← (mem_treesOfSize.mp hp).2, (mem_treesOfSize.mp hq).2]
  rw [treePoly, smallTrees, sum_biUnion hdisj, truncPoly]
  refine sum_congr rfl fun p hp ↦ ?_
  have hp' := Finset.mem_Icc.mp hp
  rw [← hG p hp'.1 hp'.2, map_sum, sum_mul]
  exact sum_congr rfl fun t ht ↦ by rw [(mem_treesOfSize.mp ht).2]

/-- The multi-indices of degree at most m, by (time degree, state multi-index): RC9.9's double
sum Σ_{j=0}^{m} Σ_{|m'|≤m-j}. -/
theorem sum_degree_le {V : Type*} [AddCommMonoid V] (g : (Aug ι → ℕ) → V) (m : ℕ) :
    ∑ k ∈ range (m + 1), ∑ α ∈ augIndices k, g α =
      ∑ j ∈ range (m + 1), ∑ e ∈ lowIndices (m - j), g (splitEquiv.symm (j, e)) := by
  have hdisj : (↑(range (m + 1)) : Set ℕ).PairwiseDisjoint (augIndices (ι := ι)) := by
    intro p _ q _ hpq
    refine Finset.disjoint_left.mpr fun α hp hq ↦ hpq ?_
    rw [← mem_augIndices.mp hp, mem_augIndices.mp hq]
  rw [← sum_biUnion hdisj, ← sum_finset_product (lowPairs m) (range (m + 1))
    (fun j ↦ lowIndices (m - j)) (fun p ↦ mem_lowPairs) (f := fun p ↦ g (splitEquiv.symm p))]
  refine sum_equiv splitEquiv (fun α ↦ ?_) fun α _ ↦ by simp
  rw [mem_biUnion, mem_lowPairs]
  constructor
  · rintro ⟨k, hk, hα⟩
    have hd := mem_augIndices.mp hα
    rw [augDegree_split] at hd
    have := mem_range.mp hk
    exact ⟨mem_range.mpr (by change (split α).1 < m + 1; omega),
      mem_lowIndices.mpr (by change degree (split α).2 ≤ m - (split α).1; omega)⟩
  · rintro ⟨h1, h2⟩
    have h1' : (split α).1 < m + 1 := mem_range.mp h1
    have h2' : degree (split α).2 ≤ m - (split α).1 := mem_lowIndices.mp h2
    refine ⟨augDegree α, mem_range.mpr ?_, mem_augIndices.mpr rfl⟩
    rw [augDegree_split]
    omega

omit [Fintype ι] [DecidableEq ι] in
/-- Up to z^m the local time's polynomial Σ_{p=1}^{m} [p=1] z^p acts as z. -/
theorem coeff_timePoly_mul (m j : ℕ) (Q : Polynomial ℝ) :
    ((truncPoly (fun p ↦ if p = 1 then (1 : ℝ) else 0) m) ^ j * Q).coeff m =
      (Polynomial.X ^ j * Q).coeff m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : truncPoly (fun p ↦ if p = 1 then (1 : ℝ) else 0) 0 = 0 := by simp [truncPoly]
    rw [h0]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · rw [zero_pow hj.ne', zero_mul, Polynomial.coeff_zero, Polynomial.coeff_X_pow_mul',
        ite_eq_right (by omega)]
  · have hX : truncPoly (fun p ↦ if p = 1 then (1 : ℝ) else 0) m = Polynomial.X := by
      rw [truncPoly, Finset.sum_eq_single 1 (fun p _ hp ↦ by simp [hp])
        (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩) h)]
      simp
    rw [hX]

/-- The state coordinate l of the regrouped sum is RC9.9's recursion. -/
theorem state_step (b : ℕ → (ι → ℕ) → ι → ℝ) (s₀ : ι → ℝ) (m : ℕ) (Y : Aug ι → Polynomial ℝ)
    (hY : ∀ c, Y c = truncPoly (fun p ↦ augCoeffs b s₀ p c) m) (l : ι) :
    ∑ k ∈ range (m + 1), ∑ α ∈ augIndices k, (∏ c, Y c ^ α c).coeff m * augCoeff b α (Sum.inl l) =
      ∑ j ∈ range (m + 1), ∑ e ∈ lowIndices (m - j),
        b j e l * (∏ h, truncPoly (fun p ↦ seriesCoeff b s₀ p h) m ^ e h).coeff (m - j) := by
  rw [sum_degree_le (fun α ↦ (∏ c, Y c ^ α c).coeff m * augCoeff b α (Sum.inl l))]
  refine sum_congr rfl fun j hj ↦ sum_congr rfl fun e _ ↦ ?_
  have hsp : split (splitEquiv.symm (j, e)) = (j, e) := splitEquiv.apply_symm_apply (j, e)
  have htm : Y tm = truncPoly (fun p ↦ if p = 1 then (1 : ℝ) else 0) m := hY tm
  have hst : ∀ h, Y (Sum.inl h) = truncPoly (fun p ↦ seriesCoeff b s₀ p h) m := fun h ↦ hY _
  rw [mono_split (splitEquiv.symm (j, e)), hsp, htm, coeff_timePoly_mul,
    Polynomial.coeff_X_pow_mul', ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  simp only [augCoeff, hsp, Sum.elim_inl, hst]
  ring

/-- The local-time coordinate of the regrouped sum: only 𝔟⁺'s constant time component. -/
theorem time_step (b : ℕ → (ι → ℕ) → ι → ℝ) (m : ℕ) (Y : Aug ι → Polynomial ℝ) :
    ∑ k ∈ range (m + 1), ∑ α ∈ augIndices k, (∏ c, Y c ^ α c).coeff m * augCoeff b α tm =
      if m = 0 then 1 else 0 := by
  have h0 : ∀ k ∈ range (m + 1), ∑ α ∈ augIndices k, (∏ c, Y c ^ α c).coeff m * augCoeff b α tm =
      if k = 0 then (if m = 0 then 1 else 0) else 0 := by
    intro k _
    simp only [augCoeff, tm, Sum.elim_inr, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq' (augIndices k) 0]
    have hmem : (0 : Aug ι → ℕ) ∈ augIndices k ↔ k = 0 := by
      rw [mem_augIndices]; simp [augDegree, eq_comm]
    by_cases hk : k = 0
    · rw [ite_eq_left (hmem.mpr hk), ite_eq_left hk]
      simp [Polynomial.coeff_one]
    · rw [ite_eq_right (fun h ↦ hk (hmem.mp h)), ite_eq_right hk]
  rw [sum_congr rfl h0, sum_ite_eq' (range (m + 1)) 0, ite_eq_left (mem_range.mpr (Nat.succ_pos m))]

/-- **RC9.9a**: the tree sums of the augmented terms are the evaluated coefficients: for every
m ≥ 1, Σ_{|t|=m} F_t/(Γ_sym(t) Γ_tree(t)) is s_m on the state coordinates (and [m = 1] on time). -/
theorem tree_coefficients {b : ℕ → (ι → ℕ) → ι → ℝ} {s₀ : ι → ℝ} {R Rs K L : ℝ}
    (hc : ConvergenceCertificate b s₀ R Rs K L) :
    ∀ m, 1 ≤ m → ∑ t ∈ treesOfSize m, treeTerm b s₀ t = augCoeffs b s₀ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hY : ∀ c, treePoly (treeTerm b s₀) m c = truncPoly (fun p ↦ augCoeffs b s₀ p c) m :=
      fun c ↦ treePoly_eq _ m c _ fun p hp hpm ↦ by
        rw [← Finset.sum_apply, ih p (by omega) hp]
    rw [sum_treeTerm_succ hc m]
    simp_rw [sum_tuples_augSeries b (treeTerm b s₀)]
    funext c
    rcases c with l | u
    · simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, augCoeffs, Sum.elim_inl]
      rw [state_step b s₀ m _ hY l, seriesCoeff_succ]
      push_cast
      rfl
    · simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, augCoeffs, Sum.elim_inr]
      have := time_step b m (treePoly (treeTerm b s₀) m)
      simp only [tm] at this
      rw [this]
      split_ifs with h1 h2 h2
      · subst h1; simp
      · omega
      · omega
      · simp

end
end MindFormal.A732TreeCoefficients
