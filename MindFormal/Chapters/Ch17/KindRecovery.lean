import Mathlib
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.PartnerInformation
noncomputable section
open Set MeasureTheory
open scoped BigOperators RealInnerProductSpace

/-- Projection to a nonempty closed convex set cannot increase distance to
any point in that set. This proves the exact constant, not a twice-error fit. -/
theorem convex_projection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {K : Set E} (hne : K.Nonempty) (hc : IsClosed K)
    (hv : Convex ℝ K) (x : E) :
    ∃ z ∈ K, ‖x-z‖ = ⨅ w : K, ‖x-w‖ ∧ ∀ p ∈ K, ‖z-p‖ ≤ ‖x-p‖ := by
  obtain ⟨z,hz,hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hc.isComplete hv x
  refine ⟨z,hz,hmin,?_⟩
  intro p hp
  have hi := (norm_eq_iInf_iff_real_inner_le_zero hv hz).mp hmin p hp
  have he := norm_sub_sq_real x p
  have hid : x-p = (x-z)-(p-z) := by abel
  have hn := norm_sub_sq_real (x-z) (p-z)
  rw [← hid] at hn
  have hsq : ‖p-z‖^2 ≤ ‖x-p‖^2 := by nlinarith [sq_nonneg ‖x-z‖]
  rw [norm_sub_rev z p]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Full column rank, expressed by the source's positive least singular
value, constructs the pseudoinverse on the orthogonally projected feature
space. The acquired prediction read is not an assumed posterior. -/
theorem full_rank_recovery {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (Q : E →ₗ[ℝ] F) {s : ℝ} (hs : 0 < s)
    (singular : ∀ x, s*‖x‖ ≤ ‖Q x‖) :
    ∃ inverse : F →ₗ[ℝ] E,
      (∀ p, inverse (Q p) = p) ∧ (∀ y, ‖inverse y‖ ≤ ‖y‖/s) ∧
      ∀ (K : Set E), K.Nonempty → IsClosed K → Convex ℝ K →
      ∀ p ∈ K, ∀ yhat ε, ‖yhat-Q p‖ ≤ ε →
      ∃ phat ∈ K, ‖inverse yhat-phat‖ = ⨅ w : K, ‖inverse yhat-w‖ ∧
        ‖phat-p‖ ≤ ε/s := by
  have hinj : Function.Injective Q := by
    intro x y hxy
    have h := singular (x-y)
    rw [map_sub,hxy,sub_self,norm_zero] at h
    have hn : ‖x-y‖ = 0 := by nlinarith [norm_nonneg (x-y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)
  let equiv := LinearEquiv.ofInjective Q hinj
  let inverse : F →ₗ[ℝ] E := equiv.symm.toLinearMap.comp
    Q.range.orthogonalProjectionOnto.toLinearMap
  have hmap (y : F) : Q (inverse y) = Q.range.starProjection y := by
    change Q (equiv.symm (Q.range.orthogonalProjectionOnto y)) = _
    rw [LinearEquiv.ofInjective_symm_apply]
    rfl
  have hleft (p : E) : inverse (Q p) = p := by
    apply hinj
    rw [hmap,Submodule.starProjection_eq_self_iff.mpr (LinearMap.mem_range_self Q p)]
  have hnorm (y : F) : ‖inverse y‖ ≤ ‖y‖/s := by
    apply (le_div_iff₀ hs).mpr
    have h := singular (inverse y)
    rw [hmap] at h
    nlinarith [Q.range.norm_starProjection_apply_le y]
  refine ⟨inverse,hleft,hnorm,?_⟩
  intro K hne hc hv p hp yhat ε hpred
  obtain ⟨phat,hphat,hmin,hcontract⟩ := convex_projection hne hc hv (inverse yhat)
  refine ⟨phat,hphat,hmin,(hcontract p hp).trans ?_⟩
  calc
    ‖inverse yhat-p‖ = ‖inverse (yhat-Q p)‖ := by rw [map_sub,hleft]
    _ ≤ ‖yhat-Q p‖/s := hnorm _
    _ ≤ ε/s := div_le_div_of_nonneg_right hpred hs.le

/-- The tested features determine every continuation payoff in their row
span, whether or not the full distribution of private kinds is identified. -/
theorem payoff_from_features {K R : Type*} [Fintype K] [Fintype R]
    (Q : Matrix R K ℝ) (weights : R → ℝ) (p q : K → ℝ)
    (features : Q.mulVec p = Q.mulVec q) :
    ∑ k, (∑ r, weights r*Q r k)*p k =
      ∑ k, (∑ r, weights r*Q r k)*q k := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm,Finset.sum_comm (γ := K)]
  apply Finset.sum_congr rfl
  intro r _
  simp_rw [mul_assoc,← Finset.mul_sum]
  exact congrArg (fun z : R → ℝ ↦ weights r*z r) features

/-- A rank-deficient tested matrix gives two distinct strictly positive
probability vectors with exactly the same tested features. The constant row
forces the null direction to have zero sum; no mind is constructed here. -/
theorem indistinguishable_kinds {K R : Type*} [Fintype K]
    (Q : Matrix R K ℝ) (constantRow : R) (constant : ∀ k, Q constantRow k = 1)
    (rank_deficient : ¬ Function.Injective Q.mulVec)
    (p : K → ℝ) (positive : ∀ k, 0 < p k) (normalized : ∑ k, p k = 1) :
    ∃ pplus pminus : K → ℝ,
      pplus ≠ pminus ∧ (∀ k, 0 < pplus k ∧ 0 < pminus k) ∧
      (∑ k, pplus k) = 1 ∧ (∑ k, pminus k) = 1 ∧ Q.mulVec pplus = Q.mulVec pminus := by
  classical
  obtain ⟨u,v,huv,hne⟩ : ∃ u v, Q.mulVec u = Q.mulVec v ∧ u ≠ v := by
    by_contra hn
    apply rank_deficient
    intro x y he
    by_contra hne
    exact hn ⟨x,y,he,hne⟩
  let w := u-v
  have hw : w ≠ 0 := sub_ne_zero.mpr hne
  have hnull : Q.mulVec w = 0 := by simp [w,Matrix.mulVec_sub,huv]
  have hsum : ∑ k, w k = 0 := by
    have h := congrFun hnull constantRow
    simpa only [Matrix.mulVec,dotProduct,constant,one_mul,Pi.zero_apply] using h
  have small (s : Finset K) : ∃ ε : ℝ, 0 < ε ∧ ∀ k ∈ s, ε*|w k| < p k := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,by norm_num,by simp⟩
    | @insert k s hk ih =>
      obtain ⟨ε,hε,hh⟩ := ih
      let δ := p k/(1+|w k|)
      have hδ : 0 < δ := div_pos (positive k) (by positivity)
      refine ⟨min ε δ,lt_min hε hδ,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with hjk|hj
      · subst j
        have hd : δ*|w k| < p k := by
          dsimp only [δ]
          rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity : 0 < 1+|w k|)]
          nlinarith [positive k]
        exact (mul_le_mul_of_nonneg_right (min_le_right ε δ) (abs_nonneg _)).trans_lt hd
      · exact (mul_le_mul_of_nonneg_right (min_le_left ε δ) (abs_nonneg _)).trans_lt (hh j hj)
  obtain ⟨ε,hε,he⟩ := small Finset.univ
  let pp := fun k ↦ p k+ε*w k
  let pm := fun k ↦ p k-ε*w k
  refine ⟨pp,pm,?_,?_,?_,?_,?_⟩
  · intro h
    have heq : ∀ k, w k = 0 := by
      intro k
      have hk := congrFun h k
      dsimp only [pp,pm] at hk
      nlinarith
    exact hw (funext heq)
  · intro k
    have hh := he k (Finset.mem_univ k)
    have ha : |ε*w k| = ε*|w k| := by rw [abs_mul,abs_of_pos hε]
    have hlo := (abs_lt.mp (ha ▸ hh)).1
    have hup := (abs_lt.mp (ha ▸ hh)).2
    exact ⟨by dsimp [pp]; linarith,by dsimp [pm]; linarith⟩
  · simp only [pp,Finset.sum_add_distrib,← Finset.mul_sum,hsum,mul_zero,add_zero,normalized]
  · simp only [pm,Finset.sum_sub_distrib,← Finset.mul_sum,hsum,mul_zero,sub_zero,normalized]
  · have hp : pp = p+ε • w := rfl
    have hm : pm = p-ε • w := rfl
    rw [hp,hm,Matrix.mulVec_add,Matrix.mulVec_sub,Matrix.mulVec_smul,hnull]
    simp

end
end MindFormal.PartnerInformation
