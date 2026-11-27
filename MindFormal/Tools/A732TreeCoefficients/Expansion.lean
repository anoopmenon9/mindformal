import MindFormal.Tools.A726AnalyticReference.Solution
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Normed.Module.Multilinear.Basic

set_option linter.style.header false
set_option linter.style.longLine false

/-!
RC9.9a's augmented field. For the tree form only, the coordinate list is augmented by local time:
𝔟⁺ = (𝔟, 1) at (s⁰, 0), 𝔟 the patch's analytic field. Its power series about (s⁰, 0) is written
from the patch's coefficients, so that its k-th derivative there, D^k 𝔟⁺(s⁰, 0), Mathlib's iterated
Fréchet derivative, is the explicit finite tensor Σ_σ P_k(v ∘ σ). Pure analysis, no mind.
-/

namespace MindFormal.A732TreeCoefficients
noncomputable section
open Finset MindFormal.A726AnalyticReference
open scoped NNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coordinate list augmented by local time. -/
abbrev Aug (ι : Type*) := ι ⊕ Unit

/-- The local-time coordinate. -/
def tm : Aug ι := Sum.inr ()

/-- RC9.9a: the augmented start (s⁰, 0). -/
def augStart (s₀ : ι → ℝ) : Aug ι → ℝ := Sum.elim s₀ fun _ ↦ 0

/-- RC9.9a: 𝔟⁺ = (𝔟, 1), the patch's analytic field with local time as a coordinate. -/
def augField (b : ℕ → (ι → ℕ) → ι → ℝ) (s₀ : ι → ℝ) (x : Aug ι → ℝ) : Aug ι → ℝ :=
  Sum.elim (fun l ↦ realField b s₀ (x tm) (fun h ↦ x (Sum.inl h)) l) fun _ ↦ 1

/-- A multi-index on the augmented list, read as (time degree, state multi-index). -/
def split (α : Aug ι → ℕ) : ℕ × (ι → ℕ) := (α tm, fun h ↦ α (Sum.inl h))

/-- The coefficient vector of the monomial y^α in 𝔟⁺. -/
def augCoeff (b : ℕ → (ι → ℕ) → ι → ℝ) (α : Aug ι → ℕ) : Aug ι → ℝ :=
  Sum.elim (b (split α).1 (split α).2) fun _ ↦ if α = 0 then 1 else 0

def augDegree (α : Aug ι → ℕ) : ℕ := ∑ c, α c

/-- The multi-indices of total degree k. -/
def augIndices (k : ℕ) : Finset (Aug ι → ℕ) :=
  (Fintype.piFinset fun _ ↦ range (k + 1)).filter fun α ↦ augDegree α = k

theorem mem_augIndices {k : ℕ} {α : Aug ι → ℕ} : α ∈ augIndices k ↔ augDegree α = k := by
  classical
  simp only [augIndices, mem_filter, Fintype.mem_piFinset, mem_range, and_iff_right_iff_imp]
  intro h c
  have : α c ≤ augDegree α := single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ c)
  omega

/-- The coordinates of the monomial y^α, each c listed α c times. -/
def augList (α : Aug ι → ℕ) : List (Aug ι) := univ.toList.flatMap fun c ↦ List.replicate (α c) c

omit [DecidableEq ι] in
theorem prod_augList {M : Type*} [CommMonoid M] (α : Aug ι → ℕ) (f : Aug ι → M) :
    ((augList α).map f).prod = ∏ c, f c ^ α c := by
  rw [augList, List.flatMap_def, List.map_flatten, List.prod_flatten, List.map_map, List.map_map]
  rw [← prod_map_toList univ fun c ↦ f c ^ α c]
  congr 1
  apply List.map_congr_left
  intro c _
  simp [List.map_replicate, List.prod_replicate]

omit [DecidableEq ι] in
theorem length_augList (α : Aug ι → ℕ) : (augList α).length = augDegree α := by
  rw [augList, List.length_flatMap, augDegree, ← sum_map_toList univ α]
  congr 1
  apply List.map_congr_left
  intro c _
  simp

theorem prod_getD {α : Type*} {M : Type*} [CommMonoid M] {k : ℕ} (l : List α) (d : α)
    (h : l.length = k) (f : α → M) : ∏ i : Fin k, f (l.getD i d) = (l.map f).prod := by
  subst h
  rw [← Fin.prod_univ_fun_getElem l f]
  refine Fintype.prod_congr _ _ fun i ↦ ?_
  simp

/-- The product of the coordinates listed by α. -/
def augTerm (k : ℕ) (α : Aug ι → ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ Aug ι → ℝ) ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin k) ℝ).compContinuousLinearMap
    fun i ↦ ContinuousLinearMap.proj ((augList α).getD i tm)

omit [DecidableEq ι] in
theorem augTerm_apply (k : ℕ) (α : Aug ι → ℕ) (v : Fin k → Aug ι → ℝ) :
    augTerm k α v = ∏ i, v i ((augList α).getD i tm) := by
  simp [augTerm]

omit [DecidableEq ι] in
theorem augTerm_diag {k : ℕ} {α : Aug ι → ℕ} (hα : augDegree α = k) (y : Aug ι → ℝ) :
    augTerm k α (fun _ ↦ y) = ∏ c, y c ^ α c := by
  rw [augTerm_apply, prod_getD _ _ ((length_augList α).trans hα), prod_augList]

omit [DecidableEq ι] in
theorem norm_augTerm_le (k : ℕ) (α : Aug ι → ℕ) : ‖augTerm k α‖ ≤ 1 := by
  refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun v ↦ ?_
  rw [augTerm_apply, one_mul, norm_prod]
  exact Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ norm_le_pi_norm (v i) _

/-- RC9.9a: the power series of 𝔟⁺ about (s⁰, 0): its degree-k term is Σ_{|α|=k} y^α a_α. -/
def augSeries (b : ℕ → (ι → ℕ) → ι → ℝ) : FormalMultilinearSeries ℝ (Aug ι → ℝ) (Aug ι → ℝ) :=
  fun k ↦ ∑ α ∈ augIndices k, (augTerm k α).smulRight (augCoeff b α)

theorem augSeries_apply (b : ℕ → (ι → ℕ) → ι → ℝ) (k : ℕ) (v : Fin k → Aug ι → ℝ) :
    augSeries b k v = ∑ α ∈ augIndices k, augTerm k α v • augCoeff b α := by
  simp [augSeries]

omit [DecidableEq ι] in
theorem augDegree_split (α : Aug ι → ℕ) : augDegree α = (split α).1 + degree (split α).2 := by
  simp only [augDegree, split, degree, Fintype.sum_sum_type, Fintype.sum_unique]
  rw [add_comm]; rfl

/-- (time degree, state multi-index) as an equivalence. -/
def splitEquiv : (Aug ι → ℕ) ≃ ℕ × (ι → ℕ) where
  toFun := split
  invFun p := Sum.elim p.2 fun _ ↦ p.1
  left_inv α := by funext c; rcases c with h | u <;> rfl
  right_inv p := rfl

omit [DecidableEq ι] in
theorem mono_split (α : Aug ι → ℕ) {M : Type*} [CommMonoid M] (y : Aug ι → M) :
    ∏ c, y c ^ α c = y tm ^ (split α).1 * ∏ h, y (Sum.inl h) ^ (split α).2 h := by
  rw [Fintype.prod_sum_type, Fintype.prod_unique (fun u : Unit ↦ y (Sum.inr u) ^ α (Sum.inr u)),
    mul_comm]; rfl

omit [DecidableEq ι] in
theorem norm_augCoeff_le (b : ℕ → (ι → ℕ) → ι → ℝ) (α : Aug ι → ℕ) :
    ‖augCoeff b α‖ ≤ ‖b (split α).1 (split α).2‖ + if α = 0 then 1 else 0 := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun c ↦ ?_
  rcases c with l | u
  · exact (norm_le_pi_norm _ l).trans (le_add_of_nonneg_right (by positivity))
  · simp only [augCoeff, Sum.elim_inr]
    split_ifs <;> simp

/-- RC9.9a: the augmented field's polyradius, the smaller of 2R and 2R_s. -/
def augRadius (R Rs : ℝ) : ℝ≥0 := Real.toNNReal (min (2 * R) (2 * Rs))

/-- The majorant family of the augmented coefficients at the certificate's polyradius. -/
def majorant (b : ℕ → (ι → ℕ) → ι → ℝ) (R Rs : ℝ) (α : Aug ι → ℕ) : ℝ :=
  ‖b (split α).1 (split α).2‖ * (2 * R) ^ (split α).1 * (2 * Rs) ^ degree (split α).2 +
    if α = 0 then 1 else 0

omit [DecidableEq ι] in
theorem summable_majorant {b : ℕ → (ι → ℕ) → ι → ℝ} {s₀ : ι → ℝ} {R Rs K L : ℝ}
    (hc : ConvergenceCertificate b s₀ R Rs K L) : Summable (majorant b R Rs) := by
  refine Summable.add ?_ (hasSum_ite_eq (0 : Aug ι → ℕ) (1 : ℝ)).summable
  exact (splitEquiv.summable_iff (f := fun p : ℕ × (ι → ℕ) ↦
    ‖b p.1 p.2‖ * (2 * R) ^ p.1 * (2 * Rs) ^ degree p.2)).mpr hc.summable

omit [DecidableEq ι] in
theorem coeff_term_le {b : ℕ → (ι → ℕ) → ι → ℝ} {R Rs : ℝ} (hR : 0 ≤ R)
    (α : Aug ι → ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ min (2 * R) (2 * Rs)) :
    ‖augCoeff b α‖ * ρ ^ augDegree α ≤ majorant b R Rs α := by
  have h1 : ρ ^ augDegree α ≤ (2 * R) ^ (split α).1 * (2 * Rs) ^ degree (split α).2 := by
    rw [augDegree_split, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ hρ0 (hρ.trans (min_le_left _ _)) _)
      (pow_le_pow_left₀ hρ0 (hρ.trans (min_le_right _ _)) _) (by positivity) (by positivity)
  have h2 : ρ ^ augDegree α ≤ 1 ∨ α ≠ 0 := by
    by_cases h : α = 0
    · left; simp [h, augDegree]
    · right; exact h
  calc ‖augCoeff b α‖ * ρ ^ augDegree α
      ≤ (‖b (split α).1 (split α).2‖ + if α = 0 then 1 else 0) * ρ ^ augDegree α :=
        mul_le_mul_of_nonneg_right (norm_augCoeff_le b α) (by positivity)
    _ ≤ majorant b R Rs α := by
        rw [add_mul, majorant, mul_assoc]
        refine add_le_add (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) ?_
        split_ifs with h
        · subst h; simp [augDegree]
        · simp

theorem augSeries_radius {b : ℕ → (ι → ℕ) → ι → ℝ} {s₀ : ι → ℝ} {R Rs K L : ℝ}
    (hc : ConvergenceCertificate b s₀ R Rs K L) :
    (augRadius R Rs : ENNReal) ≤ (augSeries b).radius := by
  have hR := hc.radius_pos
  have hRs := hc.state_radius_pos
  refine FormalMultilinearSeries.le_radius_of_bound _ (∑' α, majorant b R Rs α) fun k ↦ ?_
  have hρ : ((augRadius R Rs : ℝ≥0) : ℝ) = min (2 * R) (2 * Rs) :=
    Real.coe_toNNReal _ (le_min (by positivity) (by positivity))
  calc ‖augSeries b k‖ * (augRadius R Rs : ℝ) ^ k
      ≤ (∑ α ∈ augIndices k, ‖augCoeff b α‖) * (augRadius R Rs : ℝ) ^ k := by
        refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans (sum_le_sum fun α _ ↦ ?_))
          (by positivity)
        rw [ContinuousMultilinearMap.norm_smulRight]
        exact (mul_le_of_le_one_left (norm_nonneg _) (norm_augTerm_le k α))
    _ = ∑ α ∈ augIndices k, ‖augCoeff b α‖ * (augRadius R Rs : ℝ) ^ augDegree α := by
        rw [sum_mul]
        exact sum_congr rfl fun α hα ↦ by rw [mem_augIndices.mp hα]
    _ ≤ ∑ α ∈ augIndices k, majorant b R Rs α :=
        sum_le_sum fun α _ ↦ coeff_term_le hR.le α (by positivity) hρ.le
    _ ≤ ∑' α, majorant b R Rs α :=
        (summable_majorant hc).sum_le_tsum _ fun α _ ↦ by unfold majorant; positivity

theorem augSeries_tm (b : ℕ → (ι → ℕ) → ι → ℝ) (k : ℕ) (v : Fin k → Aug ι → ℝ) :
    augSeries b k v tm = if k = 0 then augTerm k 0 v else 0 := by
  rw [augSeries_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, augCoeff, tm, Sum.elim_inr, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  congr 1
  simp [mem_augIndices, augDegree, eq_comm]

/-- On the polydisc the series of 𝔟⁺ sums to 𝔟⁺: it is 𝔟⁺'s power series about (s⁰, 0). -/
theorem augField_hasFPowerSeriesOnBall {b : ℕ → (ι → ℕ) → ι → ℝ} {s₀ : ι → ℝ} {R Rs K L : ℝ}
    (hc : ConvergenceCertificate b s₀ R Rs K L) :
    HasFPowerSeriesOnBall (augField b s₀) (augSeries b) (augStart s₀) (augRadius R Rs) := by
  have hR := hc.radius_pos
  have hRs := hc.state_radius_pos
  have hρ : ((augRadius R Rs : ℝ≥0) : ℝ) = min (2 * R) (2 * Rs) :=
    Real.coe_toNNReal _ (le_min (by positivity) (by positivity))
  refine ⟨augSeries_radius hc, ?_, fun {y} hy ↦ ?_⟩
  · have : (0 : ℝ) < augRadius R Rs := by rw [hρ]; positivity
    exact ENNReal.coe_pos.mpr (by exact_mod_cast this)
  have hy' : ‖y‖ < min (2 * R) (2 * Rs) := by
    rw [← hρ]
    have := Metric.mem_eball.mp hy
    rw [edist_zero_right, enorm_eq_nnnorm, ENNReal.coe_lt_coe] at this
    exact_mod_cast this
  have hyc : ∀ c, |y c| ≤ min (2 * R) (2 * Rs) := fun c ↦
    ((norm_le_pi_norm y c).trans hy'.le)
  refine Pi.hasSum.mpr fun c ↦ ?_
  rcases c with l | u
  · -- the field's coordinate l: regroup the absolutely convergent series by total degree
    set G : (Aug ι → ℕ) → ℝ := fun α ↦ (∏ c, y c ^ α c) * augCoeff b α (Sum.inl l)
    have hGb : ∀ α, ‖G α‖ ≤ majorant b R Rs α := by
      intro α
      calc ‖G α‖ ≤ ‖augCoeff b α‖ * (min (2 * R) (2 * Rs)) ^ augDegree α := by
            simp only [G, norm_mul, norm_prod, norm_pow, Real.norm_eq_abs]
            rw [mul_comm]
            refine mul_le_mul (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (augCoeff b α) (Sum.inl l))
              ?_ (by positivity) (norm_nonneg _)
            rw [augDegree, ← prod_pow_eq_pow_sum]
            exact prod_le_prod₀ (fun c _ ↦ by positivity) fun c _ ↦
              pow_le_pow_left₀ (abs_nonneg _) (hyc c) _
        _ ≤ majorant b R Rs α := coeff_term_le hR.le α (by positivity) le_rfl
    have hG : Summable G := Summable.of_norm_bounded (summable_majorant hc) hGb
    have hval : ∑' α, G α = augField b s₀ (augStart s₀ + y) (Sum.inl l) := by
      have he : ∑' α, G α = ∑' p : ℕ × (ι → ℕ), G (splitEquiv.symm p) :=
        (splitEquiv.symm.tsum_eq G).symm
      rw [he]
      simp only [augField, augStart, realField, Sum.elim_inl, Pi.add_apply, tm, Sum.elim_inr,
        zero_add, add_sub_cancel_left]
      refine tsum_congr fun p ↦ ?_
      simp only [G, mono_split, augCoeff, Sum.elim_inl]
      have h1 : split (splitEquiv.symm p) = p := splitEquiv.apply_symm_apply p
      rw [h1]
      simp only [tm]
      ring
    rw [← hval]
    refine (((Equiv.sigmaFiberEquiv augDegree).hasSum_iff.mpr hG.hasSum)).sigma fun k ↦ ?_
    have hfin : HasSum (fun x : ↥(augIndices (ι := ι) k) ↦ G x) (∑ α ∈ augIndices k, G α) :=
      (augIndices k).hasSum G
    let heq : {α : Aug ι → ℕ // augDegree α = k} ≃ ↥(augIndices (ι := ι) k) :=
      Equiv.subtypeEquivRight fun α ↦ mem_augIndices.symm
    have h3 : HasSum (fun c : {α : Aug ι → ℕ // augDegree α = k} ↦ G c.1)
        (∑ α ∈ augIndices k, G α) := by
      have := heq.hasSum_iff.mpr hfin
      have e : ((fun x : ↥(augIndices (ι := ι) k) ↦ G x) ∘ ⇑heq) = fun c ↦ G c.1 :=
        funext fun _ ↦ rfl
      rwa [e] at this
    have h4 : augSeries b k (fun _ ↦ y) (Sum.inl l) = ∑ α ∈ augIndices k, G α := by
      rw [augSeries_apply, Finset.sum_apply]
      refine sum_congr rfl fun α hα ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, G, augTerm_diag (mem_augIndices.mp hα)]
    rw [h4]
    exact h3
  · -- the time coordinate: the constant 1
    have h1 : augField b s₀ (augStart s₀ + y) (Sum.inr u) = 1 := rfl
    rw [h1]
    convert hasSum_ite_eq 0 (1 : ℝ) using 1
    funext k
    have := augSeries_tm b k fun _ ↦ y
    simp only [tm] at this
    rw [this]
    split_ifs with hk
    · subst hk; simp [augTerm_apply]
    · rfl

/-- **D^k 𝔟⁺(s⁰, 0)**, Mathlib's k-th iterated Fréchet derivative of the augmented field at the
augmented start, is the finite tensor Σ_σ P_k(v ∘ σ) of the patch's coefficients. -/
theorem iteratedFDeriv_augField {b : ℕ → (ι → ℕ) → ι → ℝ} {s₀ : ι → ℝ} {R Rs K L : ℝ}
    (hc : ConvergenceCertificate b s₀ R Rs K L) (k : ℕ) (v : Fin k → Aug ι → ℝ) :
    iteratedFDeriv ℝ k (augField b s₀) (augStart s₀) v =
      ∑ σ : Equiv.Perm (Fin k), augSeries b k fun i ↦ v (σ i) :=
  (augField_hasFPowerSeriesOnBall hc).iteratedFDeriv_eq_sum_of_completeSpace v

end
end MindFormal.A732TreeCoefficients
