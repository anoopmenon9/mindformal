import MindFormal.Run.A641Practice.QueryHistory
import MindFormal.Tools.A641Practice.QueryTurning
import MindFormal.Tools.A641Practice.QueryWindow
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set Filter
open scoped Topology
variable {C T Λ : Type*} {n : ℕ} [Fintype C]

def QuerySupportLaw {d : MindDriftData C n T Λ} {factors : Finset C} {outcome : C}
    {L z w : ℝ} (Q : HeldQueryComparison d factors outcome L z w) : Prop :=
  (∀ t, 0 ≤ t → pool d.activity.σ
    (assembledInputs d (Q.input t) (Q.pulse t) (Q.state t))=Q.U+Q.a*Q.cue t) ∧
  (∀ α, 0 < α → d.activity.g*Q.U < z →
    let raw := queryRaw Q.U Q.a d.activity.g z
    let r := queryCueRoot Q.U Q.a d.activity.g z
    raw^2+(Q.U+Q.a*d.activity.g)*raw+Q.a*(d.activity.g*Q.U-z)=0 ∧
    r=z/(Q.U+raw)-d.activity.g ∧ Q.a*r=raw ∧
    MonotoneOn Q.cue (Ici 0) ∧ Tendsto Q.cue atTop (𝓝 r) ∧
    ((∃ t, 0 ≤ t ∧ α ≤ Q.response t) ↔
      α < max (raw/(Q.U+raw)-d.activity.g) 0)) ∧
  (z ≤ d.activity.g*Q.U → ∀ t, 0 ≤ t →
    (∀ j ∈ factors, mindActivity (Q.state t) j=0) ∧ Q.response t=0) ∧
  (w=0 → ∀ t, 0 ≤ t → normalizedTarget d.activity.σ d.activity.g
    (assembledInputs d (Q.input t) (Q.pulse t) (Q.state t)) outcome=0)

/-- AS6.6 includes the increasing zero-start query flow, the full pool,
the nonnegative quadratic root, clipping, zero link, and strict finite
entry. The native moving writers are covered only by a separate finite
enclosure, as printed in AS6. -/
@[clause "23.9" 7]
theorem result_23_9_7_L646 {d : MindDriftData C n T Λ} {factors : Finset C} {outcome : C}
    {L z w : ℝ} (Q : HeldQueryComparison d factors outcome L z w) : QuerySupportLaw Q := by
  refine ⟨fun _ ht ↦ Q.pool_eq ht,?_,Q.clipped_branch,?_⟩
  · intro α hα hz
    have hp := Q.positive_branch hz hα
    dsimp only at hp ⊢
    refine ⟨query_raw_polynomial Q.U_positive Q.a_nonnegative d.activity.g_pos.le hz,
      ?_,hp.1,hp.2.2.1,hp.2.2.2.1,?_⟩
    · exact max_eq_left (query_raw_fixed Q.U_positive Q.a_nonnegative d.activity.g_pos.le hz).2
    · simpa only [queryOutcome,hp.1] using hp.2.2.2.2.2
  · intro hw t ht
    rw [Q.target_eq ht]
    have ha : Q.a=0 := by simp only [HeldQueryComparison.a,hw,mul_zero]
    simp only [queryOutcome,ha,zero_mul,add_zero,zero_div,zero_sub,
      max_eq_right (neg_nonpos.mpr d.activity.g_pos.le)]

omit [Fintype C] in
/-- AS6.10 differentiates the complete-pool requirement on its allowed
positive-denominator domain. The turning point is positive and unique;
the requirement strictly decreases before it and increases after it. -/
@[clause "23.9" 9]
theorem result_23_9_9_L646 {L z g θ : ℝ} (hL : 0 < L) (hz : 0 < z)
    (hg : 0 ≤ g) (hθ0 : 0 < θ) (hθ : θ < 1) (hbase : g*L < (1-θ)*z) :
    0 < queryTurning L z g θ ∧
    (HasDerivAt (queryRequirement L z g θ) 0 (queryTurning L z g θ)) ∧
    (∀ J, 0 < J → 0 < (1-θ)*z-g*(L+J*z) →
      HasDerivAt (queryRequirement L z g θ) (queryDerivative L z g θ J) J ∧
      (deriv (queryRequirement L z g θ) J=0 ↔ J=queryTurning L z g θ)) ∧
    (∀ x y, 0 < x → x < y → 0 < (1-θ)*z-g*(L+y*z) →
      y ≤ queryTurning L z g θ → queryRequirement L z g θ y < queryRequirement L z g θ x) ∧
    (∀ x y, 0 < x → x < y → 0 < (1-θ)*z-g*(L+y*z) →
      queryTurning L z g θ ≤ x → queryRequirement L z g θ x < queryRequirement L z g θ y) := by
  have ht : 0 < queryTurning L z g θ :=
    div_pos (mul_pos hL (sub_pos.mpr hbase)) (by positivity)
  refine ⟨ht,?_,?_,?_,?_⟩
  · have hb := query_turning_branch hL hz hg hθ hbase
    have hd := query_requirement_derivative hθ ht hb
    have he := (query_derivative_sign hL hz hg hθ0 hθ ht hb).2.1.mpr rfl
    rwa [he] at hd
  · intro J hJ hB
    have hd := query_requirement_derivative hθ hJ hB
    exact ⟨hd,by rw [hd.deriv]; exact (query_derivative_sign hL hz hg hθ0 hθ hJ hB).2.1⟩
  · exact fun _ _ hx hxy hB ht ↦ query_requirement_before hL hz hg hθ0 hθ hx hxy hB ht
  · exact fun _ _ hx hxy hB ht ↦ query_requirement_after hL hz hg hθ0 hθ hx hxy hB ht

omit [Fintype C] in
/-- AS6.9's strict finite window, expressed with every proper subset
instead of an extended-real minimum. Empty subset support is zero. This
comparison alone does not assert acquisition or initial blindness. -/
@[clause "23.9" 10]
theorem result_23_9_10_L646 {L z g α w : ℝ} {K : ℕ}
    (hL : 0 < L) (hz : 0 < z) (hg : 0 ≤ g) (hα : 0 < α) (hθ : g+α < 1)
    (hK : 1 ≤ K) (hw : 0 ≤ w) (hquery : g*(L+(K:ℝ)*z) < z) :
    (0 < (1-(g+α))*z-g*(L+(K:ℝ)*z) →
      ((α < queryLimit L z g K w ∧
      ∀ J : ℕ, 1 ≤ J → J < K → queryLimit L z g J w < α) ↔
      (queryRequirement L z g (g+α) K < w ∧
      ∀ J : ℕ, 1 ≤ J → J < K → w < queryRequirement L z g (g+α) J))) ∧
    ((1-(g+α))*z-g*(L+(K:ℝ)*z) ≤ 0 → queryLimit L z g K w < α) ∧
    queryOutcome L 0 g 0=0 := by
  exact ⟨fun hB ↦ query_selectivity_window hL hz hg hα hθ hK hw hB,
    fun hB ↦ query_limit_impossible hL hz hg hα hθ (by exact_mod_cast Nat.zero_lt_of_lt hK) hw hquery hB,
    by simp only [queryOutcome,zero_mul,add_zero,zero_div,zero_sub,max_eq_right (neg_nonpos.mpr hg)]⟩

/-- Increasing the actual complete background pool raises the finite
selectivity requirement, with all held query conditions retained. -/
@[clause "23.9" 21]
theorem result_23_9_21_L646 {d : MindDriftData C n T Λ} {factors : Finset C} {outcome : C}
    {L L' z w α : ℝ} (Q : HeldQueryComparison d factors outcome L z w)
    (Q' : HeldQueryComparison d factors outcome L' z w) (hL : L < L')
    (hα : 0 < α) (hθ : d.activity.g+α < 1)
    (hB : 0 < (1-(d.activity.g+α))*z-d.activity.g*(L'+(factors.card:ℝ)*z)) :
    queryRequirement L z d.activity.g (d.activity.g+α) factors.card <
      queryRequirement L' z d.activity.g (d.activity.g+α) factors.card ∧
    (∀ t, 0 ≤ t → queryOtherPool d (Q'.input t) (Q'.pulse t) (Q'.state t) factors outcome=L') := by
  refine ⟨query_requirement_background Q.background_positive hL Q.support_positive
    d.activity.g_pos.le (by linarith [d.activity.g_pos]) hθ ?_ hB,Q'.other_pool⟩
  exact_mod_cast Q.nonempty.card_pos

end
end MindFormal.A641Practice
