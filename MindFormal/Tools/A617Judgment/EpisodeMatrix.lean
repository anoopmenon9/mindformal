import MindFormal.Tools.A617Judgment.EpisodeCentered
set_option linter.style.header false

/-! The exact two-stage episode generator and occupancy of NC1. No target
conditional frequency, acquired bank, or success event is included in the
data. Positive occupancies follow from the primitive presentation table. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Matrix Finset
open scoped BigOperators

variable {E H : Type*} [Fintype E] [Fintype H] [DecidableEq E] [DecidableEq H]


structure Table (E H : Type*) [Fintype E] [Fintype H] where
  π : E → ℝ
  P : E → H → ℝ
  a : ℝ
  b : ℝ
  π_pos : ∀ e, 0 < π e
  π_sum : ∑ e, π e = 1
  P_nonneg : ∀ e h, 0 ≤ P e h
  P_sum : ∀ e, ∑ h, P e h = 1
  a_pos : 0 < a
  b_pos : 0 < b
  coverage : ∀ h, 0 < ∑ e, π e * P e h

namespace Table
variable (T : Table E H)

def marginal (h : H) : ℝ := ∑ e, T.π e * T.P e h

omit [DecidableEq E] [DecidableEq H] in
theorem marginal_pos (h : H) : 0 < T.marginal h := T.coverage h

omit [DecidableEq E] [DecidableEq H] in
theorem marginal_sum : ∑ h, T.marginal h = 1 := by
  unfold marginal
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,T.P_sum,mul_one]
  exact T.π_sum

def Q : Matrix (E ⊕ H) (E ⊕ H) ℝ
  | .inl e,.inl f => if e=f then -T.a else 0
  | .inl e,.inr h => T.a*T.P e h
  | .inr _,.inl e => T.b*T.π e
  | .inr h,.inr j => if h=j then -T.b else 0

def generator : Generator (E ⊕ H) where
  Q := T.Q
  off_nonneg := by
    intro i j hij
    cases i with
    | inl e => cases j with
      | inl f =>
        have hef : e ≠ f := fun h ↦ hij (by rw [h])
        simp [Q,hef]
      | inr h => exact mul_nonneg T.a_pos.le (T.P_nonneg e h)
    | inr h => cases j with
      | inl e => exact mul_nonneg T.b_pos.le (T.π_pos e).le
      | inr j =>
        have hne : h ≠ j := fun he ↦ hij (by rw [he])
        simp [Q,hne]
  row_zero := by
    intro i
    cases i with
    | inl e => simp [Q,Fintype.sum_sum_type,← Finset.mul_sum,T.P_sum]
    | inr h => simp [Q,Fintype.sum_sum_type,← Finset.mul_sum,T.π_sum]

def weight : E ⊕ H → ℝ
  | .inl e => T.b*T.π e
  | .inr h => T.a*T.marginal h

def occupancy : E ⊕ H → ℝ := (T.a+T.b)⁻¹ • T.weight

omit [DecidableEq E] [DecidableEq H] in
theorem weight_sum : ∑ i, T.weight i = T.a+T.b := by
  simp [weight,Fintype.sum_sum_type,← Finset.mul_sum,T.π_sum,T.marginal_sum,add_comm]

omit [DecidableEq E] [DecidableEq H] in
theorem occupancy_pos (i : E ⊕ H) : 0 < T.occupancy i := by
  have hab : 0 < T.a+T.b := add_pos T.a_pos T.b_pos
  cases i <;> simp only [occupancy,Pi.smul_apply,smul_eq_mul,weight]
  · exact mul_pos (inv_pos.mpr hab) (mul_pos T.b_pos (T.π_pos _))
  · exact mul_pos (inv_pos.mpr hab) (mul_pos T.a_pos (T.marginal_pos _))

omit [DecidableEq E] [DecidableEq H] in
theorem occupancy_sum : ∑ i, T.occupancy i = 1 := by
  have hab : T.a+T.b ≠ 0 := ne_of_gt (add_pos T.a_pos T.b_pos)
  simp only [occupancy,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,T.weight_sum]
  exact inv_mul_cancel₀ hab

theorem weight_stationary : T.weight ᵥ* T.Q = 0 := by
  ext i
  simp only [Matrix.vecMul,dotProduct,Fintype.sum_sum_type]
  cases i with
  | inl e =>
    change (∑ f : E, T.weight (.inl f)*T.Q (.inl f) (.inl e)) +
      (∑ h : H, T.weight (.inr h)*T.Q (.inr h) (.inl e)) = 0
    have he : (∑ f : E, T.weight (.inl f)*T.Q (.inl f) (.inl e)) =
        -(T.a*T.b*T.π e) := by
      simp [weight,Q,mul_ite,mul_comm,mul_left_comm,mul_assoc]
    have hh : (∑ h : H, T.weight (.inr h)*T.Q (.inr h) (.inl e)) =
        T.a*T.b*T.π e := by
      calc
        _ = T.a*T.b*T.π e*(∑ h, T.marginal h) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro h _
          dsimp [weight,Q]
          ring
        _ = _ := by rw [T.marginal_sum,mul_one]
    rw [he,hh,neg_add_cancel]
  | inr h =>
    change (∑ e : E, T.weight (.inl e)*T.Q (.inl e) (.inr h)) +
      (∑ j : H, T.weight (.inr j)*T.Q (.inr j) (.inr h)) = 0
    have he : (∑ e : E, T.weight (.inl e)*T.Q (.inl e) (.inr h)) =
        T.a*T.b*T.marginal h := by
      change (∑ e, (T.b*T.π e)*(T.a*T.P e h)) = T.a*T.b*(∑ e, T.π e*T.P e h)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      ring
    have hh : (∑ j : H, T.weight (.inr j)*T.Q (.inr j) (.inr h)) =
        -(T.a*T.b*T.marginal h) := by
      simp [weight,Q,mul_ite,mul_comm,mul_left_comm,mul_assoc]
    rw [he,hh,add_neg_cancel]

theorem occupancy_stationary : T.occupancy ᵥ* T.generator.Q = 0 := by
  change ((T.a+T.b)⁻¹ • T.weight) ᵥ* T.Q = 0
  rw [Matrix.smul_vecMul,T.weight_stationary,smul_zero]

omit [DecidableEq E] [DecidableEq H] in
theorem exists_successor (e : E) : ∃ h, 0 < T.P e h := by
  by_contra hn
  push Not at hn
  have hz : ∑ h, T.P e h ≤ 0 := Finset.sum_nonpos fun h _ ↦ hn h
  rw [T.P_sum] at hz
  linarith

omit [DecidableEq E] [DecidableEq H] in
theorem exists_predecessor (h : H) : ∃ e, 0 < T.P e h := by
  by_contra hn
  push Not at hn
  have hz : ∑ e, T.π e*T.P e h ≤ 0 :=
    Finset.sum_nonpos fun e _ ↦ mul_nonpos_of_nonneg_of_nonpos (T.π_pos e).le (hn e)
  exact (not_le.mpr (T.coverage h)) hz

theorem reach_evidence (i : E ⊕ H) (e : E) :
    Relation.ReflTransGen (fun a b ↦ 0 < T.generator.Q a b) i (.inl e) := by
  cases i with
  | inl f =>
    obtain ⟨h,hh⟩ := T.exists_successor f
    have hfh : Relation.ReflTransGen (fun a b ↦ 0 < T.generator.Q a b)
        (.inl f) (.inr h) := Relation.ReflTransGen.single (mul_pos T.a_pos hh)
    exact hfh.trans
      (Relation.ReflTransGen.single (show 0 < T.b*T.π e from mul_pos T.b_pos (T.π_pos e)))
  | inr h =>
    exact Relation.ReflTransGen.single (show 0 < T.b*T.π e from mul_pos T.b_pos (T.π_pos e))

theorem irreducible : T.generator.Irreducible := by
  intro i j
  cases j with
  | inl e => exact T.reach_evidence i e
  | inr h =>
    obtain ⟨e,he⟩ := T.exists_predecessor h
    exact (T.reach_evidence i e).trans
      (Relation.ReflTransGen.single (show 0 < T.a*T.P e h from mul_pos T.a_pos he))

end Table
end
end MindFormal.A617Judgment.Episodes
