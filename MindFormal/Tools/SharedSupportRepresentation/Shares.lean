import Mathlib
set_option linter.style.header false

/-! Common supports on arbitrary families of complete finite presentations. -/
namespace MindFormal.SharedSupportRepresentation
noncomputable section
open scoped BigOperators

variable {C P : Type*}

def deficit (S : P → Finset C) (Q : P → C → ℝ) (p : P) : ℝ :=
  1 - ∑ i ∈ S p, Q p i

def Represented (S : P → Finset C) (Q : P → C → ℝ) (L : ℝ) (w : C → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∀ p i, i ∈ S p → Q p i = w i / (L + ∑ j ∈ S p, w j)

def Invariant (S : P → Finset C) (Q : P → C → ℝ) : Prop :=
  ∀ p q i, i ∈ S p → i ∈ S q → Q p i / deficit S Q p = Q q i / deficit S Q q

theorem representation_deficit {S : P → Finset C} {Q : P → C → ℝ}
    {L : ℝ} {w : C → ℝ} (hL : 0 < L) (hw : Represented S Q L w) (p : P) :
    0 < L + ∑ j ∈ S p, w j ∧
      deficit S Q p = L / (L + ∑ j ∈ S p, w j) := by
  have hp : 0 < L + ∑ j ∈ S p, w j :=
    add_pos_of_pos_of_nonneg hL (Finset.sum_nonneg fun j _ ↦ hw.1 j)
  refine ⟨hp, ?_⟩
  unfold deficit
  have hs : (∑ i ∈ S p, Q p i) = (∑ i ∈ S p, w i) / (L + ∑ j ∈ S p, w j) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i hi ↦ hw.2 p i hi
  rw [hs]
  field_simp
  ring

theorem representation_ratios {S : P → Finset C} {Q : P → C → ℝ}
    {L : ℝ} {w : C → ℝ} (hL : 0 < L) (hw : Represented S Q L w)
    {p : P} {i : C} (hi : i ∈ S p) :
    Q p i / deficit S Q p = w i / L ∧ (Q p i = 0 ↔ w i = 0) := by
  obtain ⟨hp, hd⟩ := representation_deficit hL hw p
  rw [hw.2 p i hi, hd]
  constructor
  · field_simp
  · simp [hp.ne']

theorem represent_of_ratios {S : P → Finset C} {Q : P → C → ℝ} {L : ℝ}
    (hL : 0 < L) (hd : ∀ p, 0 < deficit S Q p) (r : C → ℝ)
    (hr : ∀ i, 0 ≤ r i)
    (he : ∀ p i, i ∈ S p → Q p i / deficit S Q p = r i) :
    Represented S Q L (fun i ↦ L * r i) := by
  refine ⟨fun i ↦ mul_nonneg hL.le (hr i), ?_⟩
  intro p i hi
  have hq : ∀ j ∈ S p, Q p j = r j * deficit S Q p := by
    intro j hj
    exact (div_eq_iff (hd p).ne').mp (he p j hj)
  have hsum : (∑ j ∈ S p, Q p j) = (∑ j ∈ S p, r j) * deficit S Q p := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl hq
  have hmass : deficit S Q p * (1 + ∑ j ∈ S p, r j) = 1 := by
    have hd' : deficit S Q p = 1 - ∑ j ∈ S p, Q p j := rfl
    rw [hsum] at hd'
    nlinarith
  have hpool : L + ∑ j ∈ S p, L * r j = L / deficit S Q p := by
    rw [← Finset.mul_sum]
    apply (eq_div_iff (hd p).ne').mpr
    nlinarith [hmass]
  rw [hpool, hq i hi]
  field_simp

/-- The witness is constructed from any observed ratio; unobserved labels get
zero. No presentation, global cardinality or strictly positive share is assumed. -/
theorem common_support_iff {S : P → Finset C} {Q : P → C → ℝ} {L : ℝ}
    (hL : 0 < L) (hQ : ∀ p i, i ∈ S p → 0 ≤ Q p i)
    (hd : ∀ p, 0 < deficit S Q p) :
    (∃ w, Represented S Q L w) ↔ Invariant S Q := by
  classical
  constructor
  · rintro ⟨w, hw⟩ p q i hp hq
    exact (representation_ratios hL hw hp).1.trans
      (representation_ratios hL hw hq).1.symm
  · intro h
    let r : C → ℝ := fun i ↦
      if hi : ∃ p, i ∈ S p then Q (Classical.choose hi) i / deficit S Q (Classical.choose hi)
      else 0
    have hr : ∀ i, 0 ≤ r i := by
      intro i
      dsimp [r]
      split_ifs with hi
      · exact div_nonneg (hQ _ i (Classical.choose_spec hi)) (hd _).le
      · exact le_rfl
    have he : ∀ p i, i ∈ S p → Q p i / deficit S Q p = r i := by
      intro p i hi
      dsimp [r]
      rw [dite_eq_left ⟨p, hi⟩]
      exact h p _ i hi (Classical.choose_spec (show ∃ q, i ∈ S q from ⟨p, hi⟩))
    exact ⟨fun i ↦ L * r i, represent_of_ratios hL hd r hr he⟩

theorem consistent_zeros {S : P → Finset C} {Q : P → C → ℝ}
    (hd : ∀ p, 0 < deficit S Q p) (h : Invariant S Q)
    {p q : P} {i : C} (hp : i ∈ S p) (hq : i ∈ S q) :
    Q p i = 0 ↔ Q q i = 0 := by
  have he := h p q i hp hq
  have hp0 : Q p i / deficit S Q p = 0 ↔ Q p i = 0 := by simp [(hd p).ne']
  have hq0 : Q q i / deficit S Q q = 0 ↔ Q q i = 0 := by simp [(hd q).ne']
  rw [← hp0, ← hq0, he]

theorem rescale_representation {S : P → Finset C} {Q : P → C → ℝ}
    {L : ℝ} {w : C → ℝ} (hw : Represented S Q L w) {a : ℝ} (ha : 0 < a) :
    Represented S Q (a * L) (fun i ↦ a * w i) := by
  refine ⟨fun i ↦ mul_nonneg ha.le (hw.1 i), ?_⟩
  intro p i hi
  rw [hw.2 p i hi, ← Finset.mul_sum, ← mul_add, mul_div_mul_left _ _ ha.ne']

theorem unknown_load {S : P → Finset C} {Q : P → C → ℝ}
    {L : ℝ} {w : C → ℝ} (hL : 0 < L) (hw : Represented S Q L w) :
    ∃ L' w', 0 < L' ∧ L' ≠ L ∧ Represented S Q L' w' := by
  exact ⟨2 * L, fun i ↦ 2 * w i, by positivity, by linarith,
    rescale_representation hw (by norm_num)⟩

end
end MindFormal.SharedSupportRepresentation
