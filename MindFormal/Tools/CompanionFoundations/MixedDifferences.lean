import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic
set_option linter.style.header false

namespace MindFormal.CompanionFoundations
noncomputable section
open scoped BigOperators
variable {ι : Type*}
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Anchored finite-source mixed difference, with the empty-set response kept. -/
def mixedDifference (R : Finset ι → ℝ) (A : Finset ι) : ℝ :=
  ∑ B ∈ A.powerset, (-1 : ℝ) ^ (A.card - B.card) * R B

@[simp] theorem mixedDifference_empty (R : Finset ι → ℝ) :
    mixedDifference R ∅ = R ∅ := by simp [mixedDifference]

theorem mixedDifference_insert (R : Finset ι → ℝ) (A : Finset ι) (i : ι)
    (hi : i ∉ A) :
    mixedDifference R (insert i A) = mixedDifference (fun B ↦ R (insert i B) - R B) A := by
  unfold mixedDifference
  rw [Finset.sum_powerset_insert hi]
  have h₀ : (∑ B ∈ A.powerset, (-1 : ℝ) ^ ((insert i A).card - B.card) * R B) =
      -(∑ B ∈ A.powerset, (-1 : ℝ) ^ (A.card - B.card) * R B) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro B hB
    have hcard := Finset.card_le_card (Finset.mem_powerset.mp hB)
    rw [Finset.card_insert_of_notMem hi, Nat.succ_sub hcard, pow_succ]
    ring
  have h₁ : (∑ B ∈ A.powerset, (-1 : ℝ) ^ ((insert i A).card - (insert i B).card) *
      R (insert i B)) =
      ∑ B ∈ A.powerset, (-1 : ℝ) ^ (A.card - B.card) * R (insert i B) := by
    apply Finset.sum_congr rfl
    intro B hB
    have hib := Finset.notMem_mono (Finset.mem_powerset.mp hB) hi
    rw [Finset.card_insert_of_notMem hi, Finset.card_insert_of_notMem hib,
      Nat.succ_sub_succ_eq_sub]
  rw [h₀, h₁]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

/-- Exact finite Boolean-cube Möbius inversion; no additive-response premise. -/
theorem mixedDifference_decomposition (R : Finset ι → ℝ) (A : Finset ι) :
    R A = ∑ B ∈ A.powerset, mixedDifference R B := by
  induction A using Finset.induction_on generalizing R with
  | empty => simp
  | @insert i A hi ih =>
    rw [Finset.sum_powerset_insert hi, ← ih R]
    have hs : (∑ B ∈ A.powerset, mixedDifference R (insert i B)) =
        ∑ B ∈ A.powerset, mixedDifference (fun C ↦ R (insert i C) - R C) B := by
      apply Finset.sum_congr rfl
      intro B hB
      exact mixedDifference_insert R B i (Finset.notMem_mono (Finset.mem_powerset.mp hB) hi)
    rw [hs, ← ih]
    ring

@[simp] theorem mixedDifference_singleton (R : Finset ι → ℝ) (i : ι) :
    mixedDifference R {i} = R {i} - R ∅ := by
  simpa using mixedDifference_insert R ∅ i (by simp)

theorem mixedDifference_congr {R S : Finset ι → ℝ} {A : Finset ι}
    (h : ∀ B ⊆ A, R B = S B) : mixedDifference R A = mixedDifference S A := by
  apply Finset.sum_congr rfl
  intro B hB
  rw [h B (Finset.mem_powerset.mp hB)]

@[simp] theorem mixedDifference_zero (A : Finset ι) :
    mixedDifference (fun _ ↦ 0) A = 0 := by simp [mixedDifference]

theorem mixedDifference_const (c : ℝ) (A : Finset ι) (hA : A.Nonempty) :
    mixedDifference (fun _ ↦ c) A = 0 := by
  obtain ⟨i, hi⟩ := hA
  rw [← Finset.insert_erase hi, mixedDifference_insert _ _ _ (Finset.notMem_erase _ _)]
  simp

def SourceAdditive (R : Finset ι → ℝ) : Prop :=
  ∀ A, R A = R ∅ + ∑ i ∈ A, (R {i} - R ∅)

/-- Additivity is equivalent to the vanishing of every interaction of order at
least two, not merely one selected pairwise comparison at the baseline. -/
theorem sourceAdditive_iff (R : Finset ι → ℝ) :
    SourceAdditive R ↔ ∀ A, 2 ≤ A.card → mixedDifference R A = 0 := by
  constructor
  · intro h A hA
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    let B := A.erase i
    have hib : i ∉ B := Finset.notMem_erase _ _
    have hB : B.Nonempty := Finset.card_pos.mp (by
      dsimp [B]
      rw [Finset.card_erase_of_mem hi]
      omega)
    have hAB : A = insert i B := (Finset.insert_erase hi).symm
    rw [hAB, mixedDifference_insert R B i hib]
    have he : mixedDifference (fun C ↦ R (insert i C) - R C) B =
        mixedDifference (fun _ ↦ R {i} - R ∅) B := by
      apply mixedDifference_congr
      intro C hC
      have hic := Finset.notMem_mono hC hib
      rw [h (insert i C), h C, Finset.sum_insert hic]
      ring
    rw [he, mixedDifference_const _ B hB]
  · intro h A
    induction A using Finset.induction_on with
    | empty => simp
    | @insert i A hi ih =>
      have hs : (∑ B ∈ A.powerset, mixedDifference R (insert i B)) =
          R {i} - R ∅ := by
        rw [Finset.sum_eq_single ∅]
        · simp
        · intro B hB hne
          have hib := Finset.notMem_mono (Finset.mem_powerset.mp hB) hi
          apply h
          rw [Finset.card_insert_of_notMem hib]
          have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
          omega
        · simp
      have hd := mixedDifference_decomposition R (insert i A)
      rw [Finset.sum_powerset_insert hi, hs, ← mixedDifference_decomposition R A] at hd
      rw [hd, ih, Finset.sum_insert hi]
      ring

section Product
variable {X : ι → Type*}

def patch (base x : ∀ i, X i) (A : Finset ι) : ∀ i, X i :=
  fun i ↦ if i ∈ A then x i else base i

@[simp] theorem patch_empty (base x : ∀ i, X i) : patch base x ∅ = base := by
  funext i
  simp [patch]

@[simp] theorem patch_univ [Fintype ι] (base x : ∀ i, X i) : patch base x Finset.univ = x := by
  funext i
  simp [patch]

theorem patch_insert (base x : ∀ i, X i) (A : Finset ι) (i : ι) :
    patch base x (insert i A) = Function.update (patch base x A) i (x i) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [patch]
  · simp [patch, h]

def ZeroRectangles (R : (∀ i, X i) → ℝ) : Prop :=
  ∀ z i j, i ≠ j → ∀ (a : X i) (b : X j),
    R (Function.update (Function.update z i a) j b) - R (Function.update z i a) -
      R (Function.update z j b) + R z = 0

theorem rectangle_increment (R : (∀ i, X i) → ℝ) (hR : ZeroRectangles R)
    (base x : ∀ i, X i) (A : Finset ι) (i : ι) (hi : i ∉ A) :
    R (Function.update (patch base x A) i (x i)) - R (patch base x A) =
      R (Function.update base i (x i)) - R base := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert j A hj ih =>
    have hparts : i ≠ j ∧ i ∉ A := by simpa only [Finset.mem_insert, not_or] using hi
    have hij : i ≠ j := hparts.1
    have hiA : i ∉ A := hparts.2
    rw [patch_insert]
    have hr := hR (patch base x A) i j hij (x i) (x j)
    rw [Function.update_comm hij] at hr
    have hh := ih hiA
    linarith

theorem product_additive_of_rectangles [Fintype ι] (R : (∀ i, X i) → ℝ) (hR : ZeroRectangles R)
    (base x : ∀ i, X i) :
    R x = R base + ∑ i, (R (Function.update base i (x i)) - R base) := by
  have hp (A : Finset ι) : R (patch base x A) = R base +
      ∑ i ∈ A, (R (Function.update base i (x i)) - R base) := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert i A hi ih =>
      have h := rectangle_increment R hR base x A i hi
      rw [patch_insert, Finset.sum_insert hi]
      linarith
  simpa using hp Finset.univ

theorem separated_increment [Fintype ι] (R : (∀ i, X i) → ℝ) (c : ℝ) (f : (i : ι) → X i → ℝ)
    (hR : ∀ x, R x = c + ∑ i, f i (x i)) (z : ∀ i, X i) (i : ι) (a : X i) :
    R (Function.update z i a) - R z = f i a - f i (z i) := by
  rw [hR, hR]
  have hs : (∑ j, f j (Function.update z i a j)) - ∑ j, f j (z j) = f i a - f i (z i) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Function.update_of_ne hji]
    · simp
  linarith

/-- On an arbitrary finite product domain, zero rectangles at every context
are equivalent to additive separation. There is no differentiability or
simultaneous-attention assumption in this finite-source assertion. -/
theorem zeroRectangles_iff_separated [Fintype ι] (R : (∀ i, X i) → ℝ) :
    ZeroRectangles R ↔ ∃ (c : ℝ) (f : (i : ι) → X i → ℝ),
      ∀ x, R x = c + ∑ i, f i (x i) := by
  constructor
  · intro h
    by_cases hx : Nonempty (∀ i, X i)
    · let base : ∀ i, X i := Classical.choice hx
      exact ⟨R base, fun i a ↦ R (Function.update base i a) - R base,
        product_additive_of_rectangles R h base⟩
    · exact ⟨0, fun _ _ ↦ 0, fun x ↦ False.elim (hx ⟨x⟩)⟩
  · rintro ⟨c,f,hf⟩ z i j hij a b
    have h1 := separated_increment R c f hf (Function.update z i a) j b
    have h2 := separated_increment R c f hf z j b
    simp only [Function.update_of_ne hij.symm] at h1
    linarith
end Product
end
end MindFormal.CompanionFoundations
