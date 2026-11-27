import Mathlib

set_option linter.style.header false

namespace MindFormal.A640Standards
noncomputable section
open Set
open scoped BigOperators

def majoritySet {C : Type*} (p : Finset C → C → ℝ) (S : Finset C) : Set C :=
  {i | 1/2 < p S i}

theorem extensive_iff {C : Type*} (p : Finset C → C → ℝ) :
    (∀ S : Finset C, (↑S : Set C) ⊆ majoritySet p S) ↔ ∀ S i, i ∈ S → 1/2 < p S i := Iff.rfl

theorem monotone_iff {C : Type*} (p : Finset C → C → ℝ) :
    Monotone (majoritySet p) ↔
      ∀ S U, S ⊆ U → ∀ i, 1/2 < p S i → 1/2 < p U i := Iff.rfl

def majorityFinset {C : Type*} [Fintype C] (p : Finset C → C → ℝ)
    (S : Finset C) : Finset C := by
  classical
  exact Finset.univ.filter (fun i ↦ 1/2 < p S i)

theorem idempotent_iff {C : Type*} [Fintype C] (p : Finset C → C → ℝ) :
    (∀ S, majorityFinset p (majorityFinset p S)=majorityFinset p S) ↔
      ∀ S i, (1/2 < p (majorityFinset p S) i ↔ 1/2 < p S i) := by
  classical
  constructor
  · intro h S i
    have hi := congrArg (fun A : Finset C ↦ i ∈ A) (h S)
    simpa [majorityFinset] using Iff.of_eq hi
  · intro h S
    apply Finset.ext
    intro i
    simpa [majorityFinset] using h S i

theorem word_descends_iff {C : Type*} [DecidableEq C] (R : List C → Set C) :
    (∃ f : Finset C → Set C, ∀ w, R w = f w.toFinset) ↔
      ∀ w v, w.toFinset=v.toFinset → R w=R v := by
  constructor
  · rintro ⟨f,h⟩ w v he
    rw [h w,h v,he]
  · intro h
    refine ⟨fun S ↦ R S.toList,fun w ↦ ?_⟩
    exact h _ _ (by simp)

theorem word_set_repeat {C : Type*} [DecidableEq C] (R : List C → Set C)
    (descends : ∃ f : Finset C → Set C, ∀ w, R w = f w.toFinset)
    (w : List C) (j : C) : R (w++[j,j])=R (w++[j]) := by
  apply (word_descends_iff R).mp descends
  simp

theorem word_set_exchange {C : Type*} [DecidableEq C] (R : List C → Set C)
    (descends : ∃ f : Finset C → Set C, ∀ w, R w = f w.toFinset)
    (w v : List C) (perm : w.Perm v) : R w=R v :=
  (word_descends_iff R).mp descends _ _ (by
    ext i
    simp only [List.mem_toFinset]
    exact perm.mem_iff)

/-- Reconstruction uses every content in the denominator. The interior
holds remove exactly the two ReLU/clipping branches named in the source. -/
theorem full_pool_reconstruction {C : Type*} [Fintype C]
    (I : C → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (z : C → ℝ) (share : ∀ i, z i = I i / (σ + ∑ j, I j))
    (hP : 0 < σ + ∑ j, I j) :
    0 < 1-∑ i, z i ∧
      σ+∑ j, I j=σ/(1-∑ i, z i) ∧
      ∀ i, I i=σ*z i/(1-∑ j, z j) := by
  have hz : (∑ i, z i)=(∑ i, I i)/(σ+∑ j, I j) := by
    simp_rw [share]
    rw [Finset.sum_div]
  have hd : 1-∑ i, z i=σ/(σ+∑ j, I j) := by
    rw [hz]
    field_simp
    ring
  have hp : 0 < 1-∑ i, z i := hd ▸ div_pos hσ hP
  refine ⟨hp,?_,fun i ↦ ?_⟩
  · rw [hd]
    field_simp
  · rw [share i,hd]
    field_simp

/-- Full row rank means linear independence of the calibrated activity
design rows. It identifies a relation row uniquely once known drive and
residue have been removed; different-time transport is a separate hold. -/
theorem full_rank_row_identification {C Q : Type*} [Fintype C]
    (X : C → Q → ℝ) (rank : LinearIndependent ℝ X) (W V : C → ℝ)
    (same : ∀ q, ∑ i, W i * X i q = ∑ i, V i * X i q) : W=V := by
  classical
  have hz : ∑ i, (W i-V i) • X i=0 := by
    funext q
    simpa [Finset.sum_sub_distrib,sub_mul] using sub_eq_zero.mpr (same q)
  have hc := (linearIndependent_iff'.mp rank) Finset.univ (fun i ↦ W i-V i) hz
  exact funext fun i ↦ sub_eq_zero.mp (hc i (Finset.mem_univ i))

theorem offset_antitone {share g g' : ℝ} (hg : g ≤ g') :
    max (share-g') 0 ≤ max (share-g) 0 :=
  max_le_max (sub_le_sub_left hg share) le_rfl

end
end MindFormal.A640Standards
