import MindFormal.Tools.A732TreeCoefficients.Trees
import Mathlib.Algebra.Module.BigOperators

set_option linter.style.header false
set_option linter.style.longLine false

/-!
RC9.9a's count of identical children. The ordered k-tuples of trees whose graft is a given tree are
exactly the rearrangements of its children; each rearrangement arises from Π_u n_u! permutations of
the k positions, n_u the multiplicity of the child u. Pure combinatorics, no mind.
-/

namespace MindFormal.A732TreeCoefficients
noncomputable section
open Finset Equiv
open scoped Nat

/-- The first k entries of a list, as a tuple (zero past its end). -/
def tuple (k : ℕ) (l : List ℕ) : Fin k → ℕ := fun i ↦ l.getD i 0

theorem ofFn_tuple {k : ℕ} {l : List ℕ} (h : l.length = k) : List.ofFn (tuple k l) = l := by
  subst h
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [tuple, List.getElem?_eq_getElem h2]

/-- Two tuples listing the same children differ by a permutation of the positions. -/
theorem exists_perm_of_perm {k : ℕ} {v w : Fin k → ℕ} (h : (List.ofFn v).Perm (List.ofFn w)) :
    ∃ σ : Perm (Fin k), w = v ∘ σ := by
  have hf : v ∘ Tuple.sort v = w ∘ Tuple.sort w := List.ofFn_injective <|
    (((Tuple.sort v).ofFn_comp_perm v).trans (h.trans ((Tuple.sort w).ofFn_comp_perm w).symm)).eq_of_pairwise'
      (Tuple.monotone_sort v).sortedLE_ofFn.pairwise (Tuple.monotone_sort w).sortedLE_ofFn.pairwise
  refine ⟨(Tuple.sort w).symm.trans (Tuple.sort v), funext fun i ↦ ?_⟩
  have := congrFun hf ((Tuple.sort w).symm i)
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
  simp [this]

theorem count_ofFn {k : ℕ} (v : Fin k → ℕ) (u : ℕ) :
    (List.ofFn v).count u = #{a | v a = u} := by
  have h : ((List.ofFn v : List ℕ) : Multiset ℕ) = univ.val.map v := (Fin.univ_val_map v).symm
  rw [← Multiset.coe_count, h, Multiset.count_map, card_def]
  congr 1
  simp only [filter_val]
  congr 1
  funext a
  exact propext eq_comm

/-- The positions' permutations fixing a tuple number Π_u n_u!. -/
theorem stabilizer_count {k : ℕ} (v : Fin k → ℕ) :
    #{ρ : Perm (Fin k) | v ∘ ρ = v} = ∏ u ∈ (List.ofFn v).toFinset, ((List.ofFn v).count u)! := by
  have h := DomMulAct.stabilizer_card' v
  rw [Fintype.card_subtype] at h
  rw [h, ← Fin.univ_image_def v]
  refine prod_congr rfl fun u _ ↦ ?_
  rw [Fintype.card_subtype, count_ofFn]

/-- Summing over all permutations of the positions counts each rearrangement Π_u n_u! times. -/
theorem orbit_sum {V : Type*} [AddCommMonoid V] {k : ℕ} (v : Fin k → ℕ) (f : (Fin k → ℕ) → V) :
    ∑ σ : Perm (Fin k), f (v ∘ σ) =
      (∏ u ∈ (List.ofFn v).toFinset, ((List.ofFn v).count u)!) •
        ∑ w ∈ univ.image fun σ : Perm (Fin k) ↦ v ∘ σ, f w := by
  rw [Finset.sum_comp, Finset.smul_sum]
  refine sum_congr rfl fun w hw ↦ ?_
  obtain ⟨σ₀, _, rfl⟩ := mem_image.mp hw
  congr 1
  rw [← stabilizer_count v]
  refine card_nbij' (fun σ ↦ σ * σ₀⁻¹) (fun ρ ↦ ρ * σ₀) (fun σ hσ ↦ ?_) (fun ρ hρ ↦ ?_)
    (fun σ _ ↦ by simp) (fun ρ _ ↦ by simp)
  · simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hσ ⊢
    rw [Perm.coe_mul, ← Function.comp_assoc, hσ, Function.comp_assoc, ← Perm.coe_mul,
      mul_inv_cancel, Perm.coe_one, Function.comp_id]
  · simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hρ ⊢
    rw [Perm.coe_mul, ← Function.comp_assoc, hρ]

/-- The ordered tuples of trees whose graft is t are the rearrangements of t's children. -/
theorem graft_fiber {t k : ℕ} (ht : 0 < t) (hk : (children t).length = k) (w : Fin k → ℕ) :
    ((∀ i, 0 < w i) ∧ graft (List.ofFn w) = t) ↔
      w ∈ univ.image fun σ : Perm (Fin k) ↦ tuple k (children t) ∘ σ := by
  have hv := ofFn_tuple hk
  constructor
  · rintro ⟨hpos, hg⟩
    have hp : (children t).Perm (List.ofFn w) := by
      rw [← hg]
      exact children_graft fun c hc ↦ by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
        exact hpos i
    rw [← hv] at hp
    obtain ⟨σ, rfl⟩ := exists_perm_of_perm hp
    exact mem_image.mpr ⟨σ, mem_univ _, rfl⟩
  · intro hw
    obtain ⟨σ, _, rfl⟩ := mem_image.mp hw
    have hperm := σ.ofFn_comp_perm (tuple k (children t))
    rw [hv] at hperm
    have hmem : ∀ i, tuple k (children t) i ∈ children t := fun i ↦ by
      have : tuple k (children t) i ∈ List.ofFn (tuple k (children t)) :=
        List.mem_ofFn.mpr ⟨i, rfl⟩
      rwa [hv] at this
    exact ⟨fun i ↦ children_pos (hmem (σ i)), by rw [graft_perm hperm, graft_children ht]⟩

end
end MindFormal.A732TreeCoefficients
