import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Factors
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Fin

set_option linter.style.header false
set_option linter.style.longLine false

/-!
RC9.9a's trees. A finite unordered rooted tree is coded by its Matula–Göbel number: the one-vertex
tree • is 1, and the tree whose root has the children t₁, …, t_j is p_{t₁} ⋯ p_{t_j}, p_k the k-th
prime. By unique factorization this is a one-to-one coding of unordered rooted trees by the positive
integers, and a tree's children, with their multiplicities, are read off its prime factors. On it
the vertex count |t|, the tree factorial Γ_tree(t) = |t| Π_h Γ_tree(t_h) and the symmetry factor
Γ_sym(t) = Π_u n_u! Π_h Γ_sym(t_h) (n_u the multiplicity of each distinct child) are defined as the
source defines them. Pure combinatorics, no mind.
-/

namespace MindFormal.A732TreeCoefficients
noncomputable section
open Finset
open scoped Nat

/-- The k-th prime, k ≥ 1 (p₁ = 2). -/
def prime (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- The index of a prime p in the list of primes (p_{primeIndex p} = p). -/
def primeIndex (p : ℕ) : ℕ := Nat.count Nat.Prime p + 1

theorem prime_prime (k : ℕ) : (prime k).Prime := Nat.prime_nth_prime _

theorem primeIndex_prime {k : ℕ} (hk : 0 < k) : primeIndex (prime k) = k := by
  rw [primeIndex, prime, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]; omega

theorem prime_primeIndex {p : ℕ} (hp : p.Prime) : prime (primeIndex p) = p := by
  rw [prime, primeIndex, Nat.add_sub_cancel]; exact Nat.nth_count hp

theorem count_prime_le (n : ℕ) : Nat.count Nat.Prime n ≤ n - 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ]
    split_ifs with h
    · have := h.two_le; omega
    · omega

/-- A tree's children, as the list of the indices of its prime factors. -/
def children (t : ℕ) : List ℕ := (Nat.primeFactorsList t).map primeIndex

theorem children_lt {t c : ℕ} (h : c ∈ children t) : c < t := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  have hpp := Nat.prime_of_mem_primeFactorsList hp
  have hle := Nat.le_of_mem_primeFactorsList hp
  have := count_prime_le p
  have := hpp.two_le
  unfold primeIndex
  omega

theorem children_pos {t c : ℕ} (h : c ∈ children t) : 0 < c := by
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp h
  exact Nat.succ_pos _

/-- The tree whose root has the listed children. -/
def graft (l : List ℕ) : ℕ := (l.map prime).prod

theorem graft_children {t : ℕ} (ht : 0 < t) : graft (children t) = t := by
  rw [graft, children, List.map_map]
  have : (Nat.primeFactorsList t).map (prime ∘ primeIndex) = Nat.primeFactorsList t := by
    conv_rhs => rw [← List.map_id (Nat.primeFactorsList t)]
    exact List.map_congr_left fun p hp ↦ prime_primeIndex (Nat.prime_of_mem_primeFactorsList hp)
  rw [this]
  exact Nat.prod_primeFactorsList ht.ne'

theorem children_graft {l : List ℕ} (hl : ∀ c ∈ l, 0 < c) : (children (graft l)).Perm l := by
  have h := Nat.primeFactorsList_unique (n := graft l) (l := l.map prime) rfl fun p hp ↦ by
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hp
    exact prime_prime c
  have h2 := h.symm.map primeIndex
  rw [List.map_map] at h2
  have h3 : l.map (primeIndex ∘ prime) = l := by
    conv_rhs => rw [← List.map_id l]
    exact List.map_congr_left fun c hc ↦ primeIndex_prime (hl c hc)
  rw [h3] at h2
  exact h2

theorem graft_perm {l l' : List ℕ} (h : l.Perm l') : graft l = graft l' := (h.map prime).prod_eq

theorem graft_pos (l : List ℕ) : 0 < graft l :=
  List.prod_pos_iff_forall_pos_nat.mpr fun p hp ↦ by
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hp
    exact (prime_prime c).pos

/-- RC9.9a: the vertex count |t|. -/
def size (t : ℕ) : ℕ := 1 + ((children t).attach.map fun c ↦ size c.1).sum
termination_by t
decreasing_by exact children_lt c.2

/-- RC9.9a: the tree factorial, Γ_tree(•) = 1 and Γ_tree(t) = |t| Π_h Γ_tree(t_h). -/
def treeFactorial (t : ℕ) : ℕ := size t * ((children t).attach.map fun c ↦ treeFactorial c.1).prod
termination_by t
decreasing_by exact children_lt c.2

/-- RC9.9a: the symmetry factor, Γ_sym(•) = 1 and Γ_sym(t) = Π_u n_u! Π_h Γ_sym(t_h), n_u the
multiplicity of each distinct child tree u. -/
def symmetryFactor (t : ℕ) : ℕ :=
  (∏ u ∈ (children t).toFinset, ((children t).count u)!) *
    ((children t).attach.map fun c ↦ symmetryFactor c.1).prod
termination_by t
decreasing_by exact children_lt c.2

theorem size_eq (t : ℕ) : size t = 1 + ((children t).map size).sum := by
  rw [size]
  congr 2
  exact List.attach_map_val

theorem treeFactorial_eq (t : ℕ) :
    treeFactorial t = size t * ((children t).map treeFactorial).prod := by
  rw [treeFactorial]
  congr 2
  exact List.attach_map_val

theorem symmetryFactor_eq (t : ℕ) : symmetryFactor t =
    (∏ u ∈ (children t).toFinset, ((children t).count u)!) *
      ((children t).map symmetryFactor).prod := by
  rw [symmetryFactor]
  congr 2
  exact List.attach_map_val

theorem size_pos (t : ℕ) : 0 < size t := by rw [size_eq]; omega

theorem size_child_lt {t c : ℕ} (h : c ∈ children t) : size c < size t := by
  rw [size_eq t]
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := size) h)
  omega

theorem length_children_le (t : ℕ) : (children t).length ≤ size t - 1 := by
  rw [size_eq t]
  have : (children t).length ≤ ((children t).map size).sum := by
    have h := List.length_le_sum_of_one_le ((children t).map size) fun x hx ↦ by
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
      exact size_pos c
    simpa using h
  omega

theorem treeFactorial_pos (t : ℕ) : 0 < treeFactorial t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rw [treeFactorial_eq]
    exact Nat.mul_pos (size_pos t) (List.prod_pos_iff_forall_pos_nat.mpr fun x hx ↦ by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      exact ih c (children_lt hc))

theorem symmetryFactor_pos (t : ℕ) : 0 < symmetryFactor t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rw [symmetryFactor_eq]
    exact Nat.mul_pos (prod_pos fun u _ ↦ Nat.factorial_pos _)
      (List.prod_pos_iff_forall_pos_nat.mpr fun x hx ↦ by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      exact ih c (children_lt hc))

/-- A bound on the codes of the trees with at most m + 1 vertices. -/
def codeBound : ℕ → ℕ
  | 0 => 1
  | m + 1 => prime (codeBound m) ^ (m + 1)

theorem le_codeBound (m : ℕ) : ∀ t, 0 < t → size t ≤ m + 1 → t ≤ codeBound m := by
  induction m with
  | zero =>
    intro t ht hs
    have hl := length_children_le t
    have hnil : children t = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [← graft_children ht, hnil]
    simp [graft, codeBound]
  | succ m ih =>
    intro t ht hs
    rw [← graft_children ht, graft, codeBound]
    have hbound : ∀ x ∈ (children t).map prime, x ≤ prime (codeBound m) := by
      intro x hx
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      have hcb := ih c (children_pos hc) (by have := size_child_lt hc; omega)
      exact Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega)
    calc ((children t).map prime).prod ≤ prime (codeBound m) ^ ((children t).map prime).length :=
          List.prod_le_pow_length _ _ hbound
      _ ≤ prime (codeBound m) ^ (m + 1) := by
          rw [List.length_map]
          exact Nat.pow_le_pow_right (prime_prime _).pos (by have := length_children_le t; omega)

/-- RC9.9a: the trees with exactly m vertices. -/
def treesOfSize (m : ℕ) : Finset ℕ :=
  (range (codeBound m + 1)).filter fun t ↦ 0 < t ∧ size t = m

theorem mem_treesOfSize {m t : ℕ} : t ∈ treesOfSize m ↔ 0 < t ∧ size t = m := by
  simp only [treesOfSize, mem_filter, mem_range, and_iff_right_iff_imp]
  intro h
  have := le_codeBound m t h.1 (by omega)
  omega

end
end MindFormal.A732TreeCoefficients
