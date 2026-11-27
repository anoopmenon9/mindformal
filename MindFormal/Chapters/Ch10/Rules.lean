import Mathlib
set_option linter.style.header false

/-! Chapter 10: the finite word instrument, its eight exact majority tests, the
matched-prefix cut, and the partition closure comparison. No acquisition is assumed here. -/

namespace MindFormal.Logic
noncomputable section
open Set

variable {C : Type*}

def Weakening (m : ℕ) (R : List C → C → Prop) : Prop :=
  ∀ w j i, w.length + 1 ≤ m → R w i → R (w ++ [j]) i

def Contraction (m : ℕ) (R : List C → C → Prop) : Prop :=
  ∀ w j i, w.length + 2 ≤ m → (R (w ++ [j]) i ↔ R (w ++ [j, j]) i)

def Exchange (m : ℕ) (R : List C → C → Prop) : Prop :=
  ∀ w v i, w.length ≤ m → w.Perm v → (R w i ↔ R v i)

def Cut (m : ℕ) (R : List C → C → Prop) : Prop :=
  ∀ w j i, w.length + 1 ≤ m → R w j → R (w ++ [j]) i → R w i

def Cautious (m : ℕ) (R : List C → C → Prop) : Prop :=
  ∀ w j i, w.length + 1 ≤ m → R w j → R w i → R (w ++ [j]) i

def Reflexive (m : ℕ) (R : List C → C → Prop) : Prop :=
  ∀ w j, w.length ≤ m → j ∈ w → R w j

def SemanticClosure (m : ℕ) (R : List C → C → Prop) (entails : Set C → C → Prop) : Prop :=
  ∀ w S i, w.length ≤ m → (∀ j ∈ S, R w j) → entails S i → R w i

def DescriptionInvariant (m : ℕ) (R : List C → C → Prop)
    (equiv : (List C × C) → (List C × C) → Prop) : Prop :=
  ∀ w v i j, w.length ≤ m → v.length ≤ m → equiv (w,i) (v,j) → (R w i ↔ R v j)

def Majority (p : List C → C → ℝ) (w : List C) (i : C) : Prop := 1 / 2 < p w i

theorem majority_tests (p : List C → C → ℝ) (m : ℕ)
    (entails : Set C → C → Prop) (equiv : (List C × C) → (List C × C) → Prop) :
    (Weakening m (Majority p) ↔
      ¬ ∃ w j i, w.length + 1 ≤ m ∧ 1/2 < p w i ∧ p (w ++ [j]) i ≤ 1/2) ∧
    (Contraction m (Majority p) ↔
      ¬ ∃ w j i, w.length + 2 ≤ m ∧ ¬ (1/2 < p (w ++ [j]) i ↔ 1/2 < p (w ++ [j,j]) i)) ∧
    (Exchange m (Majority p) ↔
      ¬ ∃ w v i, w.length ≤ m ∧ w.Perm v ∧ ¬ (1/2 < p w i ↔ 1/2 < p v i)) ∧
    (Cut m (Majority p) ↔
      ¬ ∃ w j i, w.length + 1 ≤ m ∧ 1/2 < p w j ∧ 1/2 < p (w ++ [j]) i ∧ p w i ≤ 1/2) ∧
    (Cautious m (Majority p) ↔
      ¬ ∃ w j i, w.length + 1 ≤ m ∧ 1/2 < p w j ∧ 1/2 < p w i ∧ p (w ++ [j]) i ≤ 1/2) ∧
    (Reflexive m (Majority p) ↔
      ¬ ∃ w j, w.length ≤ m ∧ j ∈ w ∧ p w j ≤ 1/2) ∧
    (SemanticClosure m (Majority p) entails ↔
      ¬ ∃ w S i, w.length ≤ m ∧ (∀ j ∈ S, 1/2 < p w j) ∧ entails S i ∧ p w i ≤ 1/2) ∧
    (DescriptionInvariant m (Majority p) equiv ↔
      ¬ ∃ w v i j, w.length ≤ m ∧ v.length ≤ m ∧ equiv (w,i) (v,j) ∧
        ¬ (1/2 < p w i ↔ 1/2 < p v j)) := by
  simp only [Weakening, Contraction, Exchange, Cut, Cautious, Reflexive,
    SemanticClosure, DescriptionInvariant, Majority, not_exists, not_and, not_not, not_le]
  tauto

theorem weakening_cautious {m : ℕ} {R : List C → C → Prop} (hW : Weakening m R) :
    Cautious m R := fun w j i hw _ hi ↦ hW w j i hw hi

theorem cautious_cut_iff (m : ℕ) (R : List C → C → Prop) :
    Cautious m R ∧ Cut m R ↔
      ∀ w j, w.length + 1 ≤ m → R w j → ∀ i, (R (w ++ [j]) i ↔ R w i) := by
  constructor
  · rintro ⟨hC,hT⟩ w j hw hj i
    exact ⟨hT w j i hw hj, hC w j i hw hj⟩
  · intro h
    exact ⟨fun w j i hw hj hi ↦ (h w j hw hj i).2 hi,
      fun w j i hw hj hi ↦ (h w j hw hj i).1 hi⟩

theorem weakening_cut_reflexive_contraction {m : ℕ} {R : List C → C → Prop}
    (hW : Weakening m R) (hT : Cut m R) (hR : Reflexive m R) : Contraction m R := by
  intro w j i hw
  have hw' : (w ++ [j]).length + 1 ≤ m := by
    simp only [List.length_append, List.length_singleton]
    omega
  have hj : R (w ++ [j]) j := hR _ j (by omega) (by simp)
  have he : (w ++ [j]) ++ [j] = w ++ [j,j] := by simp
  constructor
  · intro hi
    simpa only [he] using hW (w ++ [j]) j i hw' hi
  · intro hi
    exact hT (w ++ [j]) j i hw' hj (he.symm ▸ hi)

def groupClosure (r : Setoid C) (S : Set C) : Set C := {i | ∃ j ∈ S, r.r i j}

theorem group_closure_properties (r : Setoid C) :
    (∀ S : Set C, S ⊆ groupClosure r S) ∧
    Monotone (groupClosure r) ∧
    (∀ S, groupClosure r (groupClosure r S) = groupClosure r S) := by
  refine ⟨fun S i hi ↦ ⟨i,hi,r.refl i⟩, fun S U h i ⟨j,hj,hij⟩ ↦ ⟨j,h hj,hij⟩, ?_⟩
  intro S
  ext i
  constructor
  · rintro ⟨j,⟨k,hk,hjk⟩,hij⟩
    exact ⟨k,hk,r.trans hij hjk⟩
  · rintro ⟨j,hj,hij⟩
    exact ⟨j,⟨j,hj,r.refl j⟩,hij⟩

def groupRelation (r : Setoid C) (w : List C) (i : C) : Prop :=
  i ∈ groupClosure r {j | j ∈ w}

theorem group_rules (r : Setoid C) (m : ℕ) :
    Weakening m (groupRelation r) ∧ Contraction m (groupRelation r) ∧
    Exchange m (groupRelation r) ∧ Cut m (groupRelation r) ∧
    Cautious m (groupRelation r) ∧ Reflexive m (groupRelation r) := by
  have hW : Weakening m (groupRelation r) := by
    rintro w j i _ ⟨k,hk,hik⟩
    exact ⟨k,List.mem_append_left _ hk,hik⟩
  have hR : Reflexive m (groupRelation r) := fun w j _ hj ↦ ⟨j,hj,r.refl j⟩
  have hT : Cut m (groupRelation r) := by
    rintro w j i _ ⟨k,hk,hjk⟩ ⟨l,hl,hil⟩
    rcases List.mem_append.mp hl with hl | hl
    · exact ⟨l,hl,hil⟩
    · have : l = j := List.mem_singleton.mp hl
      subst l
      exact ⟨k,hk,r.trans hil hjk⟩
  refine ⟨hW,weakening_cut_reflexive_contraction hW hT hR,?_,hT,weakening_cautious hW,hR⟩
  intro w v i _ hp
  constructor <;> rintro ⟨j,hj,hij⟩
  · exact ⟨j,hp.mem_iff.mp hj,hij⟩
  · exact ⟨j,hp.mem_iff.mpr hj,hij⟩

end

/-! The finite mask check is computable and is reduced by the Lean kernel. It checks
tables, never a noisy acquisition or execution of those tables. -/
def binaryWords : ℕ → List (List (Fin 2))
  | 0 => [[]]
  | k+1 => (binaryWords k).flatMap fun w ↦ [w ++ [0], w ++ [1]]

def binaryBattery (m : ℕ) : List (List (Fin 2)) :=
  (List.range (m+1)).flatMap binaryWords

def wordAddress : List (Fin 2) → ℕ
  | [] => 0
  | w => 2 ^ w.length - 1 + w.foldl (fun n c ↦ 2*n+c.val) 0

def maskRelation (mask : ℕ) (w : List (Fin 2)) (i : Fin 2) : Bool :=
  mask.testBit (2 * wordAddress w + i.val)

def binaryProfile (R : List (Fin 2) → Fin 2 → Bool) : ℕ :=
  let letters : List (Fin 2) := [0,1]
  let weak := (binaryBattery 2).all fun w ↦ letters.all fun j ↦ letters.all fun i ↦
    !(R w i) || R (w ++ [j]) i
  let contract := (binaryBattery 1).all fun w ↦ letters.all fun j ↦ letters.all fun i ↦
    R (w ++ [j]) i == R (w ++ [j,j]) i
  let exchange := (binaryBattery 3).all fun w ↦ (binaryBattery 3).all fun v ↦
    !(decide (w.count 0 = v.count 0 ∧ w.count 1 = v.count 1)) ||
      letters.all (fun i ↦ R w i == R v i)
  let cut := (binaryBattery 2).all fun w ↦ letters.all fun j ↦ letters.all fun i ↦
    !(R w j && R (w ++ [j]) i) || R w i
  8*weak.toNat + 4*contract.toNat + 2*exchange.toNat + cut.toNat

def runtimeMasks : List ℕ :=
  [0x149,0x141,0x49,0x41,0x108189,0x100101,0x8089,0x1,
   0x3febfefa,0x14040,0x3ffffffa,0x454040,0x3e8388,0x140100,0x1fffdfdd,0x2fff6f64]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
-- Kernel reduction checks sixteen complete binary batteries, including all permutations.
theorem runtime_profiles : runtimeMasks.map (fun k ↦ binaryProfile (maskRelation k)) =
    List.range 16 := by decide +kernel

set_option maxRecDepth 10000 in
theorem formation_tables :
    binaryProfile (fun w i ↦ w.getLast? == some i) = 5 ∧
    binaryProfile (fun w _ ↦ !w.isEmpty) = 15 := by decide +kernel

end MindFormal.Logic
