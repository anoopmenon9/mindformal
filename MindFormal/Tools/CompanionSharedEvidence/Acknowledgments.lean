import MindFormal.Tools.A630NativeMargins.Information
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.CompanionSharedEvidence
noncomputable section
open Set A630NativeMargins A640SharedReports.RecordGraph

/-- The alternating adjacent-pair records of a finite lost-acknowledgment
chain. World zero is the undelivered message; every world is retained. -/
def ackPartition (m : ℕ) (i : Bool) : Setoid (Fin (m+1)) :=
  Setoid.ker (fun x ↦ if i then (x.val+1)/2 else x.val/2)

def delivered (m : ℕ) : Set (Fin (m+1)) := {x | 0 < x.val}

theorem ack_distance {m : ℕ} (i : Bool) (x y : Fin (m+1))
    (same : ackPartition m i x y) : x.val ≤ y.val+1 ∧ y.val ≤ x.val+1 := by
  cases i <;> change (if _ then _ else _) = (if _ then _ else _) at same <;>
    simp only [Bool.false_eq_true, ↓reduceIte] at same <;> omega

theorem ack_adjacent {m : ℕ} (x y : Fin (m+1)) (next : y.val = x.val+1) :
    ∃ i, ackPartition m i x y := by
  by_cases even : x.val%2 = 0
  · refine ⟨false, ?_⟩
    change x.val/2 = y.val/2
    omega
  · refine ⟨true, ?_⟩
    change (x.val+1)/2 = (y.val+1)/2
    omega

theorem ack_connected (m : ℕ) (x y : Fin (m+1)) :
    common (ackPartition m) x y := by
  have reach : ∀ k (hk : k < m+1), common (ackPartition m) 0 ⟨k,hk⟩ := by
    intro k
    induction k with
    | zero => intro hk; exact (common (ackPartition m)).refl' 0
    | succ k ih =>
      intro hk
      have hk' : k < m+1 := by omega
      obtain ⟨i,hi⟩ := ack_adjacent (⟨k,hk'⟩ : Fin (m+1)) ⟨k+1,hk⟩ rfl
      exact (common (ackPartition m)).trans' (ih hk') (le_iSup (ackPartition m) i hi)
  exact (common (ackPartition m)).trans' ((common (ackPartition m)).symm'
    (reach x.val x.isLt)) (reach y.val y.isLt)

/-- One knowledge iteration removes exactly the next world in the chain.
This proves arbitrary finite depth directly, including the endpoint. -/
theorem ack_knowledge (m n : ℕ) :
    knowledge (ackPartition m) (delivered m) n = {x | n < x.val} := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [knowledge,ih]
    ext x
    constructor
    · rintro ⟨hx,all⟩
      change n < x.val at hx
      change n+1 < x.val
      have hx0 : 0 < x.val := by exact lt_of_le_of_lt (Nat.zero_le n) hx
      let y : Fin (m+1) := ⟨x.val-1, by omega⟩
      obtain ⟨i,hi⟩ := ack_adjacent y x (by dsimp [y]; omega)
      have hn := all i y ((ackPartition m i).symm' hi)
      change n < x.val-1 at hn
      omega
    · intro hx
      change n+1 < x.val at hx
      refine ⟨by change n < x.val; omega, ?_⟩
      intro i y same
      have hdist := ack_distance i x y same
      change n < y.val
      omega

theorem ack_information_obstruction (m : ℕ) (positive : 0 < m) :
    (∀ x y, common (ackPartition m) x y) ∧
    (⟨m,by omega⟩ : Fin (m+1)) ∈ knowledge (ackPartition m) (delivered m) (m-1) ∧
    (⟨m,by omega⟩ : Fin (m+1)) ∉ knowledge (ackPartition m) (delivered m) m ∧
    commonKnowledge (ackPartition m) (delivered m) = ∅ := by
  refine ⟨ack_connected m, ?_, ?_, ?_⟩
  · rw [ack_knowledge]
    change m-1 < m
    omega
  · rw [ack_knowledge]
    exact lt_irrefl m
  · ext x
    constructor
    · intro hx
      have h := hx (m+1)
      rw [ack_knowledge] at h
      have hxlt := x.isLt
      change m+1 < x.val at h
      exact False.elim (by omega)
    · simp

end
end MindFormal.CompanionSharedEvidence
