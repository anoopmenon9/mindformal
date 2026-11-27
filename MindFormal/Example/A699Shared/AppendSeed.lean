import MindFormal.Example.A699Shared.PricedSeedBattery
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set AstraCarried
open scoped BigOperators
variable {N : ℕ}

/-- A final short unit-dose plateau seeds the desired entrance while
carrying the complete preceding bank. It is an experience block, not a
state assignment; its duration and full writer map remain explicit. -/
def appendSeed (p : BlockProgram N) (a : Fin N → ℝ) (ha : ∀ i, 0 ≤ a i)
    (ha2 : 0 < ∑ i, a i ^ 2) (hbudget : ∀ i, (∑ k : Fin p.length, p.level k i) + a i ≤ 1)
    (η : ℝ) (hη : 0 ≤ η) : BlockProgram N where
  length := p.length+1
  level := fun k ↦ if k=p.length then a else p.level k
  duration := fun k ↦ if k=p.length then η else p.duration k
  nonnegative := fun k i ↦ by split_ifs <;> first | exact ha i | exact p.nonnegative k i
  durations_nonnegative := fun k ↦ by
    split_ifs <;> first | exact hη | exact p.durations_nonnegative k
  nonempty := fun k hk ↦ by
    split_ifs with he
    · exact ha2
    · exact p.nonempty k (by omega)
  budget := fun i ↦ by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ite_true]
    have he : (∑ k : Fin p.length, (if (k : ℕ)=p.length then a else p.level k) i) =
        ∑ k : Fin p.length, p.level k i := by
      apply Finset.sum_congr rfl
      intro k _
      rw [ite_eq_right (Nat.ne_of_lt k.2)]
    rw [he]
    exact hbudget i

variable (p : BlockProgram N) (a : Fin N → ℝ) (ha : ∀ i, 0 ≤ a i)
    (ha2 : 0 < ∑ i, a i ^ 2) (hbudget : ∀ i, (∑ k : Fin p.length, p.level k i) + a i ≤ 1)
    (η : ℝ) (hη : 0 ≤ η)

theorem appendSeed_bank_prefix (P : Parameters) (k : ℕ) (hk : k ≤ p.length) :
    blockBank P (appendSeed p a ha ha2 hbudget η hη).level
      (appendSeed p a ha ha2 hbudget η hη).duration 0 k =
      blockBank P p.level p.duration 0 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk' : k ≠ p.length := by omega
    simp only [blockBank,ih (by omega)]
    simp only [appendSeed,hk',ite_false]

theorem appendSeed_bank (P : Parameters) :
    let q := appendSeed p a ha ha2 hbudget η hη
    blockBank P q.level q.duration 0 q.length =
      AstraCarried.heldBank P a (blockBank P p.level p.duration 0 p.length) η := by
  dsimp only
  change AstraCarried.heldBank P _ _ _ = _
  rw [appendSeed_bank_prefix p a ha ha2 hbudget η hη P p.length le_rfl]
  simp only [appendSeed,ite_true]

theorem appendSeed_time_prefix (k : ℕ) (hk : k ≤ p.length) :
    blockTime (appendSeed p a ha ha2 hbudget η hη).duration k = blockTime p.duration k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk' : k ≠ p.length := by omega
    simp only [blockTime_succ,ih (by omega)]
    simp only [appendSeed,hk',ite_false]

theorem appendSeed_time :
    let q := appendSeed p a ha ha2 hbudget η hη
    blockTime q.duration q.length = blockTime p.duration p.length+η := by
  dsimp only
  change blockTime _ (p.length+1) = _
  rw [blockTime_succ,appendSeed_time_prefix p a ha ha2 hbudget η hη p.length le_rfl]
  simp only [appendSeed,ite_true]

theorem appendSeed_time_pos (hηpos : 0 < η) :
    let q := appendSeed p a ha ha2 hbudget η hη
    0 < blockTime q.duration q.length := by
  dsimp only
  rw [appendSeed_time]
  exact add_pos_of_nonneg_of_pos (blockTime_nonneg p.duration p.durations_nonnegative p.length)
    hηpos

theorem appendSeed_lastActivity (hηpos : 0 < η) :
    (appendSeed p a ha ha2 hbudget η hη).lastActivity = a := by
  let q := appendSeed p a ha ha2 hbudget η hη
  have ht : blockTime q.duration p.length < blockTime q.duration (p.length+1) := by
    rw [blockTime_succ]
    have hd : q.duration p.length = η := by simp only [q,appendSeed,ite_true]
    rw [hd]
    linarith
  have he := blockDisplay_at q.length q.level q.duration q.nonnegative q.durations_nonnegative
    ⟨p.length,by dsimp [q,appendSeed]; omega⟩ ⟨ht,le_rfl⟩
  change q.lastActivity = _ at he
  simpa only [q,appendSeed,ite_true] using he

end
end MindFormal.A699Shared
