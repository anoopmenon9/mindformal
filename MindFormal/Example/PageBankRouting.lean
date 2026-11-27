import MindFormal.Example.PageBank
import MindFormal.Example.PageBankTargets
set_option linter.style.header false

/-! Algebra of the existing mark-copying router and a separate NOR specification. -/
namespace MindFormal.PageBank
noncomputable section
open Set
attribute [local instance] Classical.decEq Classical.propDecidable

variable {M n : ℕ} (P : Program M n)

private theorem finRange_get (j : Fin n) :
    (List.finRange n)[j.val]'(by simp) = j := by
  apply Fin.ext
  simp

/-- The marks obtained by copying a prefix of received labels. This is a
derived description of `route`, with no state or additional interface. -/
def copiedMarks (c : Fin n → Fin 3) (k : ℕ) : Fin M → Bool :=
  ((List.finRange n).take k).foldl
    (fun marks j ↦ Function.update marks (P.gates j).2.2 (c j == 2)) P.initial

theorem copiedMarks_zero (c : Fin n → Fin 3) : copiedMarks P c 0 = P.initial := rfl

theorem copiedMarks_succ (c : Fin n → Fin 3) (j : Fin n) :
    copiedMarks P c (j.val + 1) = Function.update (copiedMarks P c j)
      (P.gates j).2.2 (c j == 2) := by
  unfold copiedMarks
  rw [List.take_succ_eq_append_getElem (by simp), List.foldl_append, finRange_get]
  rfl

private theorem route_prefix (l : Fin (n + 1) → Fin 3 ⊕ Unit)
    (c : Fin n → Fin 3) (xs ys : List (Fin n))
    (hl : ∀ j ∈ xs, l j.succ = Sum.inl (c j)) (marks : Fin M → Bool) :
    route P l marks (xs ++ ys) = route P l
      (xs.foldl (fun m j ↦ Function.update m (P.gates j).2.2 (c j == 2)) marks) ys := by
  induction xs generalizing marks with
  | nil => rfl
  | cons j js ih =>
    simp only [List.cons_append, route, hl j (List.mem_cons_self ..), List.foldl_cons]
    exact ih (fun k hk ↦ hl k (List.mem_cons_of_mem j hk)) _

/-- After the header and j received gate acts, the strict-past router offers
gate j with exactly its copied marks. Later labels are irrelevant. -/
theorem mode_at (l : Fin (n + 1) → Fin 3 ⊕ Unit) (c : Fin n → Fin 3)
    (j : Fin n) (header : Fin 3) (h0 : l 0 = Sum.inl header)
    (hprev : ∀ k : Fin n, k.val < j.val → l k.succ = Sum.inl (c k))
    (hnext : l j.succ = Sum.inr ()) :
    mode P l = some (some (j, copiedMarks P c j (P.gates j).1,
      copiedMarks P c j (P.gates j).2.1)) := by
  unfold mode
  rw [h0, ← List.take_append_drop j.val (List.finRange n)]
  rw [route_prefix P l c]
  · rw [List.drop_eq_getElem_cons (by simp), finRange_get, route, hnext]
    rfl
  · intro k hk
    obtain ⟨i, hi, hki⟩ := List.mem_take_iff_getElem.mp hk
    have he : (⟨i, by simpa using (lt_min_iff.mp hi).2⟩ : Fin n) = k := by
      exact (finRange_get ⟨i, by simpa using (lt_min_iff.mp hi).2⟩).symm.trans hki
    apply hprev k
    rw [← he]
    exact (lt_min_iff.mp hi).1

/-- Changing received labels after the copied prefix cannot affect its marks. -/
theorem copiedMarks_congr (c d : Fin n → Fin 3) (k : ℕ)
    (he : ∀ j : Fin n, j.val < k → c j = d j) :
    copiedMarks P c k = copiedMarks P d k := by
  unfold copiedMarks
  have hh : ∀ j ∈ (List.finRange n).take k, c j = d j := by
    intro j hj
    obtain ⟨i, hi, hij⟩ := List.mem_take_iff_getElem.mp hj
    have heq : (⟨i, by simpa using (lt_min_iff.mp hi).2⟩ : Fin n) = j := by
      exact (finRange_get ⟨i, by simpa using (lt_min_iff.mp hi).2⟩).symm.trans hij
    apply he j
    rw [← heq]
    exact (lt_min_iff.mp hi).1
  generalize (List.finRange n).take k = xs at hh ⊢
  generalize P.initial = marks
  induction xs generalizing marks with
  | nil => rfl
  | cons j js ih =>
    simp only [List.foldl_cons, hh j (List.mem_cons_self ..)]
    exact ih (fun l hl ↦ hh l (List.mem_cons_of_mem j hl)) _

/-- Ideal NOR evaluation is only a specification; the world reads `route`. -/
def idealMarks : ℕ → Fin M → Bool
  | 0 => P.initial
  | k + 1 => if h : k < n then
      Function.update (idealMarks k) (P.gates ⟨k, h⟩).2.2
        (!(idealMarks k (P.gates ⟨k, h⟩).1 || idealMarks k (P.gates ⟨k, h⟩).2.1))
    else idealMarks k

/-- Decoding the ideal next bit at each prefix determines every copied mark.
This is the mark-readout induction used by the original exact-bank result. -/
theorem copiedMarks_eq_of_bits (c : Fin n → Fin 3) {k : ℕ} (hk : k ≤ n)
    (hc : ∀ j : Fin n, j.val < k → (c j == 2) =
      !(idealMarks P j (P.gates j).1 || idealMarks P j (P.gates j).2.1)) :
    copiedMarks P c k = idealMarks P k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let j : Fin n := ⟨k, by omega⟩
    rw [show k + 1 = j.val + 1 from rfl, copiedMarks_succ, hc j (by dsimp [j]; omega)]
    rw [show (j.val : ℕ) = k from rfl, ih (by omega) (fun l hl ↦ hc l (by omega))]
    simp only [idealMarks, show k < n by omega, dite_true]
    rfl

/-- A prefix of correctly decoded native labels gives exactly the ideal NOR
marks. Neither this specification nor NOR is used by the world's router. -/
theorem copiedMarks_eq_ideal (c : Fin n → Fin 3) {k : ℕ} (hk : k ≤ n)
    (hc : ∀ j : Fin n, j.val < k → correct
      (copiedMarks P c j (P.gates j).1) (copiedMarks P c j (P.gates j).2.1) (c j)) :
    copiedMarks P c k = idealMarks P k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let j : Fin n := ⟨k, by omega⟩
    have hp := ih (by omega) (fun l hl ↦ hc l (by omega))
    have he := correct_decodes _ _ (c j) (hc j (by dsimp [j]; omega))
    rw [show k + 1 = j.val + 1 from rfl, copiedMarks_succ, he]
    change Function.update (copiedMarks P c k) _ _ = _
    rw [hp]
    simp only [idealMarks, j.isLt]
    rfl

end
end MindFormal.PageBank
