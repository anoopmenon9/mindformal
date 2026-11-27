import MindFormal.Tools.Afriat
import MindFormal.Tools.QuantalIdentification
set_option linter.style.header false

/-! Finite systems of weak and strict order constraints, with the exact
cycle and tie-quotient tests. The numerical construction reuses Afriat's
proved rank; no second topological-sort argument is introduced. -/
namespace MindFormal.FiniteOrder
noncomputable section
open Set
attribute [local instance] Classical.propDecidable Classical.decEq
variable {I : Type*}

/-- A forbidden cycle is a strict edge with a return path of weak or
strict edges. The return path may be empty, so strict loops are forbidden. -/
def NoStrictCycle (weak strict : I → I → Prop) : Prop :=
  ∀ i j, strict i j → ¬ Relation.ReflTransGen (fun x y ↦ weak x y ∨ strict x y) j i

/-- Every weak-or-strict path preserves the weak numerical order. -/
theorem path_le {weak strict : I → I → Prop} {u : I → ℝ}
    (hw : ∀ i j, weak i j → u j ≤ u i) (hs : ∀ i j, strict i j → u j < u i)
    {i j : I} (hp : Relation.ReflTransGen (fun x y ↦ weak x y ∨ strict x y) i j) :
    u j ≤ u i := by
  have h := Relation.ReflTransGen.lift u (p := fun x y : ℝ ↦ y ≤ x)
    (fun x y h ↦ h.elim (hw x y) (fun h ↦ (hs x y h).le)) i j hp
  simpa only [Relation.reflTransGen_eq_self] using h

/-- A finite weak/strict utility system is feasible exactly when no cycle
contains a strict edge. Utilities are constructed by the existing Afriat rank. -/
theorem feasible_iff [Finite I] (weak strict : I → I → Prop) :
    (∃ u : I → ℝ, (∀ i j, weak i j → u j ≤ u i) ∧
      (∀ i j, strict i j → u j < u i)) ↔ NoStrictCycle weak strict := by
  constructor
  · rintro ⟨u, hw, hs⟩ i j hij hji
    exact (not_le_of_gt (hs i j hij)) (path_le hw hs hji)
  · intro hc
    let : Fintype I := Fintype.ofFinite I
    let d (i j : I) : ℝ := if strict i j then -1 else if weak i j then 0 else 1
    have hd (i j) : d i j ≤ 0 ↔ weak i j ∨ strict i j := by
      dsimp [d]
      split_ifs <;> simp_all
    have hn (i j) : d i j < 0 ↔ strict i j := by
      dsimp [d]
      split_ifs <;> simp_all
    have hg : Afriat.GARP d := by
      intro i j hp
      by_contra h
      exact hc j i ((hn j i).mp (lt_of_not_ge h))
        (Relation.ReflTransGen.mono (fun x y hxy ↦ (hd x y).mp hxy) i j hp)
    refine ⟨fun i ↦ (Afriat.rank d i : ℝ), ?_, ?_⟩
    · intro i j hij
      exact Nat.cast_le.mpr (Afriat.rank_le ((hd i j).mpr (Or.inl hij)))
    · intro i j hij
      exact Nat.cast_lt.mpr (Afriat.rank_lt hg ((hn i j).mpr hij))

/-- Strict utilities exist exactly when the strict graph is acyclic. -/
theorem strict_iff_acyclic [Finite I] (r : I → I → Prop) :
    (∃ u : I → ℝ, ∀ i j, r i j → u j < u i) ↔
      ∀ i, ¬ Relation.TransGen r i i := by
  constructor
  · rintro ⟨u, hu⟩ i hi
    have h := Relation.TransGen.lift u (p := fun x y : ℝ ↦ y < x) hu i i hi
    have : u i < u i := by simpa only [Relation.transGen_eq_self] using h
    exact lt_irrefl _ this
  · intro ha
    obtain ⟨u, _, hu⟩ := (feasible_iff (fun _ _ : I ↦ False) r).mpr (by
      intro i j hij hp
      exact ha i (Relation.TransGen.head' hij
        (Relation.ReflTransGen.mono (fun _ _ h ↦ h.resolve_left id) j i hp)))
    exact ⟨u, hu⟩

/-- Equality on declared ties propagates over their equivalence closure. -/
theorem tie_eq {tie : I → I → Prop} {u : I → ℝ}
    (ht : ∀ i j, tie i j → u i = u j) {i j : I} (h : Relation.EqvGen tie i j) :
    u i = u j := by
  induction h with
  | rel i j h => exact ht i j h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The actual strict graph on equivalence classes of declared ties. -/
def quotientStrict (tie strict : I → I → Prop)
    (a b : Quotient (Relation.EqvGen.setoid tie)) : Prop :=
  ∃ i j, Quotient.mk _ i = a ∧ Quotient.mk _ j = b ∧ strict i j

/-- The entry's two finite checks: no strict comparison within a tie
class, and no directed cycle in the strict graph on those classes. -/
def TieTest (tie strict : I → I → Prop) : Prop :=
  (∀ i j, Relation.EqvGen tie i j → ¬ strict i j) ∧
    ∀ a, ¬ Relation.TransGen (quotientStrict tie strict) a a

/-- Equality on ties and strict order on strict comparisons are feasible
exactly under the entry's tie-quotient test, in both directions. -/
theorem ties_iff [Finite I] (tie strict : I → I → Prop) :
    (∃ u : I → ℝ, (∀ i j, tie i j → u i = u j) ∧
      (∀ i j, strict i j → u j < u i)) ↔ TieTest tie strict := by
  constructor
  · rintro ⟨u, ht, hs⟩
    let v : Quotient (Relation.EqvGen.setoid tie) → ℝ :=
      Quotient.lift u (fun _ _ h ↦ tie_eq ht h)
    refine ⟨fun i j hij hsij ↦ ?_, (strict_iff_acyclic _).mp ⟨v, ?_⟩⟩
    · exact (ne_of_lt (hs i j hsij)) (tie_eq ht hij).symm
    · rintro a b ⟨i, j, rfl, rfl, hij⟩
      exact hs i j hij
  · intro ht
    obtain ⟨v, hv⟩ := (strict_iff_acyclic (quotientStrict tie strict)).mpr ht.2
    refine ⟨fun i ↦ v (Quotient.mk _ i), ?_, ?_⟩
    · intro i j hij
      exact congrArg v (Quotient.sound (Relation.EqvGen.rel i j hij))
    · intro i j hij
      exact hv _ _ ⟨i, j, rfl, rfl, hij⟩

/-- Fixed priority evaluation on a finite menu is exactly weak dominance
against all rivals and strict dominance against every earlier rival. -/
theorem winner_iff [LinearOrder I] (menu : Finset I)
    (w : I) (hw : w ∈ menu) (u : I → ℝ) :
    let : Nonempty {i // i ∈ menu} := ⟨⟨w, hw⟩⟩
    Quantal.winner (fun i : {i // i ∈ menu} ↦ u i.val) = ⟨w, hw⟩ ↔
      (∀ j ∈ menu, u j ≤ u w) ∧ (∀ j ∈ menu, j < w → u j < u w) := by
  let : Nonempty {i // i ∈ menu} := ⟨⟨w, hw⟩⟩
  dsimp only
  rw [Quantal.winner_eq_iff]
  constructor
  · rintro ⟨hm, hp⟩
    refine ⟨fun j hj ↦ hm ⟨j, hj⟩, fun j hj hjw ↦ ?_⟩
    apply lt_of_le_of_ne (hm ⟨j, hj⟩)
    intro he
    have hjmax : ∀ k : {i // i ∈ menu}, u k.val ≤ u j := fun k ↦ (hm k).trans_eq he.symm
    exact (not_le_of_gt hjw) (hp ⟨j, hj⟩ hjmax)
  · rintro ⟨hm, hp⟩
    refine ⟨fun j ↦ hm j.val j.property, fun j hj ↦ ?_⟩
    by_contra h
    have hjw : j.val < w := lt_of_not_ge h
    exact (not_lt_of_ge (hj ⟨w, hw⟩)) (hp j.val j.property hjw)
end
end MindFormal.FiniteOrder
