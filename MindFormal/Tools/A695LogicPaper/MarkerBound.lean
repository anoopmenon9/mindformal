import MindFormal.Tools.A695LogicPaper.InputSchedule
import MindFormal.Tools.A695LogicPaper.DrawAccounting

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.RandomInput
open A595Paper
open scoped BigOperators

/-- Syntax counts agree with the finite positions of the input scan. -/
theorem markerCount_sum (f : ℤ → Cell) (z : ℤ) (n : ℕ) :
    markerCount f z n=∑ k : Fin n,(f (z+k)).candidate.toNat := by
  induction n generalizing z with
  | zero => simp [markerCount]
  | succ n ih =>
    rw [markerCount,ih,Fin.sum_univ_succ]
    simp only [Fin.val_zero,Nat.cast_zero,add_zero,Fin.val_succ,Nat.cast_add,Nat.cast_one]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    congr 2
    ring_nf

theorem markerCount_bound (f : ℤ → Cell) (z : ℤ) (n K : ℕ) (slot : Fin K → ℤ)
    (hslot : ∀ k : Fin n,(f (z+k)).candidate=true → ∃ i,z+k=slot i) :
    markerCount f z n≤K := by
  classical
  let S := {k : Fin n // (f (z+k)).candidate=true}
  let select : S → Fin K := fun k ↦ Classical.choose (hslot k.val k.property)
  have hs : ∀ k : S,z+k.val=slot (select k) := fun k ↦
    Classical.choose_spec (hslot k.val k.property)
  have hi : Function.Injective select := by
    intro a b he
    apply Subtype.ext
    apply Fin.ext
    have hh := (hs a).trans ((congrArg slot he).trans (hs b).symm)
    exact_mod_cast (show ((a.val.val : ℕ) : ℤ)=b.val.val by omega)
  have hcard := Fintype.card_le_of_injective select hi
  have he : markerCount f z n=Fintype.card S := by
    rw [markerCount_sum]
    simp only [S,Fintype.card_subtype,Finset.card_filter]
    apply Finset.sum_congr rfl
    intro k _
    cases (f (z+k)).candidate <;> simp
  rw [he]
  simpa only [Fintype.card_fin] using hcard

end MindFormal.A695LogicPaper.RandomInput

namespace MindFormal.A695LogicPaper.GenericPaper
open A595Paper RandomInput
namespace Description
variable (D : Description)

/-- Only the declared finite input registers can invoke Draw. The initial
bank marker is excluded; no bound on a successful sampled value is used. -/
theorem input_marker_bound (memory marked : ℕ → Bool) (K : ℕ)
    (hzero : marked 0=false) (hsupport : ∀ r,marked r=true → r≤K) :
    markerCount (D.inputCells memory marked) 3 (D.begin-3)≤K := by
  apply markerCount_bound _ 3 (D.begin-3) K (fun i ↦ D.slot (i.val+1))
  intro k hk
  obtain ⟨r,_,hm,hr⟩ := D.inputCells_candidate memory marked (3+k) hk
  have hr0 : 0<r := by
    by_contra hh
    have he : r=0 := by omega
    rw [he,hzero] at hm
    contradiction
  refine ⟨⟨r-1,by have hh := hsupport r hm; omega⟩,?_⟩
  simpa only [Nat.sub_add_cancel (by omega : 1≤r)] using hr

end Description
end MindFormal.A695LogicPaper.GenericPaper
