import MindTag
import MindFormal.Tools.A640SharedReports.GraphSharpness

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports.RecordGraph
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- KM1.18. P: the actual old private partitions on the finite positive
history factor and the actual retained common cut. H: every new private
partition preserves its old features and adds exactly that cut. Steps:
none. C: the new common partition and its excess over old-common/cut are
the displayed induced-component/rank sum, at most labels minus cut cells.
The graph is restricted BEFORE its degrees and Laplacian are computed;
no old edge crossing a cut survives. This is a finite information theorem,
conditional on the exact retained instrument, not a decoder construction. -/
@[clause "19.28" 54]
theorem result_19_28_54_L642 {X I:Type*} [Fintype X]
    (P next:I→Setoid X) (D:Setoid X) (exact_features:∀ i,next i=P i⊓D):
    common next=refined P D ∧
    (Fintype.card (Quotient (common next)):ℤ)-Fintype.card (Quotient (coarse P D))=
      ∑ b:Quotient (coarse P D),
        ((Fintype.card (Cell P D b):ℤ)-1-((induced P D b).lapMatrix ℝ).rank) ∧
    (Fintype.card (Quotient (common next)):ℤ)-Fintype.card (Quotient (coarse P D)) ≤
      (Fintype.card X:ℤ)-Fintype.card (Quotient D) := by
  have he:next=fun i ↦ P i⊓D:=funext exact_features
  subst next
  exact ⟨rfl,release_count P D,release_bound P D⟩

/-- KM1.18 sharpness. P: n positive-mass task labels, any finite N at
least two minds, and the alternating-pair feature comparison. H: n at least
two; duplicate copies of the two private partitions are allowed and both
are represented. Steps: none. C: old common information is connected,
the binary parity cut has exactly two classes, all refined cells are
singletons, and the excess is exactly n-2. This does not assert that a
three-port native curriculum realizes arbitrary private partitions. -/
@[clause "19.28" 55]
theorem result_19_28_55_L642 {N n:ℕ} (hN:2 ≤ N) (hn:2 ≤ n):
    common (alternatingFamily n (firstRole (N:=N)))=⊤ ∧
    refined (alternatingFamily n (firstRole (N:=N))) (parityCut n)=⊥ ∧
    Fintype.card (Quotient (parityCut n))=2 ∧
    (Fintype.card (Quotient (refined (alternatingFamily n (firstRole (N:=N))) (parityCut n))):ℤ)-
      Fintype.card (Quotient (coarse (alternatingFamily n (firstRole (N:=N))) (parityCut n)))=(n:ℤ)-2 :=
  alternating_sharp hn _ (firstRole_surjective hN)

end
end MindFormal.A640SharedReports.RecordGraph
