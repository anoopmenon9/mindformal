import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Data.Setoid.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.RecordGraph
noncomputable section
open Set SimpleGraph
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {X I:Type*}

def common (P:I→Setoid X):Setoid X:=⨆ i,P i
def refined (P:I→Setoid X) (D:Setoid X):Setoid X:=common (fun i ↦ P i⊓D)
def coarse (P:I→Setoid X) (D:Setoid X):Setoid X:=common P⊓D

def blockGraph (P:I→Setoid X):SimpleGraph X where
  Adj x y:=x≠y ∧ ∃ i,P i x y
  symm:=⟨by rintro x y ⟨hne,i,h⟩;exact ⟨hne.symm,i,(P i).symm' h⟩⟩
  loopless:=⟨by intro x h;exact h.1 rfl⟩

theorem common_eqvGen (P:I→Setoid X):
    common P=Relation.EqvGen.setoid (fun x y ↦ ∃ i,P i x y) := by
  apply le_antisymm
  · exact iSup_le (fun i x y h ↦ Relation.EqvGen.rel x y ⟨i,h⟩)
  · exact Setoid.eqvGen_le (fun x y ⟨i,h⟩ ↦ le_iSup P i h)

theorem reachable_common (P:I→Setoid X) (x y:X):
    (blockGraph P).Reachable x y ↔ common P x y := by
  constructor
  · intro h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact (common P).refl' x
    | tail hxy hyz ih =>
      obtain ⟨_,i,hp⟩:=hyz
      exact (common P).trans' ih (le_iSup P i hp)
  · rw [common_eqvGen]
    intro h
    induction h with
    | rel x y h =>
      by_cases he:x=y
      · subst y;exact .rfl
      · exact (show (blockGraph P).Adj x y from ⟨he,h⟩).reachable
    | refl x => exact .rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ij => exact ih.trans ij

theorem refined_le_coarse (P:I→Setoid X) (D:Setoid X):refined P D ≤ coarse P D:=by
  exact iSup_le (fun i ↦ le_inf ((inf_le_left).trans (le_iSup P i)) inf_le_right)

abbrev Cell (P:I→Setoid X) (D:Setoid X) (b:Quotient (coarse P D)):=
  Quotient.mk (coarse P D) ⁻¹' {b}

/-- Restrict first, then recompute the graph and all its degrees. -/
def induced (P:I→Setoid X) (D:Setoid X) (b:Quotient (coarse P D)):
    SimpleGraph (Cell P D b):=(blockGraph P).induce (Cell P D b)

theorem restricted_common (P:I→Setoid X) (D:Setoid X) (b:Quotient (coarse P D)):
    (refined P D).comap (Subtype.val:Cell P D b→X)=
      common (fun i ↦ (P i).comap (Subtype.val:Cell P D b→X)) := by
  apply le_antisymm
  · intro x y h
    change refined P D x.val y.val at h
    rw [refined,common_eqvGen] at h
    have lift:∀ u v,Relation.EqvGen (fun u v ↦ ∃ i,(P i⊓D) u v) u v →
        ∀ (hu:Quotient.mk (coarse P D) u=b) (hv:Quotient.mk (coarse P D) v=b),
          common (fun i ↦ (P i).comap (Subtype.val:Cell P D b→X)) ⟨u,hu⟩ ⟨v,hv⟩:=by
      intro u v h
      induction h with
      | rel u v h =>
        intro hu hv
        obtain ⟨i,hp,_⟩:=h
        exact le_iSup (fun i ↦ (P i).comap (Subtype.val:Cell P D b→X)) i hp
      | refl u => intro hu hv;exact (common (fun i ↦ (P i).comap (Subtype.val:Cell P D b→X))).refl' ⟨u,hu⟩
      | symm u v _ ih => intro hu hv;exact (common _).symm' (ih hv hu)
      | trans u v w huv hvw ihu ihv =>
        intro hu hw
        have huvB:coarse P D u v:=refined_le_coarse P D (by
          rw [refined,common_eqvGen];exact huv)
        have hv:Quotient.mk (coarse P D) v=b:=
          (Quotient.sound huvB).symm.trans hu
        exact (common _).trans' (ihu hu hv) (ihv hv hw)
    exact lift x y h x.property y.property
  · apply iSup_le
    intro i x y hp
    have hb:coarse P D x.val y.val:=Quotient.exact
      (show Quotient.mk (coarse P D) x.val=Quotient.mk (coarse P D) y.val from
        x.property.trans y.property.symm)
    exact le_iSup (fun i ↦ P i⊓D) i ⟨hp,hb.2⟩

theorem induced_reachable (P:I→Setoid X) (D:Setoid X) (b:Quotient (coarse P D))
    (x y:Cell P D b):
    (induced P D b).Reachable x y ↔ refined P D x.val y.val := by
  have he:induced P D b=blockGraph (fun i ↦ (P i).comap (Subtype.val:Cell P D b→X)):=by
    ext x y
    simp only [induced,SimpleGraph.induce_adj,blockGraph]
    exact and_congr (not_congr Subtype.val_injective.eq_iff) Iff.rfl
  rw [he,reachable_common,← restricted_common]
  rfl

theorem quotient_cell_components [Fintype X] (P:I→Setoid X) (D:Setoid X)
    (b:Quotient (coarse P D)):
    Fintype.card (Quotient ((refined P D).comap (Subtype.val:Cell P D b→X)))=
      Fintype.card (induced P D b).ConnectedComponent:=by
  exact Fintype.card_congr (Quot.congrRight (fun x y ↦ (induced_reachable P D b x y).symm))

theorem components_rank [Fintype X] [DecidableEq X] (G:SimpleGraph X) [DecidableRel G.Adj]:
    Fintype.card G.ConnectedComponent+(G.lapMatrix ℝ).rank=Fintype.card X := by
  rw [G.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix,
    Matrix.rank_eq_finrank_range_toLin _ (Pi.basisFun ℝ X) (Pi.basisFun ℝ X),
    Matrix.toLin_eq_toLin']
  simpa only [Module.finrank_pi,Module.finrank_self,Nat.mul_one,add_comm] using
    LinearMap.finrank_range_add_finrank_ker (G.lapMatrix ℝ).toLin'

theorem components_rank_sub [Fintype X] [DecidableEq X] (G:SimpleGraph X) [DecidableRel G.Adj]:
    (Fintype.card G.ConnectedComponent:ℤ)-1=
      (Fintype.card X:ℤ)-1-(G.lapMatrix ℝ).rank := by
  have h:(Fintype.card G.ConnectedComponent:ℤ)+((G.lapMatrix ℝ).rank:ℤ)=
      (Fintype.card X:ℤ):=by exact_mod_cast components_rank G
  omega

/-- The full finite release identity. Each induced Laplacian uses only
edges inside its actual old-common/cut cell. Duplicate private partitions
have no effect on any union edge. -/
theorem release_count [Fintype X] (P:I→Setoid X) (D:Setoid X) :
    (Fintype.card (Quotient (refined P D)):ℤ)-Fintype.card (Quotient (coarse P D))=
      ∑ b:Quotient (coarse P D),
        ((Fintype.card (Cell P D b):ℤ)-1-((induced P D b).lapMatrix ℝ).rank) := by
  have hc:Fintype.card (Quotient (refined P D))=
      ∑ b:Quotient (coarse P D),Fintype.card (induced P D b).ConnectedComponent:=by
    rw [← Fintype.card_congr (Setoid.sigmaQuotientEquivOfLe (refined_le_coarse P D)),
      Fintype.card_sigma]
    exact Finset.sum_congr rfl (fun b _ ↦ quotient_cell_components P D b)
  rw [hc,Nat.cast_sum]
  have he (b:Quotient (coarse P D)):
      (Fintype.card (induced P D b).ConnectedComponent:ℤ)-1=
        (Fintype.card (Cell P D b):ℤ)-1-((induced P D b).lapMatrix ℝ).rank:=by
    simpa only [Fintype.card_eq_nat_card] using components_rank_sub (induced P D b)
  simp_rw [← he]
  rw [Finset.sum_sub_distrib]
  simp

theorem release_bound [Fintype X] (P:I→Setoid X) (D:Setoid X):
    (Fintype.card (Quotient (refined P D)):ℤ)-Fintype.card (Quotient (coarse P D)) ≤
      (Fintype.card X:ℤ)-Fintype.card (Quotient D) := by
  have hr:=Fintype.card_quotient_le (refined P D)
  have hc:Fintype.card (Quotient D) ≤ Fintype.card (Quotient (coarse P D)):=by
    apply Fintype.card_le_of_surjective (Setoid.map_of_le (show coarse P D ≤ D from inf_le_right))
    intro q
    obtain ⟨x,rfl⟩:=Quotient.mk_surjective q
    exact ⟨Quotient.mk _ x,rfl⟩
  omega

end
end MindFormal.A640SharedReports.RecordGraph
