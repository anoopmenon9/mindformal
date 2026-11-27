import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.MeasureTheory.Function.SimpleFunc
import Mathlib.Data.Setoid.Basic
import Mathlib.Tactic

set_option linter.style.header false

namespace MindFormal.CompanionSharedEvidence
noncomputable section
open MeasureTheory Set

variable {C R X L : Type*} [MeasurableSpace X] [MeasurableSpace L]

/-- A decoder is a measurable record function, correct almost surely under
each specified actual contingency law. Native execution is additional. -/
def Decodes (Q : C → Measure X) (label : C → L) (d : X → L) : Prop :=
  Measurable d ∧ ∀ c, d =ᵐ[Q c] fun _ ↦ label c

def Overlap (Q : R → C → Measure X) (c d : C) : Prop := ∃ r, ¬Q r c ⟂ₘ Q r d

def OverlapComponent (Q : R → C → Measure X) : C → C → Prop := Relation.EqvGen (Overlap Q)

theorem decoder_singular {Q : C → Measure X} {label : C → L} {d : X → L}
    [MeasurableSingletonClass L] (hd : Decodes Q label d) (c c' : C)
    (different : label c ≠ label c') : Q c ⟂ₘ Q c' := by
  refine ⟨{x | d x ≠ label c}, (hd.1 (measurableSet_singleton _)).compl, ?_, ?_⟩
  · exact ae_iff.mp (hd.2 c)
  · apply ae_iff.mp
    filter_upwards [hd.2 c'] with x hx
    rw [hx]
    exact different.symm

/-- Finite statistical sufficiency constructs a measurable decoder. The
induction intersects only finitely many separating probability-one sets,
then extends the old decoder on their common part. -/
theorem finite_decoder [Finite C] [MeasurableSingletonClass L] [Nonempty L]
    (Q : C → Measure X) (label : C → L)
    (separates : ∀ c c', label c ≠ label c' → Q c ⟂ₘ Q c') :
    ∃ d : X → L, Decodes Q label d := by
  classical
  let _ := Fintype.ofFinite C
  have induction : ∀ s : Finset C, ∃ d : X → L,
      Measurable d ∧ ∀ c ∈ s, d =ᵐ[Q c] fun _ ↦ label c := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ ↦ Classical.choice ‹Nonempty L›, measurable_const, by simp⟩
    | @insert c s hc ih =>
      obtain ⟨d, hd, correct⟩ := ih
      let S (c' : C) : Set X := if h : label c ≠ label c' then
        (separates c c' h).nullSetᶜ else univ
      let A : Set X := ⋂ c' ∈ s, S c'
      have hS (c' : C) : MeasurableSet (S c') := by
        by_cases h : label c ≠ label c'
        · simp only [S, dite_eq_left h]
          exact (separates c c' h).measurableSet_nullSet.compl
        · simp only [S, dite_eq_right h]
          exact MeasurableSet.univ
      have hA : MeasurableSet A :=
        MeasurableSet.iInter fun c' ↦ MeasurableSet.iInter fun _ ↦ hS c'
      have fullS (c' : C) : ∀ᵐ x ∂Q c, x ∈ S c' := by
        by_cases h : label c ≠ label c'
        · simp only [S, dite_eq_left h]
          exact ae_iff.mpr (by simp)
        · simp only [S, dite_eq_right h]
          exact ae_of_all _ (mem_univ : ∀ x : X, x ∈ univ)
      have fullA : ∀ᵐ x ∂Q c, x ∈ A := by
        have hall : ∀ᵐ x ∂Q c, ∀ c', x ∈ S c' := (ae_all_iff).mpr fullS
        filter_upwards [hall] with x hx
        exact mem_iInter₂.mpr (fun c' _ ↦ hx c')
      refine ⟨A.piecewise (fun _ ↦ label c) d,
        measurable_const.piecewise hA hd, ?_⟩
      intro c' hc'
      rcases Finset.mem_insert.mp hc' with rfl | hc'
      · filter_upwards [fullA] with x hx
        exact piecewise_eq_of_mem _ _ _ hx
      · by_cases he : label c = label c'
        · filter_upwards [correct c' hc'] with x hx
          by_cases hxa : x ∈ A
          · rw [piecewise_eq_of_mem _ _ _ hxa, he]
          · rw [piecewise_eq_of_notMem _ _ _ hxa, hx]
        · have small : Q c' A = 0 := by
            apply measure_mono_null (iInter₂_subset c' hc')
            simp [S, he]
          have outside : ∀ᵐ x ∂Q c', x ∉ A := ae_iff.mpr (by simpa using small)
          filter_upwards [correct c' hc', outside] with x hx hxa
          rw [piecewise_eq_of_notMem _ _ _ hxa, hx]
  obtain ⟨d, hd, hcorrect⟩ := induction Finset.univ
  exact ⟨d, hd, fun c ↦ hcorrect c (Finset.mem_univ c)⟩

/-- MC2.3 for arbitrary measurable complete records and finitely many tested
contingencies. Records may be infinite; no finiteness is imposed on a role's
information. No number of messages is identified with an infinite hierarchy. -/
theorem component_decoder_iff [Finite C] [MeasurableSingletonClass L] [Nonempty L]
    (Q : R → C → Measure X) (label : C → L) :
    (∀ r, ∃ d : X → L, Decodes (Q r) label d) ↔
      ∀ c c', OverlapComponent Q c c' → label c = label c' := by
  constructor
  · intro decoders c c' connected
    induction connected with
    | rel c c' edge =>
      obtain ⟨r, hr⟩ := edge
      obtain ⟨d, hd⟩ := decoders r
      by_contra different
      exact hr (decoder_singular hd c c' different)
    | refl c => rfl
    | symm c c' _ ih => exact ih.symm
    | trans c c' c'' _ _ ih ih' => exact ih.trans ih'
  · intro constant r
    apply finite_decoder (Q r) label
    intro c c' different
    by_contra overlap
    exact different (constant c c' (Relation.EqvGen.rel _ _ ⟨r, overlap⟩))

/-- Role-dependent complete record spaces; no common finite record alphabet
is imposed on the parties or adjudicator. -/
def RoleOverlap {X : R → Type*} [∀ r, MeasurableSpace (X r)]
    (Q : (r : R) → C → Measure (X r)) (c d : C) : Prop := ∃ r, ¬Q r c ⟂ₘ Q r d

theorem role_component_decoder_iff {X : R → Type*} [∀ r, MeasurableSpace (X r)]
    [Finite C] [MeasurableSingletonClass L] [Nonempty L]
    (Q : (r : R) → C → Measure (X r)) (label : C → L) :
    (∀ r, ∃ d : X r → L, Decodes (Q r) label d) ↔
      ∀ c c', Relation.EqvGen (RoleOverlap Q) c c' → label c = label c' := by
  constructor
  · intro decoders c c' connected
    induction connected with
    | rel c c' edge =>
      obtain ⟨r, hr⟩ := edge
      obtain ⟨d, hd⟩ := decoders r
      by_contra different
      exact hr (decoder_singular hd c c' different)
    | refl c => rfl
    | symm c c' _ ih => exact ih.symm
    | trans c c' c'' _ _ ih ih' => exact ih.trans ih'
  · intro constant r
    apply finite_decoder (Q r) label
    intro c c' different
    by_contra overlap
    exact different (constant c c' (Relation.EqvGen.rel _ _ ⟨r, overlap⟩))

end
end MindFormal.CompanionSharedEvidence
