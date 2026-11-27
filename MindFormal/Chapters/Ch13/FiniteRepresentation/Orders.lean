import MindFormal.Tools.FiniteOrder
import MindFormal.Tools.FiniteDecisionTests
set_option linter.style.header false

/-! Finite representation tests on comparisons and observed distributions.
The outcome type may be `Option X`; `none` is then the outside/deferral
outcome. No native optimization or choice law is postulated. -/
namespace MindFormal.FiniteRepresentation
noncomputable section
open Set
open scoped BigOperators
attribute [local instance] Classical.propDecidable Classical.decEq

def tie {X : Type*} (r : X → X → Prop) (i j : X) := r i j ∧ r j i
def strict {X : Type*} (r : X → X → Prop) (i j : X) := r i j ∧ ¬ r j i

/-- A complete comparison is represented by its ties and strict edges
exactly when it is represented as a weak scalar comparison. -/
theorem comparison_iff {X : Type*} (r : X → X → Prop)
    (complete : ∀ i j, r i j ∨ r j i) (u : X → ℝ) :
    (∀ i j, r i j ↔ u j ≤ u i) ↔
      (∀ i j, tie r i j → u i = u j) ∧
      (∀ i j, strict r i j → u j < u i) := by
  constructor
  · intro h
    exact ⟨fun i j hij ↦ le_antisymm ((h j i).mp hij.2) ((h i j).mp hij.1),
      fun i j hij ↦ lt_of_not_ge
        (fun he ↦ hij.2 ((h j i).mpr he))⟩
  · rintro ⟨ht, hs⟩ i j
    constructor
    · intro hij
      by_cases hji : r j i
      · exact (ht i j ⟨hij,hji⟩).ge
      · exact (hs i j ⟨hij,hji⟩).le
    · intro hu
      by_contra hij
      exact (not_le_of_gt (hs j i ⟨(complete i j).resolve_left hij,hij⟩)) hu

/-- The acyclic quotient test includes loops: it therefore also excludes
every strict comparison within a generated tie class. -/
theorem tieTest_of_quotient {X : Type*} (t s : X → X → Prop)
    (acyclic : ∀ a, ¬ Relation.TransGen (FiniteOrder.quotientStrict t s) a a) :
    FiniteOrder.TieTest t s := by
  refine ⟨?_, acyclic⟩
  intro i j hij hs
  have he : Quotient.mk (Relation.EqvGen.setoid t) i = Quotient.mk _ j :=
    Quotient.sound hij
  exact acyclic _ (Relation.TransGen.single ⟨i,j,rfl,he.symm,hs⟩)

/-- 16.2: a finite complete deterministic comparison has an ordinal
representation iff its ties are an equivalence relation and its strict
quotient has no directed cycle, including a self-loop. -/
theorem ordinal_iff {X : Type*} [Finite X] (r : X → X → Prop)
    (complete : ∀ i j, r i j ∨ r j i) :
    (∃ u : X → ℝ, ∀ i j, r i j ↔ u j ≤ u i) ↔
      Equivalence (tie r) ∧
        ∀ a, ¬ Relation.TransGen (FiniteOrder.quotientStrict (tie r) (strict r)) a a := by
  constructor
  · rintro ⟨u, hu⟩
    have he (i j) : tie r i j ↔ u i = u j := by
      simp only [tie, hu]
      exact ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.ge,h.le⟩⟩
    refine ⟨⟨fun i ↦ (he i i).mpr rfl,
      fun h ↦ (he _ _).mpr ((he _ _).mp h).symm,
      fun h h' ↦ (he _ _).mpr (((he _ _).mp h).trans ((he _ _).mp h'))⟩, ?_⟩
    exact ((FiniteOrder.ties_iff (tie r) (strict r)).mp
      ⟨u,(comparison_iff r complete u).mp hu⟩).2
  · rintro ⟨_, ha⟩
    obtain ⟨u, hu⟩ := (FiniteOrder.ties_iff (tie r) (strict r)).mpr
      (tieTest_of_quotient _ _ ha)
    exact ⟨u,(comparison_iff r complete u).mpr hu⟩

/-- 16.2: different comparison classes require different utility levels;
the utility induced on the actual tie quotient is injective. -/
theorem levels_injective {X : Type*} (r : X → X → Prop) (u : X → ℝ)
    (representation : ∀ i j, r i j ↔ u j ≤ u i) :
    ∃ v : Quotient (Relation.EqvGen.setoid (tie r)) → ℝ,
      Function.Injective v ∧ ∀ i, v (Quotient.mk _ i) = u i := by
  have ht (i j) (h : tie r i j) : u i = u j :=
    le_antisymm ((representation j i).mp h.2) ((representation i j).mp h.1)
  let v : Quotient (Relation.EqvGen.setoid (tie r)) → ℝ :=
    Quotient.lift u (fun _ _ h ↦ FiniteOrder.tie_eq ht h)
  refine ⟨v, ?_, fun _ ↦ rfl⟩
  intro a b
  induction a using Quotient.inductionOn with | h i =>
    induction b using Quotient.inductionOn with | h j =>
      intro he
      apply Quotient.sound
      apply Relation.EqvGen.rel
      exact ⟨(representation i j).mpr he.ge,(representation j i).mpr he.le⟩

def point {X : Type*} (c : X) : X → ℝ := fun j ↦ if j = c then 1 else 0

def winnerGraph {X T : Type*} (menu : T → Finset X) (winner : T → X) (i j : X) : Prop :=
  ∃ t, winner t = i ∧ j ∈ menu t ∧ j ≠ i

/-- 16.2: a common unique-maximizer vector for a whole family of actual
distributions exists exactly at the point-mass and acyclic winner-graph
test. Tests need not be finite; outcomes are finite. The public application
inserts the outside outcome in every menu and normalizes its utility to zero. -/
theorem unique_family_iff {X T : Type*} [Finite X]
    (menu : T → Finset X) (q : T → X → ℝ) (outside : X) :
    (∃ u : X → ℝ, u outside = 0 ∧ ∀ t, ∃ c ∈ menu t,
      q t = point c ∧ ∀ j ∈ menu t, j ≠ c → u j < u c) ↔
    (∃ winner : T → X, (∀ t, winner t ∈ menu t ∧ q t = point (winner t)) ∧
      ∀ i, ¬ Relation.TransGen (winnerGraph menu winner) i i) := by
  constructor
  · rintro ⟨u, _, hu⟩
    choose winner hw hq hm using hu
    refine ⟨winner,fun t ↦ ⟨hw t,hq t⟩, ?_⟩
    exact (FiniteOrder.strict_iff_acyclic _).mp
      ⟨u, fun i j ⟨t, he, hj, hji⟩ ↦ he ▸ hm t j hj (by simpa [he] using hji)⟩
  · rintro ⟨winner, hw, ha⟩
    obtain ⟨v,hv⟩ := (FiniteOrder.strict_iff_acyclic _).mpr ha
    refine ⟨fun i ↦ v i - v outside,sub_self _,fun t ↦
      ⟨winner t,(hw t).1,(hw t).2,fun j hj hji ↦ ?_⟩⟩
    exact sub_lt_sub_right (hv _ _ ⟨t,rfl,hj,hji⟩) _

/-- The family criterion with the declared deferral included in every
menu, even when the raw menu is empty. -/
theorem unique_deferral_iff {X T : Type*} [Finite X]
    (menu : T → Finset X) (q : T → X → ℝ) (outside : X) :
    (∃ u : X → ℝ, u outside = 0 ∧ ∀ t, ∃ c ∈ insert outside (menu t),
      q t = point c ∧ ∀ j ∈ insert outside (menu t), j ≠ c → u j < u c) ↔
    (∃ winner : T → X,
      (∀ t, winner t ∈ insert outside (menu t) ∧ q t = point (winner t)) ∧
      ∀ i, ¬ Relation.TransGen
        (winnerGraph (fun t ↦ insert outside (menu t)) winner) i i) :=
  unique_family_iff (fun t ↦ insert outside (menu t)) q outside

end
end MindFormal.FiniteRepresentation
