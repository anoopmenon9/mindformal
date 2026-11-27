import MindTag
import MindFormal.Chapters.Ch17.A640Standards.ReadObject
import MindFormal.Tools.A640Standards.FiniteTests

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Standards
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The actual D7 majority chance for each declared subset preparation.
No semantic answer, target, independence or successful event is supplied. -/
def subsetChance (E : Finset (Fin N) → StateExperiment Ω N n T Λ J)
    (time : Finset (Fin N) → ℝ) (bar : ℝ) (S : Finset (Fin N)) (i : Fin N) : ℝ :=
  (E S).ground.μ.real {ω | bar ≤ ((E S).supportHistory ω).x (time S) i}

/-- Complete finite powerset test for extensivity, on native majority reads. -/
@[clause "19.22" 63]
theorem result_19_22_63_L641
    (E : Finset (Fin N) → StateExperiment Ω N n T Λ J)
    (time : Finset (Fin N) → ℝ) (bar : ℝ) :
    (∀ S : Finset (Fin N), (↑S : Set (Fin N)) ⊆ majoritySet (subsetChance E time bar) S) ↔
      ∀ S i, i ∈ S → 1 / 2 < subsetChance E time bar S i :=
  extensive_iff _

/-- Complete finite powerset test for monotonicity. All subset inclusions,
not merely sampled adjacent words, occur in the quantified test. -/
@[clause "19.22" 64]
theorem result_19_22_64_L641
    (E : Finset (Fin N) → StateExperiment Ω N n T Λ J)
    (time : Finset (Fin N) → ℝ) (bar : ℝ) :
    Monotone (majoritySet (subsetChance E time bar)) ↔
      ∀ S U, S ⊆ U → ∀ i,
        1 / 2 < subsetChance E time bar S i → 1 / 2 < subsetChance E time bar U i :=
  monotone_iff _

/-- Complete idempotence test, with the second preparation determined by
all first majority outputs, and majority ties off on both passes. -/
@[clause "19.22" 65]
theorem result_19_22_65_L641
    (E : Finset (Fin N) → StateExperiment Ω N n T Λ J)
    (time : Finset (Fin N) → ℝ) (bar : ℝ) :
    (∀ S, majorityFinset (subsetChance E time bar)
      (majorityFinset (subsetChance E time bar) S) =
      majorityFinset (subsetChance E time bar) S) ↔
    ∀ S i, (1 / 2 < subsetChance E time bar
      (majorityFinset (subsetChance E time bar) S) i ↔
      1 / 2 < subsetChance E time bar S i) := idempotent_iff _

/-- Actual physical-word output, before any identification with sets. -/
def wordRead (E : List (Fin N) → StateExperiment Ω N n T Λ J)
    (time : List (Fin N) → ℝ) (bar : ℝ) (w : List (Fin N)) : Set (Fin N) :=
  {i | 1 / 2 < (E w).ground.μ.real
    {ω | bar ≤ ((E w).supportHistory ω).x (time w) i}}

/-- Descending to sets forces invariance under arbitrary duplicate removal.
The prefix, duplicated content and suffix remain arbitrary physical words. -/
@[clause "19.22" 66]
theorem result_19_22_66_L641
    (E : List (Fin N) → StateExperiment Ω N n T Λ J)
    (time : List (Fin N) → ℝ) (bar : ℝ)
    (descends : ∃ f : Finset (Fin N) → Set (Fin N),
      ∀ w, wordRead E time bar w = f w.toFinset)
    (w v : List (Fin N)) (j : Fin N) :
    wordRead E time bar (w ++ [j,j] ++ v) = wordRead E time bar (w ++ [j] ++ v) := by
  apply (word_descends_iff _).mp descends
  simp

/-- Exchange invariance is necessary before native words are called a
set consequence operation. This includes every permutation and all repeats. -/
@[clause "19.22" 67]
theorem result_19_22_67_L641
    (E : List (Fin N) → StateExperiment Ω N n T Λ J)
    (time : List (Fin N) → ℝ) (bar : ℝ)
    (descends : ∃ f : Finset (Fin N) → Set (Fin N),
      ∀ w, wordRead E time bar w = f w.toFinset)
    (w v : List (Fin N)) (perm : w.Perm v) :
    wordRead E time bar w = wordRead E time bar v :=
  word_set_exchange _ descends w v perm

/-- Strict-majority utility uses the actual unconditioned first eligible
V mark. Its missing-act mass remains in the same probability space. -/
@[clause "19.22" 68]
theorem result_19_22_68_L641 (E : StateExperiment Ω N n T Λ J)
    (H : ℝ≥0) (selected : Fin N) :
    ReadObject.MajorityUtility E H selected ↔
      1 / 2 < E.ground.μ.real
        {ω | ReadObject.firstMark (fun k ↦ E.supportRecord H false k ω) = some selected} :=
  Iff.rfl

/-- One common outcome utility rationalizes a finite observed table exactly
at the finite weak/strict expected-utility inequalities. Lottery probabilities
and offered menus are declared data. Higher priority means smaller index. -/
@[clause "19.22" 69]
theorem result_19_22_69_L641 {Q C : Type*} [Fintype C]
    (menu : Q → Finset (Fin N)) (chosen : Q → Fin N)
    (lottery : Q → Fin N → C → ℝ) :
    (∃ u : C → ℝ, ∀ q,
      chosen q ∈ menu q ∧
      (∀ j ∈ menu q, (∑ c, lottery q j c * u c) ≤ ∑ c, lottery q (chosen q) c * u c) ∧
      ∀ j ∈ menu q,
        (∑ c, lottery q j c * u c) = (∑ c, lottery q (chosen q) c * u c) → chosen q ≤ j) ↔
    (∃ u : C → ℝ, ∀ q,
      chosen q ∈ menu q ∧ ∀ j ∈ menu q,
        (∑ c, lottery q j c * u c) ≤ (∑ c, lottery q (chosen q) c * u c) ∧
        (j < chosen q → (∑ c, lottery q j c * u c) <
          ∑ c, lottery q (chosen q) c * u c)) := by
  exact exists_congr fun u ↦ forall_congr' fun q ↦
    ReadObject.utility_priority_iff (menu q) (fun j ↦ ∑ c, lottery q j c * u c) (chosen q)

/-- Subjective representation uses one state probability and one consequence
utility across the entire table. These are joint feasibility constraints;
the bilinear terms are retained, with the fixed priority at every tie. -/
@[clause "19.22" 70]
theorem result_19_22_70_L641 {Q S C : Type*} [Fintype S]
    (menu : Q → Finset (Fin N)) (chosen : Q → Fin N)
    (acts : Q → Fin N → S → C) :
    (∃ (p : S → ℝ) (u : C → ℝ), FiniteDecision.Probability p ∧ ∀ q,
      chosen q ∈ menu q ∧
      (∀ j ∈ menu q, (∑ s, p s * u (acts q j s)) ≤ ∑ s, p s * u (acts q (chosen q) s)) ∧
      ∀ j ∈ menu q, (∑ s, p s * u (acts q j s)) =
        (∑ s, p s * u (acts q (chosen q) s)) → chosen q ≤ j) ↔
    (∃ (p : S → ℝ) (u : C → ℝ), FiniteDecision.Probability p ∧ ∀ q,
      chosen q ∈ menu q ∧ ∀ j ∈ menu q,
        (∑ s, p s * u (acts q j s)) ≤ (∑ s, p s * u (acts q (chosen q) s)) ∧
        (j < chosen q → (∑ s, p s * u (acts q j s)) <
          ∑ s, p s * u (acts q (chosen q) s))) := by
  exact exists_congr fun p ↦ exists_congr fun u ↦ and_congr_right fun _ ↦
    forall_congr' fun q ↦ ReadObject.utility_priority_iff (menu q)
      (fun j ↦ ∑ s, p s * u (acts q j s)) (chosen q)

/-- The matched-state offset partial is antitone through both ReLU
branches. The full pool is held, as required for this partial comparison. -/
@[clause "19.22" 75]
theorem result_19_22_75_L641 {P Z g g' : ℝ} (hg : g ≤ g') :
    max (Z / P - g') 0 ≤ max (Z / P - g) 0 := offset_antitone hg

end
end MindFormal.A640Standards
