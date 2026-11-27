import MindFormal.Run.A674GeneralNoise.Continuation
import MindFormal.Run.A641Awareness.FamilyBounds
import MindFormal.Tools.A641Awareness.EnclosurePrice

set_option linter.style.header false

namespace MindFormal.A674GeneralNoise
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A641Awareness
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- Both continuations retain their own original rows on the same ground.
`false` is coupled, `true` is the specified isolated continuation. -/
abbrev Pair := Bool → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB

variable (E : Pair (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (hB := hB))
  (required : (a : A) → Finset (Fin (N a)))

/-- Only the selected required coordinates are charged. A role's cue and
complete carrier set are chosen in these subtypes, including an empty set. -/
abbrev ReadCoordinate := Bool × ((a : A) × required a)

abbrev Bounds (H : ℝ≥0) := ActivityFamilyBounds
  (fun k : ReadCoordinate required ↦ E k.1) (fun k ↦ k.2.1) (fun k ↦ k.2.2.val) H

def readMargin (side : Bool) (t : ℝ≥0) (ω : Ω) (a : A) (i : required a) : ℝ :=
  activityMargin (E side) t ω a i

variable {E required} {H : ℝ≥0} (D : Bounds E required H)

/-- The printed AS1.10 joint price, with the common preparation/world/
transmission/role failure paid once and both compared original loadings. -/
def price : ℝ := min 1 (D.failure + ∑ k : ReadCoordinate required,
  2 * Real.exp (-D.allowance k ^ 2 /
    (8 * activityVariance (D.loading k) ((E k.1).observed.member k.2.1).activity.ν H)))

def lowerMargin (side : Bool) (ω : Ω) (t : ℝ≥0) (a : A) (i : required a) : ℝ :=
  D.lo ω t (side, ⟨a, i⟩) - ((E side).observed.member a).reads.awarenessBar

def upperMargin (side : Bool) (ω : Ω) (t : ℝ≥0) (a : A) (i : required a) : ℝ :=
  D.hi ω t (side, ⟨a, i⟩) - ((E side).observed.member a).reads.awarenessBar

/-- The event is derived from original Itô rows and the printed bounds on
targets and entering activity. No desired activity/role event is an input.
All native writers, races, pulse expiry, preparation and causal deliveries
remain in those actual target/row bounds and their one common failure bill. -/
theorem joint_certificate (hH : 0 < H) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ D.enclosure ∧
      1 - price D ≤ μ.real good ∧
      ∀ ω ∈ good, ∀ side (t : ℝ≥0), t ≤ H → ∀ a i,
        lowerMargin D side ω t a i ≤ readMargin E required side t ω a i ∧
        readMargin E required side t ω a i ≤ upperMargin D side ω t a i := by
  obtain ⟨good, hm, he, hp, hg⟩ := D.certificate
  have hprice : D.price ≤ price D := by
    apply min_le_min_left 1
    apply add_le_add le_rfl
    apply Finset.sum_le_sum
    intro k _
    exact enclosure_price_le ((E k.1).observed.member k.2.1).activity.ν_pos
      (show 0 < (H : ℝ) from hH)
  refine ⟨good, hm, he, (sub_le_sub_left hprice 1).trans hp, ?_⟩
  intro ω hω side t ht a i
  have hh := hg ω hω (side, ⟨a, i⟩) t ht
  exact ⟨sub_le_sub_right hh.1 _, sub_le_sub_right hh.2 _⟩

end
end MindFormal.A674GeneralNoise
